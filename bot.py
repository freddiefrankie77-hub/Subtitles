"""Telegram bot that finds and downloads movie subtitles from OpenSubtitles.com."""

from __future__ import annotations

import asyncio
import html
import logging
import os
import re
import sqlite3
import sys
import time
from dataclasses import dataclass
from datetime import date
from pathlib import Path
from typing import Any
from weakref import WeakValueDictionary

import httpx
from dotenv import load_dotenv
from telegram import (
    CallbackQuery,
    InlineKeyboardButton,
    InlineKeyboardMarkup,
    Message,
    Update,
)
from telegram.constants import ChatMemberStatus, ParseMode
from telegram.error import BadRequest, TelegramError
from telegram.ext import (
    Application,
    ApplicationBuilder,
    CallbackQueryHandler,
    CommandHandler,
    ContextTypes,
    MessageHandler,
    filters,
)

# --------------------------------------------------------------------------
# Settings
# --------------------------------------------------------------------------

BASE_DIR = Path(__file__).resolve().parent
# Railway sets RAILWAY_VOLUME_MOUNT_PATH when a volume is attached to the service.
# Anything stored elsewhere on Railway is lost on every deploy.
VOLUME_PATH = os.getenv("RAILWAY_VOLUME_MOUNT_PATH")
DATA_DIR = Path(VOLUME_PATH) if VOLUME_PATH else BASE_DIR
CACHE_DIR = DATA_DIR / "cache"
DB_PATH = DATA_DIR / "subtitles.db"
MAX_CACHE_BYTES = 400 * 1024 * 1024  # the smallest Railway volume is 500 MB

API_HOST = "https://api.opensubtitles.com"
USER_AGENT = "TelegramSubtitleBot v1.0"
LANGUAGES = {"en": "🇬🇧 English", "ru": "🇷🇺 Russian", "uz": "🇺🇿 Uzbek"}
MAX_RESULTS = 5
MAX_QUERY_LENGTH = 100
REMEMBERED_QUERIES = 20  # per user, so buttons on older messages keep working
TOKEN_LIFETIME = 23 * 3600  # OpenSubtitles tokens last about 24 hours

logging.basicConfig(
    format="%(asctime)s %(levelname)s %(name)s: %(message)s",
    level=logging.INFO,
    stream=sys.stdout,  # Railway marks everything on stderr as an error
)
# httpx logs full URLs at INFO level, and Telegram URLs contain the bot token.
logging.getLogger("httpx").setLevel(logging.WARNING)
log = logging.getLogger("subtitle_bot")


@dataclass(frozen=True)
class Config:
    bot_token: str
    channel: str | int
    channel_link: str
    api_key: str
    username: str
    password: str


def parse_channel(value: str) -> str | int:
    """Accept @name, name, https://t.me/name or a numeric -100... id."""
    value = value.strip()
    if re.fullmatch(r"-?\d+", value):
        return int(value)
    name = re.sub(r"^(https?://)?(www\.)?(t|telegram)\.me/", "", value).strip("/@")
    if not re.fullmatch(r"[A-Za-z]\w{3,31}", name, re.ASCII):
        raise ValueError(
            "REQUIRED_CHANNEL must be @channelname, or the numeric -100... id for a "
            "private channel. Invite links only work in REQUIRED_CHANNEL_LINK."
        )
    return f"@{name}"


def load_config() -> Config:
    load_dotenv(BASE_DIR / ".env")
    names = (
        "BOT_TOKEN",
        "REQUIRED_CHANNEL",
        "REQUIRED_CHANNEL_LINK",
        "OPENSUBTITLES_API_KEY",
        "OPENSUBTITLES_USERNAME",
        "OPENSUBTITLES_PASSWORD",
    )
    values = {name: os.getenv(name, "").strip() for name in names}
    missing = [name for name, value in values.items() if not value]
    if missing:
        sys.exit(f"Missing settings in .env: {', '.join(missing)}")
    try:
        channel = parse_channel(values["REQUIRED_CHANNEL"])
    except ValueError as exc:
        sys.exit(str(exc))
    return Config(
        bot_token=values["BOT_TOKEN"],
        channel=channel,
        channel_link=values["REQUIRED_CHANNEL_LINK"],
        api_key=values["OPENSUBTITLES_API_KEY"],
        username=values["OPENSUBTITLES_USERNAME"],
        password=values["OPENSUBTITLES_PASSWORD"],
    )


# --------------------------------------------------------------------------
# Cache: .srt files on disk, metadata in SQLite
# --------------------------------------------------------------------------


@dataclass(frozen=True)
class Subtitle:
    file_id: int
    title: str
    year: int | None
    language: str
    release: str

    @property
    def name(self) -> str:
        return f"{self.title} ({self.year})" if self.year else self.title

    @property
    def filename(self) -> str:
        safe = re.sub(r'[\\/:*?"<>|\x00-\x1f]+', " ", self.name)
        safe = re.sub(r"\s+", " ", safe).strip(" .")[:100] or "subtitle"
        return f"{safe} [{self.language}].srt"


class Cache:
    """`cached_at` is empty while a subtitle was only seen in search results."""

    def __init__(self, db_path: Path, directory: Path) -> None:
        directory.mkdir(parents=True, exist_ok=True)
        self.directory = directory
        self.db = sqlite3.connect(db_path)
        self.db.row_factory = sqlite3.Row
        self.db.execute(
            """CREATE TABLE IF NOT EXISTS subtitles (
                   file_id   INTEGER PRIMARY KEY,
                   title     TEXT NOT NULL,
                   year      INTEGER,
                   language  TEXT NOT NULL,
                   release   TEXT NOT NULL,
                   cached_at TEXT,
                   times_sent INTEGER NOT NULL DEFAULT 0
               )"""
        )
        self.db.commit()

    def path(self, file_id: int) -> Path:
        return self.directory / f"{file_id}.srt"

    def remember(self, subtitles: list[Subtitle]) -> None:
        with self.db:
            self.db.executemany(
                """INSERT INTO subtitles (file_id, title, year, language, release)
                   VALUES (?, ?, ?, ?, ?)
                   ON CONFLICT(file_id) DO UPDATE SET
                       title = excluded.title, year = excluded.year,
                       language = excluded.language, release = excluded.release""",
                [(s.file_id, s.title, s.year, s.language, s.release) for s in subtitles],
            )

    def get(self, file_id: int) -> Subtitle | None:
        row = self.db.execute(
            "SELECT file_id, title, year, language, release FROM subtitles "
            "WHERE file_id = ?",
            (file_id,),
        ).fetchone()
        return Subtitle(**dict(row)) if row else None

    def read(self, file_id: int) -> bytes | None:
        try:
            content = self.path(file_id).read_bytes()
            os.utime(self.path(file_id))  # mark as recently used, see _trim
            return content or None
        except FileNotFoundError:
            return None

    def store(self, file_id: int, content: bytes) -> None:
        # Write to a temporary file first so a crash never leaves half a subtitle.
        temporary = self.path(file_id).with_suffix(".tmp")
        temporary.write_bytes(content)
        temporary.replace(self.path(file_id))
        with self.db:
            self.db.execute(
                "UPDATE subtitles SET cached_at = datetime('now') WHERE file_id = ?",
                (file_id,),
            )
        self._trim()

    def _trim(self) -> None:
        """Delete the least recently used subtitles when the cache is too big."""
        files = [(path, path.stat()) for path in self.directory.glob("*.srt")]
        total = sum(info.st_size for _, info in files)
        for path, info in sorted(files, key=lambda pair: pair[1].st_mtime_ns):
            if total <= MAX_CACHE_BYTES:
                break
            path.unlink(missing_ok=True)
            total -= info.st_size

    def count_sent(self, file_id: int) -> None:
        with self.db:
            self.db.execute(
                "UPDATE subtitles SET times_sent = times_sent + 1 WHERE file_id = ?",
                (file_id,),
            )

    def close(self) -> None:
        self.db.close()


# --------------------------------------------------------------------------
# OpenSubtitles REST API
# --------------------------------------------------------------------------


class SubtitleError(Exception):
    """An OpenSubtitles failure. `user_message` is safe to show in the chat."""

    def __init__(self, detail: str, user_message: str) -> None:
        super().__init__(detail)
        self.user_message = user_message


TRY_LATER = "⚠️ The subtitle service isn't responding properly. Please try again later."


def split_year(query: str) -> tuple[str, int | None]:
    """'Inception 2010' or 'Inception (2010)' -> ('Inception', 2010)."""
    match = re.fullmatch(r"(.*\S)\s+\(?(\d{4})\)?", query)
    if match and 1900 <= int(match[2]) <= date.today().year + 1:
        return match[1], int(match[2])
    return query, None


class OpenSubtitles:
    def __init__(self, config: Config) -> None:
        self.config = config
        self.base_url = API_HOST
        self.token: str | None = None
        self.token_time = 0.0
        self.login_rejected = False
        self.login_lock = asyncio.Lock()
        timeout = httpx.Timeout(30)
        self.api = httpx.AsyncClient(
            headers={
                "Api-Key": config.api_key,
                "User-Agent": USER_AGENT,
                "Accept": "application/json",
            },
            timeout=timeout,
            follow_redirects=True,
        )
        # Separate client: the API key must not be sent to the file host.
        self.files = httpx.AsyncClient(
            headers={"User-Agent": USER_AGENT}, timeout=timeout, follow_redirects=True
        )

    async def close(self) -> None:
        await self.api.aclose()
        await self.files.aclose()

    async def _send(
        self, client: httpx.AsyncClient, method: str, url: str, **kwargs: Any
    ) -> httpx.Response:
        """Send a request, retrying briefly on rate limits and server errors."""
        for attempt in range(3):
            last_try = attempt == 2
            try:
                response = await client.request(method, url, **kwargs)
            except httpx.HTTPError as exc:
                if last_try:
                    raise SubtitleError(f"{method} failed: {exc!r}", TRY_LATER) from exc
                await asyncio.sleep(1 + attempt)
                continue
            if last_try or not (
                response.status_code == 429 or response.status_code >= 500
            ):
                return response
            retry_after = response.headers.get("Retry-After", "")
            delay = int(retry_after) if retry_after.isdigit() else 1 + attempt
            await asyncio.sleep(min(delay, 10))
        raise AssertionError("unreachable")

    @staticmethod
    def _json(response: httpx.Response, action: str) -> dict[str, Any]:
        if response.status_code == 429:
            raise SubtitleError(
                f"{action}: rate limited",
                "⏳ Too many requests right now. Please try again in a minute.",
            )
        if not response.is_success:
            raise SubtitleError(
                f"{action}: HTTP {response.status_code}: {response.text[:300]}",
                TRY_LATER,
            )
        try:
            data = response.json()
        except ValueError as exc:
            raise SubtitleError(f"{action}: response is not JSON", TRY_LATER) from exc
        if not isinstance(data, dict):
            raise SubtitleError(f"{action}: unexpected JSON", TRY_LATER)
        return data

    async def _get_token(self, rejected: str | None = None) -> str:
        """Return a login token, logging in if needed or if `rejected` is current."""
        async with self.login_lock:
            fresh = time.monotonic() - self.token_time < TOKEN_LIFETIME
            if self.token and fresh and self.token != rejected:
                return self.token
            if self.login_rejected:
                # Repeating a bad login can get the API key blocked.
                raise SubtitleError(
                    "Login was rejected earlier. Fix OPENSUBTITLES_USERNAME / "
                    "OPENSUBTITLES_PASSWORD in .env and restart the bot.",
                    TRY_LATER,
                )
            response = await self._send(
                self.api,
                "POST",
                f"{API_HOST}/api/v1/login",
                json={
                    "username": self.config.username,
                    "password": self.config.password,
                },
            )
            if response.status_code in (400, 401):
                self.login_rejected = True
            data = self._json(response, "OpenSubtitles login")
            token = data.get("token")
            if not token:
                raise SubtitleError("Login response has no token", TRY_LATER)
            # VIP accounts are told to use a different host.
            host = str(data.get("base_url") or "").rstrip("/")
            if host:
                self.base_url = host if "://" in host else f"https://{host}"
            self.token = token
            self.token_time = time.monotonic()
            log.info("Logged in to OpenSubtitles (%s)", self.base_url)
            return token

    async def search(self, query: str, language: str) -> list[Subtitle]:
        title, year = split_year(query)
        results = await self._search(title, year, language)
        if not results and year:
            # The number may be part of the title, as in "Wonder Woman 1984".
            results = await self._search(query, None, language)
        return results

    async def _search(
        self, title: str, year: int | None, language: str
    ) -> list[Subtitle]:
        # Lowercase, alphabetical parameters avoid redirects from the API.
        params: dict[str, str | int] = {
            "languages": language,
            "query": title.lower(),
            "type": "movie",
        }
        if year:
            params["year"] = year
        response = await self._send(
            self.api, "GET", f"{API_HOST}/api/v1/subtitles", params=params
        )
        data = self._json(response, "Search")

        wanted = title.casefold()
        ranked: list[tuple[tuple[bool, bool, int], Subtitle]] = []
        seen: set[int] = set()
        for item in data.get("data") or []:
            attributes = item.get("attributes") or {}
            feature = attributes.get("feature_details") or {}
            files = attributes.get("files") or []
            movie = str(feature.get("title") or feature.get("movie_name") or title)
            for number, file in enumerate(files, start=1):
                file_id = file.get("file_id")
                if not file_id or file_id in seen:
                    continue
                seen.add(file_id)
                release = attributes.get("release") or file.get("file_name") or ""
                if len(files) > 1:
                    release = f"CD{number} {release}"
                subtitle = Subtitle(
                    file_id=int(file_id),
                    title=movie,
                    year=feature.get("year") or None,
                    language=str(attributes.get("language") or language).lower(),
                    release=" ".join(str(release).split()),
                )
                # Exact titles first, then complete files, then most downloaded.
                rank = (
                    movie.casefold() != wanted,
                    len(files) > 1,
                    -int(attributes.get("download_count") or 0),
                )
                ranked.append((rank, subtitle))
        ranked.sort(key=lambda pair: pair[0])
        return [subtitle for _, subtitle in ranked[:MAX_RESULTS]]

    async def download(self, file_id: int) -> bytes:
        """Download one subtitle. This uses up one of the daily downloads."""
        token = await self._get_token()
        response = await self._request_link(file_id, token)
        if response.status_code == 401:
            token = await self._get_token(rejected=token)
            response = await self._request_link(file_id, token)
        if response.status_code == 406:
            raise SubtitleError(
                f"Daily download limit reached: {response.text[:300]}",
                "😔 Today's download limit has been reached. Please try again "
                "tomorrow, or pick a subtitle that was already downloaded.",
            )
        data = self._json(response, "Download")
        link = data.get("link")
        if not link:
            raise SubtitleError(f"No download link: {data.get('message')}", TRY_LATER)
        log.info("OpenSubtitles downloads left today: %s", data.get("remaining"))

        file_response = await self._send(self.files, "GET", link)
        if not file_response.is_success:
            raise SubtitleError(
                f"Subtitle file: HTTP {file_response.status_code}", TRY_LATER
            )
        content = file_response.content
        # Every .srt has "-->" timestamps (UTF-16 files have NUL bytes in between).
        if b"-->" not in content.replace(b"\x00", b""):
            raise SubtitleError(
                f"File {file_id} is not a valid .srt",
                "⚠️ That subtitle file is broken. Please choose another one.",
            )
        return content

    async def _request_link(self, file_id: int, token: str) -> httpx.Response:
        return await self._send(
            self.api,
            "POST",
            f"{self.base_url}/api/v1/download",
            json={"file_id": file_id, "sub_format": "srt"},
            headers={"Authorization": f"Bearer {token}"},
        )


# --------------------------------------------------------------------------
# Shared state
# --------------------------------------------------------------------------


class Services:
    def __init__(self, config: Config) -> None:
        self.config = config
        self.cache = Cache(DB_PATH, CACHE_DIR)
        self.api = OpenSubtitles(config)
        self._locks: WeakValueDictionary[int, asyncio.Lock] = WeakValueDictionary()

    async def get_subtitle(self, file_id: int) -> bytes:
        """Return a subtitle from the cache, downloading it only when needed."""
        # The lock makes simultaneous taps on one subtitle share a single download.
        lock = self._locks.setdefault(file_id, asyncio.Lock())
        async with lock:
            content = self.cache.read(file_id)
            if content:
                log.info("Subtitle %s served from cache", file_id)
                return content
            content = await self.api.download(file_id)
            try:
                self.cache.store(file_id, content)
            except (OSError, sqlite3.Error):
                # The download is already paid for, so still send it.
                log.exception("Could not save subtitle %s to the cache", file_id)
            return content


def services(context: ContextTypes.DEFAULT_TYPE) -> Services:
    return context.application.bot_data["services"]


# --------------------------------------------------------------------------
# Forced subscription
# --------------------------------------------------------------------------

JOIN_TEXT = (
    "🔒 To use this bot, please subscribe to our channel first.\n\n"
    "Then tap “✅ I Joined”."
)
CHECK_FAILED_TEXT = (
    "⚠️ I can't check your subscription right now. Please try again later."
)


async def is_subscribed(
    context: ContextTypes.DEFAULT_TYPE, user_id: int
) -> bool | None:
    """True or False, or None when Telegram can't tell us."""
    channel = services(context).config.channel
    try:
        member = await context.bot.get_chat_member(channel, user_id)
    except TelegramError as exc:
        reason = str(exc).lower().replace("_", " ")
        if isinstance(exc, BadRequest) and (
            "user not found" in reason or "participant id invalid" in reason
        ):
            return False
        log.error(
            "Subscription check failed for channel %s: %s. Make sure the bot is an "
            "ADMIN of the channel and REQUIRED_CHANNEL is correct.",
            channel,
            exc,
        )
        return None
    if member.status == ChatMemberStatus.RESTRICTED:
        return bool(getattr(member, "is_member", False))
    return member.status not in (ChatMemberStatus.LEFT, ChatMemberStatus.BANNED)


def join_keyboard(link: str) -> InlineKeyboardMarkup:
    return InlineKeyboardMarkup(
        [
            [InlineKeyboardButton("📢 Join channel", url=link)],
            [InlineKeyboardButton("✅ I Joined", callback_data="joined")],
        ]
    )


async def require_subscription(
    message: Message, user_id: int, context: ContextTypes.DEFAULT_TYPE
) -> bool:
    """Return True for subscribers. Otherwise explain what to do."""
    subscribed = await is_subscribed(context, user_id)
    if subscribed:
        return True
    if subscribed is None:
        await message.reply_text(CHECK_FAILED_TEXT)
    else:
        link = services(context).config.channel_link
        await message.reply_text(JOIN_TEXT, reply_markup=join_keyboard(link))
    return False


# --------------------------------------------------------------------------
# Handlers
# --------------------------------------------------------------------------

WELCOME_TEXT = (
    "🎬 Send me a movie name and I'll find subtitles for it.\n\n"
    "Example: Inception 2010"
)


def language_keyboard(query_id: int) -> InlineKeyboardMarkup:
    return InlineKeyboardMarkup(
        [
            [
                InlineKeyboardButton(label, callback_data=f"lang:{query_id}:{code}")
                for code, label in LANGUAGES.items()
            ]
        ]
    )


def language_prompt(query: str) -> str:
    return f"🎬 <b>{html.escape(query)}</b>\n\nChoose the subtitle language:"


async def answer(query: CallbackQuery, text: str | None = None) -> None:
    """Answer a button tap. Telegram rejects answers to old taps; ignore that."""
    try:
        await query.answer(text, show_alert=text is not None)
    except BadRequest as exc:
        log.debug("Could not answer callback: %s", exc)


async def start(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    if await require_subscription(
        update.effective_message, update.effective_user.id, context
    ):
        await update.effective_message.reply_text(WELCOME_TEXT)


async def on_movie_name(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    message = update.effective_message
    text = " ".join(message.text.split())
    if len(text) > MAX_QUERY_LENGTH:
        await message.reply_text("That's too long. Please send only the movie name.")
        return

    # Saved before the check so the search can continue after "I Joined".
    query_id = message.message_id
    queries = context.user_data.setdefault("queries", {})
    queries[query_id] = text
    while len(queries) > REMEMBERED_QUERIES:
        del queries[next(iter(queries))]
    context.user_data["pending"] = query_id

    if not await require_subscription(message, update.effective_user.id, context):
        return
    context.user_data.pop("pending", None)
    await message.reply_text(
        language_prompt(text),
        parse_mode=ParseMode.HTML,
        reply_markup=language_keyboard(query_id),
    )


async def on_joined(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    query = update.callback_query
    subscribed = await is_subscribed(context, query.from_user.id)
    if not subscribed:
        await answer(
            query,
            CHECK_FAILED_TEXT
            if subscribed is None
            else "❌ You haven't joined the channel yet.",
        )
        return
    await answer(query)
    query_id = context.user_data.pop("pending", None)
    movie = context.user_data.get("queries", {}).get(query_id)
    if movie:
        await query.edit_message_text(
            language_prompt(movie),
            parse_mode=ParseMode.HTML,
            reply_markup=language_keyboard(query_id),
        )
    else:
        await query.edit_message_text(f"✅ Thank you!\n\n{WELCOME_TEXT}")


async def on_language(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    query = update.callback_query
    await answer(query)
    if not await require_subscription(query.message, query.from_user.id, context):
        return

    _, query_id, language = query.data.split(":")
    movie = context.user_data.get("queries", {}).get(int(query_id))
    if not movie:
        await query.message.reply_text(
            "That search has expired. Please send the movie name again."
        )
        return

    title = html.escape(movie)
    label = LANGUAGES[language]
    status = await query.message.reply_text(f"🔎 Searching for {movie}…")
    try:
        results = await services(context).api.search(movie, language)
    except SubtitleError as exc:
        log.error("Search for %r failed: %s", movie, exc)
        await status.edit_text(exc.user_message)
        return

    if not results:
        await status.edit_text(
            f"😕 No {label} subtitles found for <b>{title}</b>.\n\n"
            "Check the spelling, try the original title, or choose another language.",
            parse_mode=ParseMode.HTML,
            reply_markup=language_keyboard(int(query_id)),
        )
        return

    services(context).cache.remember(results)
    # Button labels are cut off on phones, so release names go in the text.
    lines = [f"🎬 Results for <b>{title}</b>:", ""]
    buttons = []
    for number, subtitle in enumerate(results, start=1):
        lines.append(
            f"{number}. <b>{html.escape(subtitle.name)}</b>\n"
            f"<i>{html.escape(subtitle.release[:150] or 'Unknown release')}</i>"
        )
        name = LANGUAGES.get(subtitle.language, subtitle.language)
        year = subtitle.year or "year unknown"
        buttons.append(
            [
                InlineKeyboardButton(
                    f"{number}. {subtitle.title[:35]} ({year}) · {name}",
                    callback_data=f"get:{subtitle.file_id}",
                )
            ]
        )
    lines += ["", "Tap one to download it:"]
    await status.edit_text(
        "\n".join(lines),
        parse_mode=ParseMode.HTML,
        reply_markup=InlineKeyboardMarkup(buttons),
    )


async def on_download(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    query = update.callback_query
    await answer(query)
    if not await require_subscription(query.message, query.from_user.id, context):
        return

    cache = services(context).cache
    file_id = int(query.data.split(":")[1])
    subtitle = cache.get(file_id)
    if not subtitle:
        await query.message.reply_text(
            "That result has expired. Please send the movie name again."
        )
        return

    try:
        content = await services(context).get_subtitle(file_id)
    except SubtitleError as exc:
        log.error("Download of %s failed: %s", file_id, exc)
        await query.message.reply_text(exc.user_message)
        return

    language = LANGUAGES.get(subtitle.language, subtitle.language)
    await query.message.reply_document(
        document=content,
        filename=subtitle.filename,
        caption=f"🎬 {subtitle.name[:200]}\n{language}",
    )
    cache.count_sent(file_id)


async def on_error(update: object, context: ContextTypes.DEFAULT_TYPE) -> None:
    log.error("Unhandled error", exc_info=context.error)
    if isinstance(update, Update) and update.effective_message:
        try:
            await update.effective_message.reply_text(
                "⚠️ Something went wrong. Please try again."
            )
        except TelegramError:
            log.warning("Could not tell the user about the error")


# --------------------------------------------------------------------------
# Startup
# --------------------------------------------------------------------------


async def on_startup(app: Application) -> None:
    state = Services(app.bot_data["config"])
    app.bot_data["services"] = state
    channel = state.config.channel
    try:
        me = await app.bot.get_chat_member(channel, app.bot.id)
        is_admin = me.status == ChatMemberStatus.ADMINISTRATOR
        problem = f"the bot's status there is '{me.status}'"
    except TelegramError as exc:
        is_admin, problem = False, str(exc)
    if is_admin:
        log.info("The bot is an admin of %s", channel)
    else:
        log.error(
            "The bot is not an admin of %s (%s). Add it as an admin, or nobody "
            "will be able to pass the subscription check.",
            channel,
            problem,
        )


async def on_shutdown(app: Application) -> None:
    state: Services | None = app.bot_data.get("services")
    if state:
        await state.api.close()
        state.cache.close()


def build_application(config: Config) -> Application:
    app = (
        ApplicationBuilder()
        .token(config.bot_token)
        .concurrent_updates(True)
        .post_init(on_startup)
        .post_shutdown(on_shutdown)
        .build()
    )
    app.bot_data["config"] = config
    private = filters.ChatType.PRIVATE
    app.add_handler(CommandHandler(["start", "help"], start, filters=private))
    app.add_handler(
        MessageHandler(private & filters.TEXT & ~filters.COMMAND, on_movie_name)
    )
    app.add_handler(CallbackQueryHandler(on_joined, pattern=r"^joined$"))
    app.add_handler(
        CallbackQueryHandler(
            on_language, pattern=rf"^lang:\d+:({'|'.join(LANGUAGES)})$"
        )
    )
    app.add_handler(CallbackQueryHandler(on_download, pattern=r"^get:\d+$"))
    app.add_error_handler(on_error)
    return app


def main() -> None:
    app = build_application(load_config())
    log.info("Bot is starting. Subtitles are stored in %s", DATA_DIR)
    if os.getenv("RAILWAY_ENVIRONMENT_NAME") and not VOLUME_PATH:
        log.warning("No Railway volume attached: saved subtitles will be lost on deploy")
    app.run_polling(allowed_updates=[Update.MESSAGE, Update.CALLBACK_QUERY])


if __name__ == "__main__":
    main()
