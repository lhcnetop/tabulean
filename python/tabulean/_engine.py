"""The bridge to `tabulean-engine`: one process that stays open and answers one line of JSON per request."""

import atexit
import json
import os
import pathlib
import shutil
import subprocess
import sys
import tempfile
import threading

from .exceptions import EngineError, from_code

PROTOCOL = 1
_EXE = "tabulean-engine" + (".exe" if os.name == "nt" else "")


def find():
    """The executable: $TABULEAN_ENGINE, the one inside the package, the one built in this checkout, or the one in PATH."""
    given = os.environ.get("TABULEAN_ENGINE")
    if given:
        if not os.path.isfile(given):
            raise EngineError(f"TABULEAN_ENGINE points to {given}, which does not exist")
        return given
    here = pathlib.Path(__file__).resolve().parent
    for p in (here / "bin" / _EXE, here.parent.parent / ".lake" / "build" / "bin" / _EXE):
        if p.is_file():
            return str(p)
    found = shutil.which("tabulean-engine")
    if found:
        return found
    raise EngineError("tabulean-engine was not found; build it with `lake build tabulean-engine` in the repository, "
                      "or set TABULEAN_ENGINE to its path")


class Engine:
    def __init__(self):
        self._lock = threading.Lock()
        self._proc = None
        self._pid = None

    def _start(self):
        flags = {"creationflags": subprocess.CREATE_NO_WINDOW} if os.name == "nt" else {}
        exe = find()
        try:
            self._proc = subprocess.Popen([exe], stdin=subprocess.PIPE, stdout=subprocess.PIPE, **flags)
        except OSError as e:
            raise EngineError(f"cannot start {exe}: {e}") from e
        self._pid = os.getpid()
        got = self._send({"command": "version"}).get("protocol")
        if got != PROTOCOL:
            self._stop()
            raise EngineError(f"{exe} speaks protocol {got}, and this package needs protocol {PROTOCOL}; rebuild the engine")

    def _stop(self):
        p, self._proc = self._proc, None
        # after a fork the process belongs to the parent: only forget it
        if p is not None and self._pid == os.getpid():
            p.kill()
            p.wait()
            for pipe in (p.stdin, p.stdout):
                try:
                    pipe.close()
                except OSError:
                    pass

    def _send(self, request):
        line = json.dumps(request).encode("ascii") + b"\n"
        try:
            self._proc.stdin.write(line)
            self._proc.stdin.flush()
            line = self._proc.stdout.readline()
        except OSError:
            line = b""
        except BaseException:
            # interrupted in the middle of an answer: the next request needs a new process
            self._stop()
            raise
        if not line.endswith(b"\n"):
            code = self._proc.wait()
            self._stop()
            raise EngineError(f"tabulean-engine stopped with exit code {code}; it may have run out of memory")
        return json.loads(line)

    def ask(self, command, **request):
        with self._lock:
            if self._proc is None or self._pid != os.getpid():
                self._proc = None
                self._start()
            r = self._send({"command": command, **request})
        if not r["ok"]:
            raise from_code(r["error"]["code"], r["error"]["message"])
        return r

    def close(self):
        with self._lock:
            self._stop()


engine = Engine()
atexit.register(engine.close)

_tmp = None
_count = 0
_tmp_lock = threading.Lock()


def _after_fork():
    # another thread of the parent may have held these locks
    global _tmp, _tmp_lock
    engine._lock = threading.Lock()
    _tmp, _tmp_lock = None, threading.Lock()


if hasattr(os, "register_at_fork"):
    os.register_at_fork(after_in_child=_after_fork)


def _remove_dir(path, pid):
    if os.getpid() == pid:
        shutil.rmtree(path, ignore_errors=True)


def temp_path():
    """A new file name in the temporary folder of this process, which is removed at exit."""
    global _tmp, _count
    with _tmp_lock:
        if _tmp is None:
            _tmp = tempfile.mkdtemp(prefix="tabulean-")
            atexit.register(_remove_dir, _tmp, os.getpid())
        _count += 1
        return os.path.join(_tmp, f"{os.getpid()}-{_count}.parquet")


def remove(path, pid):
    if os.getpid() == pid:
        try:
            os.remove(path)
        except OSError:
            pass


def engine_path(path):
    """The path as the engine needs it: absolute and, on Windows, with the prefix that allows more than 260 characters."""
    path = os.path.abspath(path)
    if sys.platform == "win32" and len(path) >= 248 and not path.startswith("\\\\"):
        path = "\\\\?\\" + path
    try:
        path.encode("utf-8")
    except UnicodeEncodeError:
        raise ValueError(f"the path {path!r} is not valid Unicode") from None
    return path
