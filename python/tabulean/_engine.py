"""The bridge to `tabulean-engine`: one process that stays open and answers one request at a time.

A request is a line of JSON, with the buffers of a table after it when there is one; the answer has the same form."""

import atexit
import collections
import itertools
import json
import os
import pathlib
import shutil
import subprocess
import sys
import threading
import weakref

from .exceptions import DataLostError, EngineError, from_code

PROTOCOL = 2
# Windows copies each read and each write of a pipe to memory of the system, and one with many megabytes sometimes fails
_PIECE = 1 << 18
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


class Table:
    """A table in the memory of the engine. It goes away with this object."""

    __slots__ = ("id", "home", "__weakref__")

    def __init__(self):
        self.id = next(_ids)
        self.home = None  # the engine process that has it
        weakref.finalize(self, engine.drop, self.id).atexit = False


_ids = itertools.count(1)


class Engine:
    """One request at a time. A request runs in a thread of its own: an interrupt (Ctrl+C) stops the wait, and never leaves half a
    request in the pipe. The engine reads a whole request before it answers, so the two sides never write at the same time."""

    def __init__(self):
        self._lock = threading.Lock()
        self._proc = None
        self._pid = None
        self._left = False  # the running request was interrupted
        self._home = None  # what `Table.home` is for this process
        self._live = set()  # ids of its tables
        self._dead = collections.deque()  # ids of the tables to drop

    def _start(self):
        # its own session, so that Ctrl+C in the terminal does not reach it
        flags = {"creationflags": subprocess.CREATE_NO_WINDOW} if os.name == "nt" else {"start_new_session": True}
        exe = find()
        try:
            self._proc = subprocess.Popen([exe], stdin=subprocess.PIPE, stdout=subprocess.PIPE, **flags)
        except OSError as e:
            raise EngineError(f"cannot start {exe}: {e}") from e
        self._pid = os.getpid()
        self._home = (self._proc, self._pid)
        self._live.clear()
        self._dead.clear()
        got = self._send({"command": "version"})[0].get("protocol")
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

    def _send(self, request, pieces=(), head=None):
        """The answer, the memory with its buffers, and the position and size of each one after `head`."""
        p = self._proc
        try:
            p.stdin.write(json.dumps(request).encode("ascii") + b"\n")
            for b in pieces:
                for at in range(0, len(b), _PIECE):
                    p.stdin.write(b[at:at + _PIECE])
            p.stdin.flush()
            line = p.stdout.readline()
            if line.endswith(b"\n"):
                r = json.loads(line)
                return (r, *self._receive(p.stdout, r, head))
            why = "the answer is not complete"
        except (OSError, EOFError) as e:
            why = str(e)
        except BaseException:
            # the rest of the answer is still in the pipe
            self._stop()
            raise
        try:
            why = f"it stopped with exit code {p.wait(timeout=2)}; it may have run out of memory"
        except subprocess.TimeoutExpired:
            pass  # still running, but the conversation is broken
        self._stop()
        raise EngineError(f"tabulean-engine failed: {why}. The dataframes whose data was in its memory are lost")

    @staticmethod
    def _receive(pipe, r, head):
        places, end = [], 0
        for size in r.get("buffers", ()):
            places.append((end, size))
            end += size + -size % 64  # the alignment that Arrow recommends
        if not places:
            return None, places
        first = head(r, places, end) if head is not None else b""
        # 8 bytes more, for the end of an IPC stream
        data = bytearray(len(first) + end + 8)
        data[:len(first)] = first
        view = memoryview(data)[len(first):]
        for at, size in places:
            for k in range(at, at + size, _PIECE):
                part = view[k:min(k + _PIECE, at + size)]
                if pipe.readinto(part) != len(part):
                    raise EOFError("the answer is not complete")
        return data, [(len(first) + at, size) for at, size in places]

    def _drop_dead(self):
        """Needs the lock. `drop` has no answer."""
        ids = []
        while self._dead:
            ids.append(self._dead.popleft())
        if ids and self._proc is not None and self._pid == os.getpid():
            try:
                self._proc.stdin.write(json.dumps({"command": "drop", "tables": ids}).encode("ascii") + b"\n")
                self._proc.stdin.flush()
            except (OSError, ValueError):
                pass  # it stopped, and the tables with it

    def drop(self, table):
        # called by the garbage collector, in any thread and at any moment: it cannot wait for a request to end
        self._live.discard(table)
        self._dead.append(table)
        if not self._lock.locked():
            # not `acquire`: an interrupt right after it would leave the lock taken. This waits only if a request starts just now
            with self._lock:
                self._drop_dead()

    def _work(self, request, pieces, uses, makes, head):
        """Needs the lock."""
        if self._proc is not None and (self._pid != os.getpid() or self._proc.poll() is not None):
            self._stop()
        if self._proc is None:
            self._start()
        for t in uses:
            if t.home is not self._home:
                why = "in the parent process, before a fork" if t.home[1] != os.getpid() else "in a tabulean-engine that stopped"
                raise DataLostError(f"the data of this dataframe was in memory {why}; create the dataframe again")
        self._drop_dead()
        out = self._send(request, pieces, head)
        if out[0]["ok"]:
            for t in makes:
                t.home = self._home
                self._live.add(t.id)
        return out

    def ask(self, command, *, pieces=(), uses=(), makes=(), head=None, **request):
        return self.exchange(command, pieces=pieces, uses=uses, makes=makes, head=head, **request)[0]

    def exchange(self, command, *, pieces=(), uses=(), makes=(), head=None, **request):
        """`pieces`: the buffers that follow the request. `uses` and `makes`: tables. `head`: see `_receive`."""
        request = {"command": command, **request}
        done, got = threading.Event(), []
        turn = threading.Lock()  # never released: whoever takes it decides if the request runs or is given up

        def work():
            # only this thread takes and releases the lock: an interrupt can come at any point of the other one
            with self._lock:
                if not turn.acquire(blocking=False):
                    return
                try:
                    got.append((self._work(request, pieces, uses, makes, head), None))
                except BaseException as e:
                    got.append((None, e))
                finally:
                    self._left = False
                    self._drop_dead()
            done.set()
        try:
            threading.Thread(target=work, daemon=True).start()
            # on Windows only a wait with a limit lets Ctrl+C in
            while not done.wait(0.2):
                pass
        except BaseException:
            if turn.acquire(blocking=False):
                # the wait was for an interrupted request: the user wants it to stop
                if self._left:
                    self._kill()
            else:
                self._left = not done.is_set()
                # with no table to lose, stop the work at once
                if not self._live:
                    self._kill()
            raise
        out, error = got[0]
        if error is not None:
            raise error
        if not out[0]["ok"]:
            raise from_code(out[0]["error"]["code"], out[0]["error"]["message"])
        return out

    def _kill(self):
        # the thread that has the lock sees the end of the pipe and cleans up
        p = self._proc
        if p is not None and self._pid == os.getpid():
            p.kill()

    def close(self):
        self._kill()
        if self._lock.acquire(timeout=5):
            try:
                self._stop()
            finally:
                self._lock.release()


engine = Engine()
atexit.register(engine.close)

_files = itertools.count(1)


def _after_fork():
    # another thread of the parent may have held the lock
    engine._lock, engine._left = threading.Lock(), False
    engine._live, engine._dead = set(), collections.deque()


if hasattr(os, "register_at_fork"):
    os.register_at_fork(after_in_child=_after_fork)


def temp_name():
    """A file name that no other call returns, in this process or in another."""
    return f".tabulean-{os.getpid()}-{next(_files)}.parquet"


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
