"""Check bounded application reads over real loopback TCP while replacing an open file."""
from itertools import permutations
from pathlib import Path
import json
import os
import socket
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]


def observe(directory, ops, coverage):
    path = directory / "export"
    replacement = directory / "replacement"
    path.write_bytes(b"A")
    with path.open("rb", buffering=0) as held, socket.socket() as listener:
        listener.bind(("127.0.0.1", 0))
        listener.listen(1)
        with socket.create_connection(listener.getsockname(), timeout=3) as writer, listener.accept()[0] as reader:
            reader.settimeout(3)
            captured = None
            sent, received = bytearray(), bytearray()
            fin = False
            rows = []
            for op in ops:
                if "read" in op:
                    # A test barrier knows the count accepted by sendall. recv can
                    # return shorter chunks, so gather up to the requested limit.
                    size = min(op["read"]["limit"], len(sent) - len(received))
                    while size:
                        chunk = reader.recv(size)
                        if not chunk:
                            raise EOFError("peer closed while bytes were outstanding")
                        received.extend(chunk)
                        size -= len(chunk)
                else:
                    event = op["file"]["e"]
                    if event == "shutdown":
                        writer.shutdown(socket.SHUT_WR)
                        fin = True
                    elif event == "capture":
                        captured = list(path.read_bytes())
                    elif event in ("sendHeld", "sendPath"):
                        held.seek(0)
                        payload = held.read() if event == "sendHeld" else path.read_bytes()
                        try:
                            writer.sendall(payload)
                        except BrokenPipeError:
                            if not fin:
                                raise
                        else:
                            if fin:
                                raise AssertionError("write succeeded after shutdown")
                            sent.extend(payload)
                    elif "overwrite" in event:
                        path.write_bytes(bytes(event["overwrite"]["bytes"]))
                    elif "replace" in event:
                        replacement.write_bytes(bytes(event["replace"]["bytes"]))
                        replacement.replace(path)
                    else:
                        raise ValueError(event)
                waiting = len(sent) - len(received)
                if fin and waiting:
                    coverage.add("FIN with unread bytes")
                if 0 < len(received) < len(sent):
                    coverage.add("partial delivery")
                # With FIN issued, a positive-sized peek blocks until the
                # next byte or EOF and never consumes either application's data.
                eof = fin and reader.recv(1, socket.MSG_PEEK) == b""
                held.seek(0)
                rows.append(dict(path=list(path.read_bytes()), held=list(held.read()), captured=captured,
                                 sameInode=os.path.samestat(os.fstat(held.fileno()), path.stat()),
                                 sent=list(sent), readBytes=list(received), atEOF=eof))
            return rows


def main():
    operations = [{"file": {"e": e}} for e in [
        {"replace": {"bytes": [0, 255, 254]}}, "sendHeld", "sendPath", "shutdown"]]
    operations += [{"read": {"limit": n}} for n in (1, 10)]
    cases = list(permutations(operations))
    coverage = set()
    with tempfile.TemporaryDirectory() as tmp:
        for i in range(0, len(cases), 60):
            batch = cases[i:i + 60]
            wire = "".join(json.dumps(dict(id=j, input=ops)) + "\n" for j, ops in enumerate(batch))
            result = subprocess.run([ROOT / "lean/model/.lake/build/bin/model-replay", "process-io"],
                                    input=wire, text=True, capture_output=True, check=True)
            predictions = list(map(json.loads, result.stdout.splitlines()))
            assert len(predictions) == len(batch)
            for j, ops in enumerate(batch):
                real = observe(Path(tmp), ops, coverage)
                if predictions[j] != {"id": j, "output": real}:
                    raise AssertionError((ops, predictions[j], real))
    assert coverage == {"partial delivery", "FIN with unread bytes"}
    print(f"Process I/O: {len(cases)} schedules, {len(cases) * len(operations)} checkpoints matched")


if __name__ == "__main__":
    main()
