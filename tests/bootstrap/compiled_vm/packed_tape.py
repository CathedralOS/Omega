"""Inspect a packed Alpha tape with the hosted Omega reader and optionally compare plain Alpha."""

import argparse
from contextlib import nullcontext
import hashlib
from pathlib import Path
import subprocess
import tempfile


def audit(inspector, tape_path, plain_path):
    # Only report an identity after the inspector accepts the complete tape.
    with tape_path.open("rb") as tape, tempfile.TemporaryFile() as normalized:
        result = subprocess.run([inspector], stdin=tape, stdout=normalized, stderr=subprocess.PIPE)
        if result.returncode:
            raise ValueError(result.stderr.decode("utf-8", "replace").strip() or
                             f"inspector exited {result.returncode}")
        normalized.seek(0)
        digest = hashlib.sha256()
        offset = 0
        with plain_path.open("rb") if plain_path is not None else nullcontext() as plain:
            for block in iter(lambda: normalized.read(64 * 1024), b""):
                if plain is not None:
                    expected = plain.read(len(block))
                    if expected != block:
                        mismatch = next((i for i, (a, b) in enumerate(zip(block, expected))
                                         if a != b), len(expected))
                        raise ValueError(f"plain Alpha differs at byte {offset + mismatch}")
                offset += len(block)
                digest.update(block)
            if plain is not None and plain.read(1):
                raise ValueError(f"plain Alpha has trailing bytes at byte {offset}")
        return f"{result.stderr.decode('ascii').strip()}, sha256={digest.hexdigest()}"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--inspector", default="packed_alpha", help="built Omega inspector executable")
    parser.add_argument("tape", type=Path)
    parser.add_argument("plain", nargs="?", type=Path, help="ordinary instructions assembled at address zero")
    args = parser.parse_args()
    try:
        print(audit(args.inspector, args.tape, args.plain))
    except (ValueError, OSError) as error:
        parser.exit(1, f"{parser.prog}: {error}\n")


if __name__ == "__main__":
    main()
