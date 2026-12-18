"""Run Console output invariants on a packed Epsilon evaluator with a direct Delta interpreter."""
from argparse import ArgumentParser
from pathlib import Path
import struct
import subprocess


def program(closure):
    helpers = Path(__file__).with_name("runtime-invariants")
    source = closure + b"\n" + b"\n".join([
        (helpers / "support.delta").read_bytes(),
        (helpers / "observations.delta").read_bytes(),
        Path(__file__).with_name("console_output.delta").read_bytes(),
    ])
    # Tag 5 returns the accumulated output, starting with 'A'. Tag 3 carries
    # the internal-error offset. Tag 1 carries the trap kind and prior output.
    internal = b"\x03\x00\x00\x00\x00"
    expected = (
        b"\x05A\x00\xff\n\x05A\xff\n\x05A\n"  # full, suffix and empty literal views
        + internal * 2                     # end past backing and negative start
        + internal * 4                     # dead place, array, view and sum element
        + internal + b"\x01\x05A"           # -1 as line element, then as single byte
        + b"\x05A\x00\n\x05A\x00"             # 0
        + b"\x05A\xff\n\x05A\xff"             # 255
        + internal + b"\x01\x05A"           # 256
    )
    return source, expected


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("evaluator_source", type=Path, help="packed Delta evaluator, without its entry")
    parser.add_argument("interpreter", type=Path, help="direct Delta interpreter executable")
    args = parser.parse_args()
    source, expected = program(args.evaluator_source.read_bytes())
    observation = subprocess.run([args.interpreter], input=struct.pack("<I", len(source)) + source,
                                 capture_output=True)
    if observation.returncode or observation.stderr or observation.stdout != expected:
        raise SystemExit(f"Console returned {observation.returncode}, stdout {observation.stdout.hex()}, "
                         f"stderr {observation.stderr!r}, expected {expected.hex()}")
    print("Console output observations passed")
