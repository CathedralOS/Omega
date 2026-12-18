"""Check the built Omega inspector, its reporting command, and the independent seed reader."""

import hashlib
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from packed_tape import audit
from packed_tape_reference import inspect

BASE = 0x28000000


def tape(tokens, size, entries=(), gap=b""):
    header = bytearray(62)
    for pos, reg, value in ((0, 3, 62 + len(gap)), (13, 12, 16 * len(entries)),
                            (29, 12, len(tokens)), (42, 1, BASE), (52, 2, BASE + size)):
        struct.pack_into("<BBQ", header, pos, 1, reg, value)
    table = b"".join(bytes([len(entry)]) + entry.ljust(15, b"\xff") for entry in entries)
    return header + gap + table + tokens


def main(inspector):
    # Alternate dictionary and inline literals for the complete Alpha opcode
    # table. A literal imm has all bits set, which must survive unchanged.
    plain = bytearray()
    entries = []
    tokens = bytearray()
    for op, width in enumerate((2, 10, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 9, 10, 10, 11, 11, 2, 2, 9, 1)):
        instruction = bytes([op]) + b"\xff" * (width - 1)
        encoded = instruction
        if op in (12, 13, 14, 15, 16, 19):
            instruction = instruction[:-8] + struct.pack("<Q", len(plain))
            encoded = encoded[:-8] + struct.pack("<Q", BASE + len(plain))
        plain.extend(instruction)
        if op % 2:
            tokens.append(16 + len(entries))
            entries.append(encoded)
        else:
            tokens.extend(bytes([width]) + encoded)
    packed = tape(tokens, len(plain), entries, b"\x99\xab")
    expected = hashlib.sha256(plain).hexdigest()
    assert inspect(packed, plain) == (len(plain), 6, expected)
    with tempfile.TemporaryDirectory() as temp:
        case = Path(temp) / "packed"
        comparison = Path(temp) / "ordinary"
        case.write_bytes(packed)
        comparison.write_bytes(plain)
        report = f"{len(plain)} plain Alpha bytes, 6 rebased branches and calls, sha256={expected}"
        assert audit(inspector, case, comparison) == report
        assert audit(inspector, case, None) == report
        for wrong in (plain[:-1], plain + b"x", bytes([255]) + plain[1:]):
            comparison.write_bytes(wrong)
            try:
                audit(inspector, case, comparison)
            except ValueError as error:
                assert "plain Alpha" in str(error), error
            else:
                raise AssertionError("accepted a mismatched plain file")

    # End itself is a legal target. A higher target and a high nonzero word
    # must both fail, including when their low bytes would be admitted.
    def branch(target):
        return b"\x09\x0c" + struct.pack("<Q", target)

    last = subprocess.run([inspector], input=tape(branch(BASE + 9), 9), capture_output=True, check=True)
    assert last.stdout == b"\x0c" + struct.pack("<Q", 9)
    highest = tape(b"\xff", 1, [b"\xff"] * 239 + [b"\x14"])
    assert inspect(highest)[0] == 1
    assert subprocess.run([inspector], input=highest, capture_output=True, check=True).stdout == b"\x14"
    bad = [tape(b"\x00", 1), b"", bytes([255]) + packed[1:], packed + b"x", packed[:-1],
           tape(b"\x01\x14", 2), tape(b"\x02\x14", 1), tape(b"\x0c", 1),
           tape(b"\x10", 1), tape(b"\x10", 1, [b""]),
           tape(b"\x10", 1, [b"\x16"]), tape(b"\x10", 1, [b"\x14\x00"]),
           tape(branch(BASE - 1), 9), tape(branch(BASE + 10), 9), tape(branch((1 << 40) | BASE), 9)]
    # A dictionary token can cross the declared end even when the packed
    # bytes fit. Refuse at that instruction before scanning the invalid tail.
    overrun = tape(b"\x10\x10\x00", 3, [b"\x00\x00"])
    try:
        inspect(overrun)
    except ValueError as error:
        assert "exceeds the expanded code interval" in str(error), error
    else:
        raise AssertionError("accepted a dictionary expansion past the end")
    bad.append(overrun)
    for pos, word in ((2, 61), (2, 0xFFFFFFFFFFFFFFFF), (15, 17), (15, 3856),
                      (31, 16777212), (44, BASE + 1), (54, BASE), (54, 0x30000001)):
        damaged = bytearray(packed)
        struct.pack_into("<Q", damaged, pos, word)
        bad.append(damaged)
    for index, data in enumerate(bad):
        try:
            inspect(data)
        except ValueError:
            pass
        else:
            raise AssertionError(f"independent reader accepted malformed tape {index}")
        result = subprocess.run([inspector], input=data, capture_output=True)
        assert result.returncode == 1 and result.stderr.strip(), (index, result)
    print(f"all 21 opcodes, six relocated transfers, three comparison mismatches and {len(bad)} malformed tapes passed")


if __name__ == "__main__":
    main(sys.argv[1])
