"""Inspect a Rust-published Psi program through both ordinary command lines."""

from functools import cache
import argparse
import os
from pathlib import Path
import runpy
import struct
import subprocess
import tempfile
from threading import Thread

from saved_psi_build_products import check_build_products, check_integer_equality, check_publication_encodings
from saved_psi_calls import check_direct_calls


def run(compiler, root, args, expected):
    result = subprocess.run(
        [compiler, *args], cwd=root, stdin=subprocess.DEVNULL, capture_output=True,
        text=True, timeout=120,
    )
    if result.returncode not in ((0, 1) if expected is None else (expected,)):
        raise AssertionError(f"{compiler} {args}: exit {result.returncode}\n{result.stdout}{result.stderr}")
    if result.returncode and result.stdout:
        raise AssertionError(f"refused inspection printed a partial program: {result.stdout}")
    return result.stdout


@cache
def fingerprint_function():
    vectors = Path(__file__).resolve().parents[3] / "tests/bootstrap/conformance/vectors.py"
    return runpy.run_path(str(vectors))["blake3_digest"]


def republish(raw, new_payload):
    """Rebind all three identities of an unoptimized, debug-free v4 fixture."""
    if raw[:10] != b"PSIART\0\0\x04\0" or raw[26] != 0:
        raise AssertionError("expected a debug-free v4 envelope")
    semantic_size, opt_size = struct.unpack_from("<QQ", raw, 10)
    opt = 35 + semantic_size
    publication = opt + opt_size
    evidence = publication + 8 + struct.unpack_from("<Q", raw, publication)[0]
    if raw[evidence:evidence + 8] != b"PSIOEVD\0":
        raise AssertionError("missing operation evidence")
    digest = fingerprint_function()
    domain = b"psi-terminal-semantic-fingerprint\0"
    before = digest(domain + struct.pack("<Q", semantic_size) + raw[35:opt])
    after = digest(domain + struct.pack("<Q", len(new_payload)) + new_payload)
    result = bytearray(raw[:35] + new_payload + raw[opt:])
    struct.pack_into("<Q", result, 10, len(new_payload))
    delta = len(new_payload) - semantic_size
    for old in (publication - 66, publication - 32, evidence + 12):
        start = old + delta
        if result[start:start + 32] != before:
            raise AssertionError("unexpected reference fingerprint")
        result[start:start + 32] = after
    return result


def fifo_inspection(root, data, inspected, receiver, maximum, expected):
    fifo = root / f"stream-{maximum}.psi"
    os.mkfifo(fifo)

    def write_chunks():
        try:
            with fifo.open("wb", buffering=0) as stream:
                for first in range(0, len(data), 733):
                    stream.write(data[first:first + 733])
        except BrokenPipeError:
            pass

    writer = Thread(target=write_chunks, daemon=True)
    writer.start()
    result = inspected(receiver, fifo, "--max-psi-input-bytes", str(maximum), expected=expected)
    writer.join(timeout=10)
    if writer.is_alive():
        raise AssertionError("inspector did not consume its streamed input")
    return result


def checks(producer, receiver, root):
    sources = root / "author"
    sources.mkdir()
    (sources / "build.omg").write_text(
        'machine build(builder: @mutable BuildPlan) { builder.product = BuildProduct::Package { name: "inspect-saved" }; }\n'
    )
    (sources / "main.omg").write_text("machine tick(x: u32) -> u32 { x +% 1u32 }\n")
    artifact = root / "tick.psi"
    run(producer, sources, ["psi", "inspect", "--machine", "tick", "--output", artifact, "main.omg"], 0)
    raw = artifact.read_bytes()
    if raw[:10] != b"PSIART\0\0\x04\0":
        raise AssertionError("named inspection did not publish a v4 artifact")
    semantic_size, opt_size = struct.unpack_from("<QQ", raw, 10)
    if raw[26] != 0 or len(raw) >= 131072:
        raise AssertionError("small saved program unexpectedly contains debug data or exceeds 128 KiB")
    publication_size = struct.unpack_from("<Q", raw, 27)[0]
    semantic = 35
    opt = semantic + semantic_size
    publication = opt + opt_size
    if publication + publication_size != len(raw):
        raise AssertionError("incomplete producer output")
    metadata_size = struct.unpack_from("<Q", raw, publication)[0]
    evidence = publication + 8 + metadata_size
    if raw[evidence:evidence + 8] != b"PSIOEVD\0":
        raise AssertionError("missing operation evidence in named inspection product")

    def inspected(compiler, file, *extra, expected=0):
        return run(compiler, root, ["psi", "inspect", "--artifact", file, *extra], expected)

    reference = inspected(producer, artifact)
    for needed in ("WrappingIntegerAdd", "IntegerConstant", "terminator machine=", "psi program_fingerprint="):
        if needed not in reference:
            raise AssertionError(f"Rust inspection did not establish {needed}")
    for limit in ([], ["--max-psi-input-bytes", str(len(raw))]):
        result = inspected(receiver, artifact, *limit)
        if result != reference:
            raise AssertionError(f"public inspectors disagree\nRust:\n{reference}\nOmega:\n{result}")
    for compiler in (producer, receiver):
        inspected(compiler, artifact, "--max-psi-input-bytes", str(len(raw) - 1), expected=1)

    # Both a v3 module without publication and a v4 declaration without its
    # optional evidence section retain the same portable program identity.
    alternatives = {
        "unpublished-v3": raw[:8] + struct.pack("<H", 3) + raw[10:27] + raw[semantic:publication],
        "published-without-evidence": raw[:27] + struct.pack("<Q", 8 + metadata_size) + raw[semantic:evidence],
    }
    for name, content in alternatives.items():
        path = root / f"{name}.psi"
        path.write_bytes(content)
        for compiler in (producer, receiver):
            if inspected(compiler, path) != reference:
                raise AssertionError(f"{name} changed the program summary")

    controls = {"unframed": raw[semantic:opt], "truncated": raw[:-1], "trailing": raw + b"!"}
    for name, position in {
        "envelope-version": 8, "semantic-version": semantic + 8, "callable-tag": semantic + 13,
        "optimization-version": opt + 8, "optimization-output": publication - 1,
        "declaration-text": publication + 8 + 10, "evidence-identity": evidence + 12,
        "evidence-count": evidence + 44,
    }.items():
        changed = bytearray(raw)
        if name == "declaration-text":
            changed[position] = 0xff
        elif name == "callable-tag":
            changed[position] = 0xff
        else:
            changed[position] ^= 1
        controls[name] = changed
    metadata = raw[publication + 8:evidence]
    # The serialized named declaration ends with empty entry owners, Ok(empty
    # calling owners), and empty calling locations. A well-formed owner row for
    # a declaration the module does not have must fail at attachment.
    if metadata[-4:] != bytes(4):
        raise AssertionError("expected the isolated named declaration's empty owner lists")
    new_owner = bytes([1]) + struct.pack("<I", 1) + bytes([1, 1]) + b"x"
    invalid_declaration = metadata[:-4] + new_owner + metadata[-3:]
    changed = bytearray(raw[:publication] + struct.pack("<Q", len(invalid_declaration)) + invalid_declaration + raw[evidence:])
    struct.pack_into("<Q", changed, 27, len(changed) - publication)
    controls["unknown-declaration-owner"] = changed

    payload = raw[semantic:opt]
    # Encode the wrapping add row in this source program independently to find
    # its ID and operands without relying on any producer's string-table size.
    add = struct.pack("<QBBBQBBHQBQQB", 2, 0, 0, 1, 4, 2, 2, 32, 0, 3, 1, 3, 0)
    const = struct.pack("<QBBBQBBHQBBQQB", 1, 0, 0, 1, 3, 2, 2, 32, 0, 1, 2, 1, 0, 0)
    if payload.count(add) != 1 or payload.count(const) != 1:
        raise AssertionError("missing the independently encoded integer operation rows")
    add_at = payload.index(add)
    const_at = payload.index(const)
    def replace_semantic(offset, content):
        changed = bytearray(payload)
        changed[offset:offset + len(content)] = content
        return republish(raw, changed)

    controls["duplicate-operation-with-updated-fingerprints"] = replace_semantic(add_at, struct.pack("<Q", 1))
    terminator = struct.pack("<BQQI", 2, 1, 4, 0)
    if payload[add_at + len(add):add_at + len(add) + len(terminator)] != terminator:
        raise AssertionError("missing this block's return edge")
    controls["absent-return-with-updated-fingerprints"] = replace_semantic(add_at + len(add) + 9, struct.pack("<Q", 99))
    controls["nonempty-trailing-catalog-with-updated-fingerprints"] = replace_semantic(semantic_size - 4, struct.pack("<I", 1))
    alternate = root / "new-constant.psi"
    alternate.write_bytes(replace_semantic(const_at + 33, struct.pack("<Q", 19)))
    changed_reference = inspected(producer, alternate)
    if "Unsigned(19)" not in changed_reference or changed_reference == reference:
        raise AssertionError("modified constant did not change the decoded program")
    if inspected(receiver, alternate) != changed_reference:
        raise AssertionError("changed constant or its fingerprint was not decoded")
    for name, content in controls.items():
        path = root / f"{name}.psi"
        path.write_bytes(content)
        for compiler in (producer, receiver):
            inspected(compiler, path, expected=1)

    # Rebuild the intern table with extra distinct names. This expands linear
    # byte-scanning work while leaving the number of operation comparisons
    # unchanged. Rust's public loader checks the resulting canonical module.
    count = struct.unpack_from("<I", payload, 22)[0]
    end = 26
    for _ in range(count):
        end += 4 + struct.unpack_from("<I", payload, end)[0]
    identifiers = [bytes([65 + i]) * 600_000 for i in range(8)]
    expanded = bytearray(payload)
    expanded[end:end] = b"".join(struct.pack("<I", len(name)) + name for name in identifiers)
    struct.pack_into("<I", expanded, 22, count + len(identifiers))
    catalog = root / "large-identity-catalog.psi"
    catalog.write_bytes(republish(raw, expanded))
    expected = inspected(producer, catalog)
    if expected.splitlines()[:-1] != reference.splitlines()[:-1] or inspected(receiver, catalog) != expected:
        raise AssertionError("large identity catalog changed the rendered machine")

    wide_arguments = ", ".join(f"x_{i}: u32" for i in range(640))
    for name, source in (
        ("pair", "machine pair(left: u64, right: u64) -> u64 { left +% right }"),
        ("constant", "machine constant() -> u32 { 37u32 }"),
        ("wide", f"machine wide({wide_arguments}) -> u32 {{ 9u32 }}"),
    ):
        (sources / "main.omg").write_text(source + "\n")
        path = root / f"{name}.psi"
        run(producer, sources, ["psi", "inspect", "--machine", name, "--output", path, "main.omg"], 0)
        length = path.stat().st_size
        if name == "wide" and length <= 131072:
            raise AssertionError("wide program did not exercise the legacy size boundary")
        expected = inspected(producer, path)
        if inspected(receiver, path) != expected:
            raise AssertionError(f"saved {name} summary differs across implementations")
        if inspected(receiver, path, "--max-psi-input-bytes", str(length)) != expected:
            raise AssertionError(f"saved {name} failed at its exact byte limit")
        inspected(receiver, path, "--max-psi-input-bytes", str(length - 1), expected=1)
        if name == "wide" and hasattr(os, "mkfifo"):
            data = path.read_bytes()
            if fifo_inspection(root, data, inspected, receiver, length, 0) != expected:
                raise AssertionError("short reads changed the wide program's summary")
            fifo_inspection(root, data, inspected, receiver, length - 1, 1)

    check_direct_calls(producer, receiver, root, sources, run, inspected, republish)
    check_build_products(producer, receiver, root, run, inspected, republish)
    check_integer_equality(producer, receiver, root, run, inspected, republish)
    check_publication_encodings(producer, receiver, root, run, inspected)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("producer", type=Path)
    parser.add_argument("receiver", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="omega-saved-inspection-") as tmp:
        checks(args.producer.resolve(), args.receiver.resolve(), Path(tmp))


if __name__ == "__main__":
    main()
