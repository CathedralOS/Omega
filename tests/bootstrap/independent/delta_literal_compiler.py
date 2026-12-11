#!/usr/bin/env python3
"""Build a seed-derived Delta construction compiler with packed byte literals."""
import argparse
import json
from pathlib import Path
import struct
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from compiled import ROOT, delta_request, execute, gamma_backend_source, pack, pack_delta_compiler, stamp
from independent.construct import digest
from independent.epsilon.wide_output import member_sum, replace_member
from independent.linux_image_compiler import build
from interpreted.alpha.reference.alpha_ref import observe


DELTA = ROOT / "bootstrap/delta/compiler"


def select_source(source, support):
    member = (DELTA / "implementation/lowering/literals.gamma").read_bytes()
    ordinary = b"(lowering_literal_tree (first decoded) (second decoded))"
    packed = b"(lowering_literal_packed_tree (first decoded) (second decoded))"
    selected = replace_member(member, ordinary, b"(if (eq (compilation_profile) 2) " + packed + b" " + ordinary + b")")
    lowering = (DELTA / "literal-words/lowering.gamma").read_bytes()
    source = replace_member(source, member, selected + lowering)

    # The selected lowering alone creates quoted-word atom 9. Counting and
    # publication share the ordinary atom emitter and its cached extent.
    atoms = (DELTA / "implementation/emission/atoms.gamma").read_bytes()
    dispatch = b"(if (eq kind 9) (emit_literal_word payload publish written) (fail))"
    source = replace_member(source, atoms, replace_member(atoms, b"(fail)", dispatch))

    # Only construction's final published support member gains the word decoder.
    tail = (DELTA / "support/construction.gamma").read_bytes()
    if not support.endswith(tail):
        raise ValueError("expected the construction adapter at the end of the canonical support")
    decoder = (DELTA / "literal-words/support.gamma").read_bytes()
    table = (DELTA / "implementation/emission/support.gamma").read_bytes()
    selected = table
    for old, new in (
        (str(len(support)).encode(), str(len(support) + len(decoder)).encode()),
        (str(len(tail)).encode(), str(len(tail) + len(decoder)).encode()),
        (member_sum(tail), member_sum(tail + decoder)),
    ):
        selected = replace_member(selected, old, new)
    return replace_member(source, table, selected), support + decoder


def reframe(packet, stock_support, selected_support):
    if len(packet) < 16 or packet[:8] != b"DCREQ\x01\0\0":
        raise ValueError("expected a complete Delta construction request")
    profile, length = struct.unpack_from("<II", packet, 8)
    if profile != 2 or length > 64 * 1024**2 or packet[16 + length:] != stock_support:
        raise ValueError("expected profile 2, its admitted source extent and the complete canonical support")
    source = packet[16:16 + length]
    return delta_request(source, selected_support, profile=2), digest(source)


def word_spelling_controls(directory, gamma, compiler, support):
    # Each seven-byte group selects its own Gamma spelling. A partial final
    # word must preserve byte order and length, and escaping is language-local.
    groups = (b"Ab c)(;", b"ab\nCd!?", b"a'bCdef", b"a\\bCdef", b"a\tbCdef", b"end")
    decoded = b"".join(groups)
    escaped = decoded.replace(b"\\", br"\\").replace(b"\n", br"\n").replace(b"\t", br"\t")
    source = b'(def main ((in Bytes)) Bytes (bytes_concat "' + escaped + b'" in))'
    status, lowered = execute(compiler, delta_request(source, support, profile=2))
    if status:
        raise ValueError("construction compiler refused the mixed literal")
    for index, group in enumerate(groups):
        if index in (0, 1, 5):
            scalar = b"'" + group[::-1].replace(b"\n", br"\n") + b"'"
        else:
            scalar = str(int.from_bytes(group, "big")).encode()
        call = b"($dw " + scalar + b" " + str(len(group)).encode() + b")"
        if call not in lowered:
            raise ValueError(f"unexpected spelling of decoded word {group!r}")
    application = build(directory, gamma, lowered, "mixed-word-spellings")
    sealed = bytes(range(256))
    if execute(application, sealed) != (0, decoded + sealed):
        raise ValueError("Gamma changed the byte word or sealed stdin")
    return {"decoded_bytes": len(decoded), "gamma_bytes": len(lowered), "gamma_sha256": digest(lowered)}


def controls(directory, gamma, original, packed, stock_support, selected_support):
    cases = []
    for length in (0, 1, 2, 7, 8, 14, 15, 255, 4097):
        # Quoted text and escaped quote, tab, backslash and newline all pass
        # through the subject compiler. Binary bytes belong to ordinary stdin.
        decoded = (b'A"\t\\\nZa' * (length // 7 + 1))[:length]
        escaped = decoded.replace(b"\\", br"\\").replace(b'"', br'\"').replace(b"\t", br"\t").replace(b"\n", br"\n")
        source = b'(def main ((in Bytes)) Bytes (bytes_concat "' + escaped + b'" in))'
        receipt = {"bytes": length}
        for role, compiler, support in (("stock", original, stock_support), ("packed", packed, selected_support)):
            status, lowered = execute(compiler, delta_request(source, support, profile=2))
            if status:
                raise ValueError(f"{role} refused a valid literal of {length} bytes")
            application = build(directory, gamma, lowered, f"{role}-literal-{length}")
            binary = bytes(range(256))
            if execute(application, binary) != (0, decoded + binary):
                raise ValueError(f"{role} changed literal bytes or sealed stdin at length {length}")
            receipt[role + "_gamma_bytes"] = len(lowered)
            receipt[role + "_elf_bytes"] = application.stat().st_size
        cases.append(receipt)

    content = b"0123456789abcdefghijklmnopqrstuvwxyz"
    source = (b'(def main ((in Bytes)) Bytes (bytes_single (bytes_get "' + content
              + b'" (bytes_get in 0))))')
    for role, compiler, support in (("stock", original, stock_support), ("packed", packed, selected_support)):
        status, lowered = execute(compiler, delta_request(source, support, profile=2))
        if status:
            raise ValueError(f"{role} refused the indexed literal")
        application = build(directory, gamma, lowered, role + "-lookup")
        for index, value in enumerate(content):
            if execute(application, bytes([index])) != (0, bytes([value])):
                raise ValueError(f"{role} changed literal lookup at byte {index}")
        if execute(application, bytes([len(content)])) != (249, b""):
            raise ValueError(f"{role} changed the out-of-bounds literal trap")

    alpha_producer = build(directory, gamma, gamma_backend_source("alpha"), "gamma-to-alpha")
    status, tape = execute(alpha_producer, (directory / "packed-lookup.gamma").read_bytes())
    if status or not tape:
        raise ValueError("Gamma did not publish the packed lookup as Alpha")
    (directory / "lookup.tape").write_bytes(tape)
    alpha = directory / "lookup-alpha"
    stamp(directory / "lookup.tape", alpha)
    for index in (0, 6, 7, 12, 18, len(content) - 1, len(content)):
        expected = (0, content[index:index + 1]) if index < len(content) else (249, b"")
        stdin = bytes([index])
        if execute(alpha, stdin) != expected or observe(tape, stdin) != expected:
            raise ValueError(f"Alpha packed literal lookup differed at {index}")

    # Profile 1 accepts the original three-member trailer and must emit the
    # same Gamma, without any construction-only support symbol.
    before_tail = len(stock_support) - (DELTA / "support/construction.gamma").stat().st_size
    reference = delta_request(b'(def main ((in Bytes)) Bytes "unchanged")', stock_support[:before_tail])
    standard = execute(original, reference)
    if standard[0] or execute(packed, reference) != standard:
        raise ValueError("reference compilation changed under profile 1")

    source = b'(def main ((in Bytes)) Bytes "bad\\q")'
    expected = struct.pack("<8sBBHIQQQ", b"\xffDCOUT\x01\0", 1, 1, 0, 4, source.index(b'"'), 0, 0)
    if execute(packed, delta_request(source, selected_support, profile=2)) != (1, expected):
        raise ValueError("packed compiler changed the malformed escape refusal")
    canonical = delta_request(source, stock_support, profile=2)
    for incorrect in (delta_request(source, stock_support), canonical[:-1], canonical + b"x",
                      canonical[:-1] + bytes([canonical[-1] ^ 1])):
        try:
            reframe(incorrect, stock_support, selected_support)
        except ValueError:
            continue
        raise ValueError("accepted a request outside the original construction profile")
    changed = selected_support[:-1] + bytes([selected_support[-1] ^ 1])
    status, observation = execute(packed, delta_request(source, changed, profile=2))
    expected = struct.pack("<8sBBHIQQQ", b"\xffDCOUT\x01\0", 1, 5, 0, 2,
                           16 + len(source) + before_tail, 0, 0)
    if (status, observation) != (1, expected):
        raise ValueError("packed compiler did not refuse altered support before checking source")
    return {"native_literals": cases, "lookup_alpha_sha256": digest(tape),
            "word_spellings": word_spelling_controls(directory, gamma, packed, selected_support)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stages", type=Path, help="offline Linux stages with program (Delta) and gamma-compiler")
    parser.add_argument("output", type=Path, help="fresh directory for executables, sources and receipt")
    parser.add_argument("--request", type=Path, help="reframe and compile this canonical profile-2 DCREQ")
    parser.add_argument("--controls", action="store_true", help="execute matching byte and adjacent refusal controls")
    args = parser.parse_args()
    directory = args.output.resolve()
    directory.mkdir(parents=True)
    gamma = (args.stages / "gamma-compiler").resolve(strict=True)
    original = (args.stages / "program").resolve(strict=True)
    source = pack_delta_compiler(directory)
    support = pack("bootstrap/delta/compiler/support/support.gamma.sources", directory / "support.bin")
    reproduced = build(directory, gamma, source, "original-delta")
    if original.read_bytes() != reproduced.read_bytes():
        raise ValueError("seed-built Gamma and the checked source did not reproduce the supplied Delta compiler")
    selected, trailer = select_source(source, support)
    (directory / "packed-support.bin").write_bytes(trailer)
    compiler = build(directory, gamma, selected, "packed-delta")
    report = {"gamma_sha256": digest(gamma.read_bytes()), "stock_delta_sha256": digest(original.read_bytes()),
              "stock_source_sha256": digest(source), "packed_source_sha256": digest(selected),
              "packed_delta_sha256": digest(compiler.read_bytes()), "stock_support_sha256": digest(support),
              "packed_support_sha256": digest(trailer)}
    if args.controls:
        report["controls"] = controls(directory, gamma, original, compiler, support, trailer)
    if args.request:
        packet = args.request.read_bytes()
        framed, source_hash = reframe(packet, support, trailer)
        (directory / "packed.dcreq").write_bytes(framed)
        result = subprocess.run([compiler], input=framed, capture_output=True)
        report["customer"] = {"source_sha256": source_hash, "original_request_sha256": digest(packet),
                              "packed_request_sha256": digest(framed), "exit": result.returncode,
                              "stdout_bytes": len(result.stdout), "stdout_sha256": digest(result.stdout),
                              "stderr_bytes": len(result.stderr), "stderr_sha256": digest(result.stderr)}
        valid = result.returncode == 0 and bool(result.stdout) and not result.stderr
        (directory / ("product.gamma" if valid else "refusal.bin")).write_bytes(result.stdout)
    (directory / "result.json").write_text(json.dumps(report, indent=2) + "\n")
    if args.request and not valid:
        parser.exit(1, "customer stopped before publishing Gamma; see result.json\n")


if __name__ == "__main__":
    main()
