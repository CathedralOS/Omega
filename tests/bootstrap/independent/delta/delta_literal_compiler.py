#!/usr/bin/env python3
"""Build a seed-derived Delta construction compiler with packed byte literals."""
import argparse
import json
from pathlib import Path
import struct
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from compiled import ROOT, delta_request, execute, gamma_backend_source, pack, pack_delta_compiler, stamp
from independent.construct import digest
from independent.epsilon.wide_output import compact_construction_support, member_sum, replace_member
from independent.native.linux_image_compiler import build, publisher_source
from interpreted.alpha.reference.alpha_ref import observe


DELTA = ROOT / "bootstrap/delta/compiler"
CONSTRUCTION_SOURCE_LIMIT = 64 << 20
DEPLOYMENT_SOURCE_LIMIT = 128 << 20
DEPLOYMENT_OUTPUT_LIMIT = 256 << 20


def select_source(source, support, *, compact_ropes=False):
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
    adapter = tail
    if compact_ropes:
        # The first three bound members stay byte-identical for profile 1.
        # Profile 2 supplies all byte operations in its final member.
        adapter = compact_construction_support(DELTA, tail)
        for member, prior in ((b"0", b"marker"), (b"1", b"runtime")):
            call = b"(emit_support_member " + member + b" publish " + prior + b")"
            source = replace_member(source, call, b"(if (eq profile 2) " + prior + b" " + call + b")")
    decoder = (DELTA / "literal-words/support.gamma").read_bytes()
    if compact_ropes:
        # The compact runtime supplies $dw directly. Both variants use
        # the same fixed-width groups of four and sixteen words.
        decoder = decoder[decoder.index(b"(def $dw4 "):]
    final = adapter + decoder
    trailer = support[:-len(tail)] + final
    table = (DELTA / "implementation/emission/support.gamma").read_bytes()
    selected = table
    for old, new in (
        (str(len(support)).encode(), str(len(trailer)).encode()),
        (str(len(tail)).encode(), str(len(final)).encode()),
        (member_sum(tail), member_sum(final)),
    ):
        selected = replace_member(selected, old, new)
    return replace_member(source, table, selected), trailer


def reframe(packet, stock_support, selected_support, *, source_limit=CONSTRUCTION_SOURCE_LIMIT):
    if len(packet) < 16 or packet[:8] != b"DCREQ\x01\0\0":
        raise ValueError("expected a complete Delta construction request")
    profile, length = struct.unpack_from("<II", packet, 8)
    if profile != 2 or length > source_limit or packet[16 + length:] != stock_support:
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


def rope_controls(directory, gamma, compiler, support):
    from independent.epsilon.deployment_evaluator import deployment_input_gamma, deployment_input_limit

    # Exercise the two empty identities and a shared input subtree on
    # either side of a join. Read both through an offset in that tree.
    source = b"""(def main ((in Bytes)) Bytes
  (let left Bytes (bytes_concat (bytes_empty) in)
    (let right Bytes (bytes_concat in (bytes_empty))
      (let both Bytes (bytes_concat left (bytes_concat "!" right))
        (if (bytes_length in)
          (bytes_concat both (bytes_concat
            (bytes_single (bytes_get both (- (bytes_length in) 1)))
            (bytes_single (bytes_get both (+ (bytes_length in) 1)))))
          both)))))"""
    code, lowered = execute(compiler, delta_request(source, support, profile=2))
    if code:
        raise ValueError("construction compiler rejected the rope controls")
    native = build(directory, gamma, lowered, "rope")
    wide = build(directory, gamma, deployment_input_gamma(lowered, deployment_input_limit()), "rope-wide")
    producer = directory / "gamma-to-alpha"
    code, tape = execute(producer, lowered)
    if code or not tape:
        raise ValueError("Gamma did not publish the rope control as Alpha")
    # Test both sides of the seven-byte leaf boundary for the input,
    # the joined value and the two one-byte reads appended to the result.
    mixed = b"\0\xff\x80\0\x7f\xfe\0\x80\x01"
    for payload in [b"\xff", bytes(range(256))] + [mixed[:n] for n in range(len(mixed) + 1)]:
        expected = (0, payload + b"!" + payload + payload[-1:] + payload[:1])
        if (execute(native, payload) != expected or execute(wide, payload) != expected
                or observe(tape, payload) != expected):
            raise ValueError(f"rope read or publication differs for {len(payload)} bytes")

    for name, expression in [
        ("index-end", b"(bytes_single (bytes_get in (bytes_length in)))"),
        ("bad-octet", b"(bytes_single 256)"),
    ]:
        source = b"(def main ((in Bytes)) Bytes " + expression + b")"
        code, lowered = execute(compiler, delta_request(source, support, profile=2))
        if code:
            raise ValueError(f"compiler rejected the runtime control {name}")
        product = build(directory, gamma, lowered, name)
        for payload in (b"", b"X", b"XY"):
            if execute(product, payload) != (249, b""):
                raise ValueError(f"expected a trap without output for {name}")
    return digest(tape)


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
    return {"rope_alpha_sha256": rope_controls(directory, gamma, packed, selected_support),
            "native_literals": cases, "lookup_alpha_sha256": digest(tape),
            "word_spellings": word_spelling_controls(directory, gamma, packed, selected_support)}


def check_source_limit(compiler, profile, limit):
    # At the limit the missing body is malformed. Above it the header
    # alone must report the declared length before reading any source.
    for extra in (0, 1):
        header = struct.pack("<8sII", b"DCREQ\x01\0\0", profile, limit + extra)
        expected = (2, 12, limit, limit + 1) if extra else (1, 16, 0, 0)
        status, coordinate, capacity, requested = expected
        frame = struct.pack("<8sBBHIQQQ", b"\xffDCOUT\x01\0", status, 4, 0, 1, coordinate, capacity, requested)
        if execute(compiler, header) != (status, frame):
            raise ValueError(f"wrong source admission at profile {profile}, length {limit + extra}")


def build_packed_delta(directory, gamma, original, support, *, compact_ropes, full_deployment=False):
    source = pack_delta_compiler(directory)
    reproduced = build(directory, gamma, source, "original-delta")
    if original.read_bytes() != reproduced.read_bytes():
        raise ValueError("seed-built Gamma and the checked source did not reproduce the supplied Delta compiler")
    selected, trailer = select_source(source, support, compact_ropes=compact_ropes)
    (directory / "packed-support.bin").write_bytes(trailer)
    producer = gamma
    if full_deployment:
        # The full packet is embedded in the approved constructor. Keep
        # profile 1 and all syntax, type, support and emission checks intact.
        selected = replace_member(selected, b"(if (eq profile 2) 67108864 0)",
                                  f"(if (eq profile 2) {DEPLOYMENT_SOURCE_LIMIT} 0)".encode())
        selected = replace_member(selected, b"(if (eq profile 2) 134217728 16777212)",
                                  f"(if (eq profile 2) {DEPLOYMENT_OUTPUT_LIMIT} 16777212)".encode())
        producer = build(directory, gamma, publisher_source(gamma_backend_source("linux-live")), "publisher-builder")
    compiler = build(directory, producer, selected, "packed-delta")
    report = {"gamma_sha256": digest(gamma.read_bytes()), "stock_delta_sha256": digest(original.read_bytes()),
              "stock_source_sha256": digest(source), "packed_source_sha256": digest(selected),
              "packed_delta_sha256": digest(compiler.read_bytes()), "stock_support_sha256": digest(support),
              "packed_support_sha256": digest(trailer)}
    if full_deployment:
        report.update(publisher_sha256=digest(producer.read_bytes()), source_limit=DEPLOYMENT_SOURCE_LIMIT,
                      output_limit=DEPLOYMENT_OUTPUT_LIMIT)
    if compact_ropes:
        report["compact_ropes"] = True
    return compiler, trailer, report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stages", type=Path, help="offline Linux stages with program (Delta) and gamma-compiler")
    parser.add_argument("output", type=Path, help="fresh directory for executables, sources and receipt")
    parser.add_argument("--request", type=Path, help="reframe and compile this canonical profile-2 DCREQ")
    parser.add_argument("--full-deployment", action="store_true",
                        help="select a Linux profile-2 compiler for 128 MiB of Delta and 256 MiB of Gamma")
    parser.add_argument("--controls", action="store_true", help="execute matching byte and adjacent refusal controls")
    parser.add_argument("--compact-ropes", action="store_true", help="use length-tagged byte trees in profile 2")
    args = parser.parse_args()
    directory = args.output.resolve()
    directory.mkdir(parents=True)
    gamma = (args.stages / "gamma-compiler").resolve(strict=True)
    original = (args.stages / "program").resolve(strict=True)
    support = pack("bootstrap/delta/compiler/support/support.gamma.sources", directory / "support.bin")
    source_limit = DEPLOYMENT_SOURCE_LIMIT if args.full_deployment else CONSTRUCTION_SOURCE_LIMIT
    compiler, trailer, report = build_packed_delta(directory, gamma, original, support,
                                                    compact_ropes=args.compact_ropes,
                                                    full_deployment=args.full_deployment)
    if args.controls:
        check_source_limit(original, 2, CONSTRUCTION_SOURCE_LIMIT)
        check_source_limit(compiler, 1, 4 << 20)
        check_source_limit(compiler, 2, source_limit)
        report["controls"] = controls(directory, gamma, original, compiler, support, trailer)
    if args.request:
        packet = args.request.read_bytes()
        framed, source_hash = reframe(packet, support, trailer, source_limit=source_limit)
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
