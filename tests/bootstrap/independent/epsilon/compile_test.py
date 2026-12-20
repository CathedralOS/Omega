"""Construct and exercise actual Epsilon source compiled through Delta/native.

Customers include the unchanged lexical and request/UTF8 production modules.
Receiver storage and views use direct functions over shared runtime leaves.
"""
import hashlib
import importlib.util
import json
import os
import re
from pathlib import Path
import struct
import time
import traceback
import sys

ROOT = Path(__file__).resolve().parents[4]
sys.path.insert(0, str(ROOT / "tests/bootstrap/conformance"))
from vectors import (ocreq_lineage_cases, ocreq_multi_package_request,
                     ocreq_phase3_lineage_cases, ocreq_provenance_cases, ocreq_request)

COMPILER = ROOT / 'bootstrap/epsilon/compiler'
FIXTURES = Path(__file__).resolve().parent
SPEC = importlib.util.spec_from_file_location('epsilon_composition', FIXTURES / 'composition.py')
composition = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(composition)
CONSOLE_BOUNDARY = (FIXTURES / 'console.epsilon').read_bytes()
CONSOLE = CONSOLE_BOUNDARY + b'data Main { console: Console; }\n'
EMPTY_MAIN = b'machine Main::main(@mutable self) {}\n'
CONTROLS = [
    ('count', '5', 5), ('call', '5', 6),
    ('add_overflow', '', ('trap', 1)),
    ('subtract_overflow', '', ('trap', 1)),
    ('multiply_overflow', '', ('trap', 1)),
    ('negate_overflow', '', ('trap', 1)),
    ('divide_zero', '', ('trap', 2)),
    ('remainder_zero', '', ('trap', 2)),
    ('divide_overflow', '', ('trap', 3)),
    ('remainder_overflow', '', ('trap', 3)),
    ('shift_range', '', ('trap', 4)),
    ('shift_negative', '', ('trap', 4)),
    ('short_and', '', 0), ('short_or', '', 1),
    ('bad_guard', '', ('trap', 7)), ('bad_right_guard', '', ('trap', 7)),
    ('no_arm', '', ('trap', 9)), ('bitwise', '', -2147483393),
    ('bit_or', '', 19), ('compare', '', 4),
    ('negative_or', '', -1431655766), ('negative_and', '', -2004318072),
    ('negative_xor', '', 1717986918), ('shift_odd', '', -3),
    ('shift_min', '', -2147483648), ('shift_wrap', '', -2147483648),
]


def identity(data):
    return {'bytes': len(data), 'sha256': hashlib.sha256(data).hexdigest()}


def keyword_codes(closure, compile_delta, observe):
    probe = compile_delta(closure + (FIXTURES / 'lexing/keyword_codes.delta').read_bytes(), 'keyword-codes')
    words = [
        (10, b'boundary'), (11, b'trait'), (12, b'data'), (13, b'case'), (14, b'machine'),
        (16, b'transition'), (17, b'let'), (18, b'return'), (19, b'assert'), (20, b'true'),
        (21, b'false'), (22, b'self'), (23, b'mutable'), (24, b'i32'), (25, b'u8'), (26, b'never'),
    ]
    for code, word in words:
        # The first and last input bytes fall outside the source window. Its
        # final keyword ends at EOF even though the backing has an identifier suffix.
        identifiers = [word[:-1], word.upper(), word + b'2', word + b'_', b'X' + word]
        source = b'// skip\n' + word + b'; ' + b' '.join([*identifiers, word])
        expected = bytes([code, 36, *([1] * len(identifiers)), code, 0])
        assert observe(probe, b'X' + source + b'X') == expected, word
    # Retired 'state' is an ordinary identifier (code 1), not keyword 15.
    assert observe(probe, b'Xstate;X') == bytes([1, 36, 0])
    assert observe(probe, b'XX') == b'\x00'
    assert observe(probe, b'') == b'\xff'


def digit_scanner(base, boundary, program, observe, reference, compiler):
    lexer = (base / 'source-to-tokens/scan.epsilon').read_bytes()

    def methods(first, after):
        return lexer[lexer.index(b'machine OmegaLexScan::' + first + b'('):
                     lexer.index(b'machine OmegaLexScan::' + after + b'(')]

    source = ((base / 'representations.epsilon').read_bytes()
              + (base / 'source-to-tokens/byte_classes.epsilon').read_bytes()
              + lexer[:lexer.index(b'machine OmegaLexScan::reject(')]
              + methods(b'emit', b'span_equals') + methods(b'consume_digits', b'set_punctuation')
              + boundary + (FIXTURES / 'lexing/lexer_digits_main.epsilon').read_bytes())

    def owner_span(name):
        start = source.index(b'data ' + name + b' {') + len(b'data ')
        return start, start + len(name)

    def case_span(owner, name):
        low, _ = owner_span(owner)
        member = b'case ' + name + b';'
        start = source.index(member, low, source.index(b'}', low))
        return start, start + len(member)

    main_low, main_high = owner_span(b'Main')
    main_type = f'(EpsilonNamedType 0 0 (EpsilonNameSpan {main_low} {main_high}))'
    entry = ((FIXTURES / 'lexing/lexer_digits_driver.delta').read_bytes()
             + f'(def main ((input Bytes)) Bytes (test_digits_entry {main_type} input))\n'.encode())
    target, report = program(source, 'lexer-digits', entry)
    expected = b'\0' + struct.pack('<i', 42)
    assert observe(target) == reference(source, b'', 'lexer-digits-source') == expected

    # The same spelling in a foreign owner fails checking at the authored call.
    call = b'omega_digit_in_base(49, copy[0])'
    offset = source.index(call)
    invalid = source.replace(call, b'omega_digit_in_base(49, self.other)', 1)
    assert observe(compiler, invalid) == b'rejected 18 ' + str(offset).encode()
    assert reference(invalid, b'', 'lexer-digits-wrong-owner') == b'\x02\x12' + struct.pack('<I', offset)

    # Bypass the Epsilon checker at the target interface to exercise states
    # impossible in valid source. A wildcard may only accept a known member.
    number = b'OmegaNumericBase'
    owner = owner_span(number)
    owner_end = source.index(b'}', owner[0]) + 1
    internal = b'\xffEEOUT\1\0' + bytes((3, 2, 0, 0)) + struct.pack('<IQQQ', 1, owner_end, 0, 0)
    binary = case_span(number, b'Binary')
    cases = [
        ('binary', 0, binary, b'\0'), ('octal', 0, case_span(number, b'Octal'), b'\1'),
        ('decimal', 0, case_span(number, b'Decimal'), b'\1'), ('default-binary', 1, owner, b'\0'),
        ('foreign-case', 0, case_span(b'OtherBase', b'Binary'), internal),
        ('foreign-default', 1, owner_span(b'OtherBase'), internal),
        ('wrong-end', 0, (binary[0], binary[1] - 1), internal),
        ('wrong-start', 0, (binary[0] + 1, binary[1]), internal),
        ('supplied-payload', 2, binary, internal), ('declared-payload', 3, binary, internal),
        ('record-children', 4, owner, internal), ('indexed-children', 5, owner, internal),
        ('scalar', 6, owner, internal),
    ]
    report['cases'] = []
    for label, kind, span, expected in cases:
        actual = observe(target, struct.pack('<BII', kind, *span))
        assert actual == expected, (label, actual, expected)
        report['cases'].append({'name': label, 'output': identity(actual)})
    return report


def signature_source(library):
    """Keep the compiler declarations used by the unchanged signature program."""
    fixture = (FIXTURES / 'values/signature_main.epsilon').read_bytes()
    headers = list(re.finditer(rb'^(data|machine) ([A-Za-z_]\w*(?:::\w+)?)\b', library, re.M))
    declarations = {}
    methods = {}
    for index, header in enumerate(headers):
        kind, name = header.groups()
        end = headers[index + 1].start() if index + 1 < len(headers) else len(library)
        if name in declarations:
            raise ValueError(f"duplicate compiler declaration {name!r}")
        declarations[name] = (kind, library[header.start():end])
        if b'::' in name:
            methods.setdefault(name.split(b'::')[-1], []).append(name)

    # The complete compiler emits more than this test's 4 MiB limit. Keep its
    # real records and follow calls from the fixture, retaining whole machines.
    # For a call on another field, include every owner of that method name and
    # let Epsilon resolve the receiver.
    selected = {name for name, (kind, _) in declarations.items() if kind == b'data'}
    pending = [(b'Main', fixture)]
    while pending:
        owner, body = pending.pop()
        code = re.sub(rb"""//[^\r\n]*|"(?:\\.|[^"\\])*"|'(?:\\.|[^'\\])*'""", b' ', body)
        for receiver, dot, callee in re.findall(
                rb'(?:(?:(\b[A-Za-z_]\w*)\s*)?(\.)\s*)?(\b[A-Za-z_]\w*)\s*\(', code):
            if receiver == b'self':
                targets = [owner + b'::' + callee]
            elif dot:
                targets = methods.get(callee, ())
            else:
                targets = [callee]
            for name in targets:
                if name in declarations and name not in selected:
                    selected.add(name)
                    pending.append((name.split(b'::')[0], declarations[name][1]))
    return b''.join(body for name, (_, body) in declarations.items() if name in selected) + fixture


def console_lines(boundary, program, observe, reference, compiler):
    source = boundary + (FIXTURES / 'programs/console_lines.epsilon').read_bytes()
    executable, report = program(source, 'console-lines')
    report['cases'] = []
    prefix = b'\n\x00\xff\n!'
    for end, expected in [(2, bytes(5) + prefix + b'A\xfe\n'),
                          (0, bytes(5) + prefix + b'\n'), (3, b'\x01\x06' + prefix)]:
        payload = bytes([end])
        observed = observe(executable, payload)
        assert observed == expected == reference(source, payload, f'console-lines-reference-{end}')
        report['cases'].append(identity(observed))
    invalid = source.replace(b'view[..self.end_index()]', b'257')
    offset = invalid.index(b'self.console.write_line(257)')
    assert observe(compiler, invalid) == b'rejected 18 ' + str(offset).encode()
    assert reference(invalid, b'', 'console-lines-type') == struct.pack('<BBI', 2, 18, offset)
    return report


def check_request_owner_collisions(executable, observe):
    # Same initial and framed width put all three keys in one bucket.
    # A different revision cannot hide the first owner behind the second.
    lineage = b'\x03' + b'W' * 32 + struct.pack('<I', 3) + b'app'
    for last in (b'acca', b'aaaa'):
        packages = [
            dict(name=name, lineage_payload=lineage, revision=bytes([index + 1]),
                 role=2 if index == 0 else 1)
            for index, name in enumerate((b'aaaa', b'abba', last))
        ]
        request, offsets = ocreq_multi_package_request(
            packages, [(0, 1, b'left', 1), (0, 1, b'right', 2)])
        reply = observe(executable, request)
        assert reply[:5] == b'\0' + struct.pack('<i', 42), last
        # Two tags and two digests precede the framed name.
        expected = (1, -1) if last == b'acca' else (0, offsets[-1] + 8 + 64)
        assert struct.unpack('<14i', reply[5:])[6:8] == expected, (last, reply)


def stored_customers(work, observe, compile_delta, reference, compiler, pack):
    boundary = CONSOLE_BOUNDARY

    def program(source, name, entry=None, *, profile=1):
        (work / f'{name}.epsilon').write_bytes(source)
        observation = observe(compiler, source)
        (work / f'{name}.observation').write_bytes(observation)
        generated, runtime = composition.decode_module(observation)
        assert runtime == 'storage', observation[:80]
        target = composition.program_source(generated, entry, runtime)
        executable = compile_delta(target, name, profile=profile)
        return executable, {'source': identity(source), 'generated': identity(generated),
                            'target': identity(target), 'image': identity(executable.read_bytes())}

    base = ROOT / 'bootstrap/omega/compiler'
    # Complete existing production owners, with no body extraction or rewriting.
    source = ((base / 'representations.epsilon').read_bytes()
              + (base / 'request/request_and_utf8.epsilon').read_bytes() + boundary
              + (FIXTURES / 'programs/request_main.epsilon').read_bytes())
    executable, request_report = program(source, 'request-target')
    valid = ocreq_request(b'machine main() -> u8 { 42 }', b'program.omg')
    request_report['cases'] = []
    for name, payload in [('ocreq', valid), ('truncated', valid[:-1]), ('empty', b''),
                          ('identity', b'X' + valid[1:]),
                          ('unicode', b'\xf0\x90\x80\x80'), ('surrogate', b'\xed\xa0\x80')]:
        actual = observe(executable, payload)
        expected = reference(source, payload, f'request-reference-{name}')
        assert actual == expected and actual[:5] == b'\0' + struct.pack('<i', 42), (name, actual, expected)
        fields = struct.unpack('<14i', actual[5:])
        if name == 'ocreq':
            assert fields[0] == 1 and fields[6] == 1, fields
        if name == 'unicode':
            assert fields[12] == 1, fields
        if name == 'surrogate':
            assert fields[12] == 0 and fields[13] == 0, fields
        request_report['cases'].append({'name': name, 'input': identity(payload), 'output': identity(actual)})

    # Place either a bad lead or a valid four-byte scalar at each
    # position in a group. A later error still uses its own lead.
    for prefix in range(8, 16):
        ascii_prefix = b'x' * prefix
        mixed = ascii_prefix + b'\xf0\x90\x80\x80' + b'y' * 9
        for payload, result in (
                (ascii_prefix + b'\xff' + b'x' * 8, (0, prefix)),
                (mixed, (1, 0)),
                (mixed + b'\xed\xa0\x80', (0, len(mixed))),
                (mixed + b'\xf0\x90\x80', (0, len(mixed)))):
            reply = observe(executable, payload)
            assert reply[:5] == b'\0' + struct.pack('<i', 42)
            assert struct.unpack('<14i', reply[5:])[12:] == result, payload

    for label, payload, failure in (*ocreq_lineage_cases(), *ocreq_provenance_cases()):
        reply = observe(executable, payload)
        assert reply[:5] == b'\0' + struct.pack('<i', 42), label
        fields = struct.unpack('<14i', reply[5:])
        expected = (1, -1) if failure is None else (0, failure)
        assert fields[6:8] == expected, (label, fields)

    check_request_owner_collisions(executable, observe)

    lineage_source = (
        (base / 'representations.epsilon').read_bytes()
        + (base / 'request/request_and_utf8.epsilon').read_bytes()
        + (base / 'packages/lineage.epsilon').read_bytes()
        + boundary
        + (FIXTURES / 'programs/lineage_phase3_main.epsilon').read_bytes()
    )
    lineage_exe, _ = program(lineage_source, 'lineage-phase3-target')
    # The whole-request validator also checks the graph and duplicate
    # acquisition fields. Pin its first refusal separately from key ordering.
    structure_failures = {
        'changed-lineage-ordered': 304,           # unreachable package
        'misordered-keys': 308,                   # root role mismatch
        'duplicate-key-diff-resolution': 224,     # second framed name
        'phase3-before-phase4-and-phase8': 324,   # dangling edge target
    }
    for label, payload, failure, expected_key in ocreq_phase3_lineage_cases():
        reply = observe(lineage_exe, payload)
        assert reply[:5] == b'\0' + struct.pack('<i', 42), label
        fields = struct.unpack('<6i', reply[5:29])
        key = reply[29:61]
        expected_structure = (0, structure_failures.pop(label)) if label in structure_failures else (1, -1)
        assert fields[:2] == expected_structure, (label, fields)
        if failure is None:
            assert fields[2:] == (1, -1, -1, 0), (label, fields)
            assert key == expected_key, (label, key.hex(), expected_key.hex())
        else:
            assert fields[2:] == (0, failure, 1, failure), (label, fields, failure)

    assert not structure_failures, structure_failures

    # Mutate one header byte at a time. Each failure points to its own
    # offset and clears both section spans before any contents are read.
    for offset in range(8):
        mutated = bytearray(valid)
        mutated[offset] ^= 0x80
        reply = observe(executable, bytes(mutated))
        fields = struct.unpack('<14i', reply[5:])
        assert reply[:5] == b'\0' + struct.pack('<i', 42)
        assert fields[:6] == (0, offset, 0, 0, 0, 0), (offset, fields)
        assert fields[6:8] == (0, offset), (offset, fields)

    # Short prefix, high-bit length, trailing byte, and adjacent unassigned tag vectors.
    subject_length = int.from_bytes(valid[8:12], 'little')
    product_offset = 16 + subject_length
    bad_product = bytearray(valid)
    bad_product[product_offset:product_offset + 4] = struct.pack('<I', 5)
    high_subject = bytearray(valid)
    high_subject[11] = 0x80
    high_invocation = bytearray(valid)
    high_invocation[15] = 0x80
    for label, payload, expected_offset in (
            ('short-valid-prefix', b'OCRE', 4),
            ('short-bad-prefix', b'OCRX', 3),
            ('single-bad-byte', b'X', 0),
            ('trailing-byte', valid + b'\x00', len(valid)),
            ('high-bit-subject-len', bytes(high_subject), 8),
            ('high-bit-invocation-len', bytes(high_invocation), 12),
            ('adjacent-product-tag-5', bytes(bad_product), product_offset)):
        reply = observe(executable, payload)
        assert reply[:5] == b'\0' + struct.pack('<i', 42), label
        fields = struct.unpack('<14i', reply[5:])
        assert fields[6:8] == (0, expected_offset), (label, fields)
        assert fields[8:12] == (1, 1, 1, expected_offset), (label, fields)

    # Verify outcome.epsilon scalar-resource table (codes 1..38), Reject/InternalFailure
    # spaces, bounded arithmetic, and Complete-only / canonical OCOUT V1 encoding.
    outcome_main = b'''
data Main {
    console: Console;
    frame: OmegaOutcomeFrame;
}
machine Main::main(@mutable self) {
    assert omega_compiler_resource_space(0) == -1;
    assert omega_compiler_resource_space(1) == 1;
    assert omega_compiler_resource_limit(1) == 201326592;
    assert omega_compiler_resource_space(2) == 1;
    assert omega_compiler_resource_limit(2) == 1048576;
    assert omega_compiler_resource_space(26) == 1;
    assert omega_compiler_resource_limit(26) == 202375184;
    assert omega_compiler_resource_space(27) == 3;
    assert omega_compiler_resource_limit(27) == 128;
    assert omega_compiler_resource_space(36) == 3;
    assert omega_compiler_resource_limit(36) == 0;
    assert omega_compiler_resource_space(37) == 3;
    assert omega_compiler_resource_limit(37) == 100000;
    assert omega_compiler_resource_space(38) == 3;
    assert omega_compiler_resource_limit(38) == 64;
    assert omega_compiler_resource_space(39) == -1;
    assert omega_compiler_resource_limit(39) == 0;
    assert omega_reject_code_space(0) == -1;
    assert omega_reject_code_space(1) == 1;
    assert omega_reject_code_space(11) == 0;
    assert omega_reject_code_space(97) == 4;
    assert omega_reject_code_space(98) == -1;
    assert omega_internal_code_space(1) == 3;
    assert omega_internal_code_space(2) == -1;
    assert omega_saturating_i32_sum(3, 4) == 7;
    assert omega_saturating_i32_sum(2147483640, 8) == 2147483647;
    assert omega_saturating_i32_sum(-1, 5) == -1;
    assert self.frame.encode(0, 0, 0, 0, 0, 0, 0, 0) == 0;
    assert self.frame.encode(1, 1, 1, 37, 0, 0, 0, 0) == 1;
    assert self.frame.length == 40;
    assert self.frame.encode(2, 4, 3, 1234, 5, 7, 4096, 4097) == 1;
    assert self.frame.length == 48;
    assert self.frame.encode(2, 3, 37, 9, 0, 0, 100000, 100001) == 1;
    assert self.frame.encode(2, 3, 37, 9, 0, 0, 8192, 8193) == 1;
    assert self.frame.encode(2, 3, 37, 9, 0, 0, 8193, 8194) == 0;
    assert self.frame.encode(2, 3, 38, 11, 0, 0, 64, 65) == 1;
    assert self.frame.encode(2, 3, 38, 11, 0, 0, 1, 2) == 1;
    assert self.frame.encode(2, 3, 38, 11, 0, 0, 2147483646, 2147483647) == 1;
    assert self.frame.encode(2, 3, 38, 11, 0, 0, 0, 1) == 0;
    assert self.frame.encode(2, 3, 38, 11, 0, 0, 2147483647, 2147483647) == 0;
    self.console.exit_process(42);
}
'''
    outcome_source = ((base / 'representations.epsilon').read_bytes()
                      + (base / 'request/request_and_utf8.epsilon').read_bytes()
                      + (base / 'request/outcome.epsilon').read_bytes()
                      + boundary + outcome_main)
    outcome_exe, _ = program(outcome_source, 'outcome-target')
    outcome_reply = observe(outcome_exe, b'')
    assert outcome_reply == b'\0' + struct.pack('<i', 42), outcome_reply[:40].hex()

    # The production keyword classifier compares its actual literal views.
    lexer = (base / 'source-to-tokens/scan.epsilon').read_bytes()
    source = ((base / 'representations.epsilon').read_bytes()
              + lexer[:lexer.index(b'machine OmegaLexScan::scan_whitespace(')] + boundary
              + (FIXTURES / 'lexing/lexer_diagnostic_main.epsilon').read_bytes())
    main_start = source.index(b'Main::main(')
    span = f'{main_start} {main_start + len("Main")}'
    main_type = f'(EpsilonNamedType {span} (EpsilonNameSpan {span}))'
    entry = ((FIXTURES / 'lexing/lexer_case_driver.delta').read_bytes()
             + f'(def main ((input Bytes)) Bytes (test_lexer_entry {main_type} input))\n'.encode())
    executable, diagnostic_report = program(source, 'lexer-diagnostic', entry)

    def case_span(owner, name):
        owner_start = source.index(b'data ' + owner + b' {')
        owner_end = source.index(b'}', owner_start)
        declaration = b'case ' + name + b';'
        start = source.index(declaration, owner_start, owner_end)
        return struct.pack('<II', start, start + len(declaration))

    expected_exit = b'\0' + struct.pack('<i', 42)
    diagnostic_report['cases'] = []
    keyword = case_span(b'OmegaTokenKind', b'Keyword')
    identifier = case_span(b'OmegaTokenKind', b'Identifier')
    keyword_start = source.index(b'data OmegaKeywordKind {')
    keyword_end = source.index(b'}', keyword_start)
    names = re.findall(rb'case (\w+);', source[keyword_start:keyword_end])
    spellings = {b'CallingConvention': b'calling_convention', b'Pub': b'public',
                 b'SelfType': b'Self', b'SelfValue': b'self'}
    cases = [('empty', b'', b''), ('identifier', b'aside', identifier),
             ('case-sensitive', b'SELF', identifier), ('suffix', b'machinex', identifier),
             ('bounds', b'\xff', identifier)]
    for name in names:
        word = spellings.get(name, name.lower())
        cases.append((word.decode('ascii'), word, keyword + case_span(b'OmegaKeywordKind', name)))
    for label, word, observed_cases in cases:
        expected = b'\x01\x06' if label == 'bounds' else expected_exit
        assert reference(source, word, f'lexer-diagnostic-{label}') == expected
        output = observe(executable, word)
        # The token after a refused empty span and the keyword of an identifier
        # are unspecified. Only check fields committed by the lexer.
        required = expected + keyword + observed_cases
        assert output.startswith(required) and len(output) - len(expected) in (8, 16, 24), (label, output)
        diagnostic_report['cases'].append({'input': identity(word), 'output': identity(output)})

    malformed = source.replace(br'\x00\t', br'\x0g\t', 1)
    offset = malformed.index(br'\x0g')
    assert observe(compiler, malformed) == b'rejected 5 ' + str(offset).encode()
    assert reference(malformed, b'', 'lexer-invalid-string') == b'\x02\x05' + struct.pack('<I', offset)

    # Substitute a different sum owner at the same call and check its exact diagnostic.
    offset = source.index(b'self.scanner.reject(self.diagnostic,')
    invalid = source.replace(b'reject(self.diagnostic,', b'reject(self.scanner.token_kind,', 1)
    assert observe(compiler, invalid) == b'rejected 18 ' + str(offset).encode()
    assert reference(invalid, b'', 'lexer-diagnostic-wrong-owner') == b'\x02\x12' + struct.pack('<I', offset)

    offset = source.index(b'self.scanner.set_keyword(OmegaKeywordKind::As)')
    invalid = source.replace(b'self.scanner.set_keyword(OmegaKeywordKind::As)',
                             b'self.scanner.set_keyword(OtherKeyword::As)', 1)
    assert observe(compiler, invalid) == b'rejected 18 ' + str(offset).encode()
    assert reference(invalid, b'', 'stored-case-wrong-owner') == b'\x02\x12' + struct.pack('<I', offset)

    # Two transitions share a checked enum. The other enum reverses its
    # first two names. A sparse value selects only its own first case.
    source = boundary + (FIXTURES / 'storage/stored_enum_selectors.epsilon').read_bytes()
    executable, selector_report = program(source, 'stored-enum-selectors')
    selector_report['cases'] = []
    for mode, (status, output) in enumerate([(42, b'A\1'), (42, b'A\3'), (42, b'A\2'), (7, b'A')]):
        argument = bytes([mode])
        expected = b'\0' + struct.pack('<i', status) + output
        actual = observe(executable, argument)
        assert actual == expected == reference(source, argument, f'stored-enum-reference-{mode}'), (mode, actual)
        selector_report['cases'].append(identity(actual))

    payload_source = boundary + (FIXTURES / 'values/payload_sums_main.epsilon').read_bytes()
    payload_exec, _ = program(payload_source, 'payload-sums-target')
    for name, payload_in, expected in [
        ('all', b'\0', b'\0' + struct.pack('<i', 42) + b'O'),
        ('trap-second-arg', b'\1', b'\1\5AB'),
        ('trap-middle-arg', b'\2', b'\1\5AB'),
    ]:
        actual = observe(payload_exec, payload_in)
        assert actual == expected == reference(payload_source, payload_in, f'payload-sums-ref-{name}'), (
            name, actual, expected
        )
    bad_arg = payload_source.replace(b'Entry::Pair(12, 7)', b'Entry::Pair(self.default_entry, 7)', 1)
    bad_arg_offset = bad_arg.index(b'Entry::Pair(self.default_entry, 7)')
    assert observe(compiler, bad_arg) == b'rejected 18 ' + str(bad_arg_offset).encode()
    assert reference(bad_arg, b'', 'payload-sums-wrong-arg') == b'\x02\x12' + struct.pack('<I', bad_arg_offset)
    bad_pat = payload_source.replace(b'Entry::Pair{x, tag} -> x * 10 + tag', b'Entry::Pair{x} -> x', 1)
    bad_pat_offset = bad_pat.index(b'Entry::Pair{x}')
    assert observe(compiler, bad_pat) == b'rejected 19 ' + str(bad_pat_offset).encode()
    assert reference(bad_pat, b'', 'payload-sums-wrong-binder') == b'\x02\x13' + struct.pack('<I', bad_pat_offset)

    source = boundary + (FIXTURES / 'storage/storage_main.epsilon').read_bytes()
    executable, storage_report = program(source, 'storage-target')
    storage_report['cases'] = []
    for name, payload, expected in [('live', b'\2', b'\0' + struct.pack('<i', 42) + b'A'),
                                    ('returned-field', b'\x02\x02', b'\0' + struct.pack('<i', 6) + b'A'),
                                    ('field-base-trap', b'\x08\x02', b'\1\6A'),
                                    ('bounds', b'\10', b'\1\6A'), ('eof', b'', b'\1\6A')]:
        actual = observe(executable, payload)
        assert actual == expected == reference(source, payload, f'storage-reference-{name}'), (name, actual, expected)
        storage_report['cases'].append({'name': name, 'input': identity(payload), 'output': identity(actual)})
    # The same compiled entry takes 300,000 state transfers while retaining a
    # local array through its view. The short path above has the independent
    # source-built evaluator oracle; this longer path falsifies growing frames.
    actual = observe(executable, b'\2\1')
    assert actual == b'\0' + struct.pack('<i', 42) + b'A', actual
    storage_report['native_state_transfers'] = 300000

    # The live value is Marker::Clear. The original literal is Marker::Set.
    offset = source.index(b'Marker::Set) == 1')
    live = source[:offset] + source[offset:].replace(b'Marker::Set', b'tag', 1)
    executable, _ = program(live, 'stored-free-argument')
    assert observe(executable, b'\2') == reference(live, b'\2', 'stored-free-reference') == b'\1\10'
    # The first trap owns the output prefix. A skipped right operand must leave
    # the receiver untouched, and an ordinary name must read its current home.
    source = boundary + (FIXTURES / 'storage/stored_binary_operands.epsilon').read_bytes()
    executable, operand_report = program(source, 'stored-binary-operands')
    operand_report['cases'] = []
    for mode, expected in enumerate([
        b'\0' + struct.pack('<i', 42) + bytes([65, 2, 41, 66, 1, 1]),
        b'\x01\x02T',    # left division by zero precedes the call that writes A
        b'\x01\x02TA',   # the left call writes A before division by a literal zero
        b'\x01\x07T',    # invalid left Boolean precedes its right call
        b'\0' + struct.pack('<i', 0) + b'T',  # named false skips the effect
        b'\0' + struct.pack('<i', 1) + b'TA',
        b'\x01\x07T',  # invalid named Boolean traps before the right operand
        b'\0' + struct.pack('<i', 2) + bytes([14, 41, 50, 65, 65, 0]),
        b'\x01\x02',    # a reversed comparison still evaluates its left operand first
        b'\x01\x02A',
        b'\0' + struct.pack('<i', 1) + bytes([65, 7, 1, 9]),
        b'\0' + struct.pack('<i', 2) + bytes([65, 1, 0, 1, 65, 1]),
        b'\x01\x09T',  # a missed literal arm preserves output before the transition
        b'\0' + struct.pack('<i', 2) + bytes([65, 1, 42, 1, 65, 1]),
        b'\x01\x07T',  # the selected right literal still needs its Boolean check
        b'\0' + struct.pack('<i', 42) + b'AA',
        b'\x01\x01A',  # overflow stops before the second call
    ]):
        argument = bytes([mode])
        native = observe(executable, argument)
        interpreted = reference(source, argument, f'stored-binary-reference-{mode}')
        if native != expected or interpreted != expected:
            raise ValueError((mode, native, interpreted, expected))
        operand_report['cases'].append(identity(native))

    # Read the backing after index effects. A failing base suppresses them.
    source = boundary + (FIXTURES / 'storage/stored_index_operands.epsilon').read_bytes()
    executable, index_report = program(source, 'stored-index-operands')
    index_report['cases'] = []
    for argument, expected in [
        (b'\0', b'\0' + struct.pack('<i', ord('K')) + b'A\x11\0'),
        (b'\1', b'\1\6A'),
        (b'\2', b'\0' + struct.pack('<i', 42) + b'AM'),
        (b'\3', b'\1\6AM'),
        (b'\4', b'\1\6A'),
        (b'\5', b'\0' + struct.pack('<i', 42) + b'AM'),
        (b'\6\xff', b'\0' + struct.pack('<i', 255) + b'A'),
        (b'\7', b'\1\6A'),
    ]:
        native = observe(executable, argument)
        interpreted = reference(source, argument, f'stored-index-reference-{argument[0]}')
        if native != expected or interpreted != expected:
            raise ValueError((argument, native, interpreted, expected))
        index_report['cases'].append(identity(native))

    # Repeated field spellings have different owners and sometimes different
    # types. A projected receiver must still refer to the selected instance.
    source = boundary + (FIXTURES / 'storage/stored_field_paths.epsilon').read_bytes()
    executable, field_report = program(source, 'stored-field-paths')
    field_report['cases'] = []
    for mode, expected in enumerate([
        struct.pack('<Bi', 0, 42), struct.pack('<Bi', 0, 7),
        struct.pack('<Bi', 0, 0) + b'P', b'\1\6P', struct.pack('<Bi', 0, 42),
        struct.pack('<Bi', 0, 42) + b'P', struct.pack('<Bi', 0, 40) + bytes([41]),
    ]):
        argument = bytes([mode])
        native = observe(executable, argument)
        interpreted = reference(source, argument, f'stored-field-reference-{mode}')
        if native != expected or interpreted != expected:
            raise ValueError((mode, native, interpreted, expected))
        field_report['cases'].append(identity(native))

    for original, replacement, site, reason in [
        (b'value = 40;', b'value = self.pair.second;', b'self.pair.second;', 18),
        (b'value.value = 41;', b'value.bad = 41;', b'bad = 41;', 17),
    ]:
        invalid = source.replace(original, replacement)
        offset = invalid.index(site)
        assert observe(compiler, invalid) == f'rejected {reason} {offset}'.encode()
        assert reference(invalid, b'', f'stored-field-reject-{reason}') == struct.pack('<BBI', 2, reason, offset)

    source = boundary + (FIXTURES / 'values/forwarded_arguments.epsilon').read_bytes()
    executable, forward_report = program(source, 'forwarded-arguments')
    forward_report['cases'] = []
    for mode, expected in enumerate([b'\0' + struct.pack('<i', 42) + b'A',
                                     b'\x01\x02A', b'\0' + struct.pack('<i', 50) + b'A']):
        argument = bytes([mode])
        native = observe(executable, argument)
        assert native == expected == reference(source, argument, f'forwarded-reference-{mode}'), mode
        forward_report['cases'].append(identity(native))

    line_report = console_lines(boundary, program, observe, reference, compiler)
    digits = digit_scanner(base, boundary, program, observe, reference, compiler)
    # Echo all decoded octets from one source literal, crossing each control,
    # delimiter and non-ASCII byte as data in the generated Delta program.
    octets = bytes(range(256))
    encoded = b''.join(f'\\x{byte:02x}'.encode() for byte in octets)
    fixture = (FIXTURES / 'lexing/literal_bytes_main.epsilon').read_bytes()
    assert fixture.count(b'"test bytes"') == 1
    source = CONSOLE + fixture.replace(b'"test bytes"', b'"' + encoded + b'"')
    executable, literal_report = program(source, 'literal-bytes')
    expected = expected_exit + octets
    assert observe(executable) == reference(source, b'', 'literal-bytes-reference') == expected
    literal_report['output'] = identity(expected)
    # Adjacent quoted runs and binary octets must survive tree merging in order.
    # The escaped backslash before x00 is ordinary text.
    spelling = br'prefix\x00\x22\x5c\n\x7fabc\x00z\x09\x0d\x0a\xff\\x00suffix'
    mixed = b'prefix\0"\\\n\x7fabc\0z\t\r\n\xff\\x00suffix'
    source = CONSOLE + fixture.replace(b'"test bytes"', b'"' + spelling + b'"')
    executable, _ = program(source, 'mixed-literal')
    assert observe(executable) == reference(source, b'', 'mixed-literal-reference') == expected_exit + mixed
    # Exercise indexed publication over a 256 KiB run without
    # requiring the Delta parser to retain the generated literal as well.
    run = b'0123456789abcdef' * 16384
    for spelling in (run, run[:131072] + br'\x30' + run[131073:]):
        source = CONSOLE + fixture.replace(b'test bytes', spelling)
        generated, runtime = composition.decode_module(observe(compiler, source))
        assert runtime == 'storage' and generated.count(b'"' + run + b'"') == 1

    # A stored Unit result is valid. The same row with an explicit, unformed
    # return type is refused before a signature can be retained.
    library = pack('bootstrap/omega/compiler/omega_compiler.epsilon.sources', work / 'omega-compiler.epsilon')
    source = signature_source(library)
    # The signature dependency closure exceeds the conformance syntax arena.
    # Use the same construction profile as the compiled OCREQ customer.
    executable, signature_report = program(source, 'compiler-signature', profile=2)
    expected = b'\0' + struct.pack('<i', 42) + bytes([1, 2, 0])
    actual = observe(executable)
    assert actual == expected == reference(source, b'', 'compiler-signature-reference')
    signature_report['output'] = identity(actual)
    return {'request': request_report, 'lexer_diagnostic': diagnostic_report,
            'storage': storage_report, 'enum_selectors': selector_report,
            'binary_operands': operand_report, 'index_operands': index_report,
            'field_paths': field_report, 'forwarded_arguments': forward_report,
            'literal_bytes': literal_report, 'lexer_digits': digits, 'console_lines': line_report,
            'compiler_signature': signature_report}


def run(work, vm, producer, realize, seconds):
    work = Path(work) / 'compiled-epsilon'
    work.mkdir(parents=True, exist_ok=True)
    report = {'state': 'running', 'pid': os.getpid(), 'started': time.time(), 'stage': 'construction'}

    def checkpoint():
        if os.name == 'nt':
            report['children_maxrss_kib'] = None
        else:
            import platform
            import resource
            rss = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
            report['children_maxrss_kib'] = rss // 1024 if platform.system() == 'Darwin' else rss
        pending = work / 'result.json.tmp'
        pending.write_text(json.dumps(report, indent=2) + '\n')
        pending.replace(work / 'result.json')

    def observe(executable, payload=b''):
        status, output = vm.execute(executable, payload, seconds)
        assert status == 0, (str(executable), status, output[:80])
        return output

    support = (work.parent / 'support.bin').read_bytes()

    def compile_delta(source, name, *, profile=None):
        if profile is None:
            # The compiler signature customer includes all production data
            # declarations and now needs the larger Delta construction profile.
            profile = 2 if name == 'compiler-signature' else 1
        request = vm.delta_request(source, support, profile=profile)
        (work / f'{name}.delta').write_bytes(source)
        (work / f'{name}.request').write_bytes(request)
        receipt = observe(work.parent / 'delta', request)
        (work / f'{name}.gamma').write_bytes(receipt)
        return vm.compile_program(work, receipt, name, compiler=producer, realize=realize)

    def compile_epsilon(source, name):
        (work / f'{name}.epsilon').write_bytes(source)
        observation = observe(work / 'compiler', source)
        (work / f'{name}.observation').write_bytes(observation)
        assert observation.startswith(b'compiled\n'), (name, observation[:80])
        return observation[len(b'compiled\n'):]

    def reference(source, payload, name):
        request = vm.epsilon_request(closure, source, payload)
        (work / f'{name}.request').write_bytes(request)
        observation = observe(work.parent / 'epsilon', request)
        (work / f'{name}.observation').write_bytes(observation)
        return observation

    checkpoint()
    try:
        closure = vm.pack('bootstrap/epsilon/interpreter/epsilon_compiler.delta.sources', work / 'evaluator.delta')
        keyword_codes(closure, compile_delta, observe)
        fields = compile_delta(closure + (FIXTURES / 'storage/record_fields.delta').read_bytes(), 'record-fields')
        assert observe(fields) == b'\x01' * 4, 'record field updates or snapshots changed'
        stores = compile_delta(closure + (FIXTURES / 'storage/scalar_stores.delta').read_bytes(), 'scalar-stores')
        assert observe(stores) == bytes([1, 1, 1, 5]), 'scalar write changed storage or failure behavior'
        homes = compile_delta(closure + (FIXTURES / 'storage/root_stores.delta').read_bytes(), 'root-stores')
        assert observe(homes) == b'\x01', 'a write changed a neighboring home or the prior store'
        windows = compile_delta(closure + (FIXTURES / 'storage/sparse_array_windows.delta').read_bytes(), 'array-windows')
        assert observe(windows) == bytes([1]) * 13, 'sparse array windows lost a value or accepted corruption'
        compiler_source = composition.compiler_source(closure)
        compiler = compile_delta(compiler_source, 'compiler')
        report['compiler_source'] = identity(compiler_source)
        report['compiler_image'] = identity(compiler.read_bytes())
        runtime = composition.runtime_source()
        report['target_runtime'] = identity(runtime)

        source = CONSOLE + EMPTY_MAIN
        generated = compile_epsilon(source, 'empty-entry')
        empty_entry = compile_delta(composition.program_source(generated), 'empty-entry-target')
        empty_observation = observe(empty_entry, b'unused')
        interpreted = reference(source, b'unused', 'empty-entry-reference')
        if empty_observation != bytes(5) or empty_observation != interpreted:
            raise AssertionError(('empty Main::main', empty_observation, interpreted))
        report['empty_entry'] = identity(empty_observation)
        report['stage'] = 'actual-lexical-customer'
        checkpoint()
        actual = (ROOT / 'bootstrap/omega/compiler/source-to-tokens/byte_classes.epsilon').read_bytes()
        # This is the complete unchanged prefix of four production machines.
        # The next machine needs sums, outside this declared scalar capability.
        prefix = actual[:actual.index(b'machine omega_digit_in_base(')]
        source = prefix + CONSOLE + EMPTY_MAIN
        generated = compile_epsilon(source, 'lexical')
        target = composition.program_source(generated, (FIXTURES / 'lexing/lexical_driver.delta').read_bytes())
        executable = compile_delta(target, 'lexical-target')
        payload = bytes(range(256))
        result = observe(executable, payload)
        (work / 'lexical.output').write_bytes(result)
        report['lexical'] = {'production_prefix': identity(prefix), 'source': identity(source),
                             'generated': identity(generated), 'target': identity(target),
                             'image': identity(executable.read_bytes()), 'output': identity(result)}
        checkpoint()
        expected = b''.join(bytes([
            int(c in (9, 10, 13, 32)),
            int(c == 95 or 65 <= c <= 90 or 97 <= c <= 122),
            int(c == 95 or 65 <= c <= 90 or 97 <= c <= 122 or 48 <= c <= 57),
            (c - 48 if 48 <= c <= 57 else c - 87 if 97 <= c <= 102 else c - 55 if 65 <= c <= 70 else -1) + 1,
        ]) for c in range(256))
        assert result == expected
        reference_source = prefix + CONSOLE + (FIXTURES / 'lexing/lexical_main.epsilon').read_bytes()
        observation = reference(reference_source, payload, 'lexical-reference')
        assert observation == b'\0' + struct.pack('<i', 42) + result, observation[:80]
        for label, edge_payload, expected_edge in (
            ('empty', b'', b''), ('byte-255', b'\xff', expected[-4:]),
        ):
            assert observe(executable, edge_payload) == expected_edge
            assert reference(reference_source, edge_payload, f'lexical-edge-{label}') == (
                b'\0' + struct.pack('<i', 42) + expected_edge)
        report['eof_controls'] = 2
        report['stage'] = 'scalar-controls'
        checkpoint()
        scalar_source = (FIXTURES / 'values/scalars.epsilon').read_bytes()
        generated = compile_epsilon(scalar_source + CONSOLE + EMPTY_MAIN, 'scalars')
        calls = [f'(ep_test_wire (ep_free_ep_test_{name} {argument}))' for name, argument, _ in CONTROLS]
        body = '""'
        for call in reversed(calls):
            body = f'(bytes_concat {call} {body})'
        driver = (FIXTURES / 'values/scalar_driver.delta').read_bytes()
        driver += f'\n(def main ((source Bytes)) Bytes {body})\n'.encode()
        executable = compile_delta(composition.program_source(generated, driver), 'scalar-target')
        result = observe(executable)
        expected = b''.join(b'\2' + bytes([value[1]]) if isinstance(value, tuple)
                            else b'\0' + struct.pack('<i', value)
                            for _, _, value in CONTROLS)
        assert result == expected, (result, expected)
        scalar_observations = []
        for name, argument, value in CONTROLS:
            call = f'ep_test_{name}({argument})'.encode()
            main = b'machine Main::main(@mutable self) { let value: i32 = ' + call + b''';
 self.console.write_byte(value & 255);
 self.console.write_byte((value >> 8) & 255);
 self.console.write_byte((value >> 16) & 255);
 self.console.write_byte((value >> 24) & 255);
 self.console.exit_process(42); }'''
            observed = reference(scalar_source + CONSOLE + main, b'', f'reference-{name}')
            expected = (b'\1' + bytes([value[1]]) if isinstance(value, tuple)
                        else b'\0' + struct.pack('<i', 42) + struct.pack('<i', value))
            assert observed == expected, (name, observed, expected)
            scalar_observations.append({'name': name, 'observation': identity(observed)})
        report['scalar_controls'] = len(CONTROLS)
        report['scalar_observations'] = scalar_observations
        report['stage'] = 'refusals'
        checkpoint()
        invalid = scalar_source.replace(b'left - 1', b'missing - 1') + CONSOLE + EMPTY_MAIN
        refusal = observe(compiler, invalid)
        (work / 'invalid.epsilon').write_bytes(invalid)
        (work / 'invalid.observation').write_bytes(refusal)
        assert refusal == b'rejected 17 ' + str(invalid.index(b'missing')).encode(), refusal
        assert reference(invalid, b'', 'invalid-reference') == (
            b'\2\x11' + struct.pack('<I', invalid.index(b'missing')))
        # An unsupported payload parameter must not publish a partial module.
        request = source + (b'data Color { case Red(value: i32); case Blue; }\n'
                            b'machine nominal(value: Color) -> i32 { return 0; }\n')
        (work / 'unsupported-nominal.epsilon').write_bytes(request)
        refusal = observe(compiler, request)
        (work / 'unsupported-nominal.observation').write_bytes(refusal)
        assert refusal.startswith(b'unsupported ') and b'(def' not in refusal, refusal[:80]
        assert reference(request, b'', 'unsupported-nominal-reference') == bytes(5)
        report['stage'] = 'complete-lexical-module'
        checkpoint()
        enum_spec = importlib.util.spec_from_file_location('epsilon_enum_controls', FIXTURES / 'enum_test.py')
        enum_controls = importlib.util.module_from_spec(enum_spec)
        enum_spec.loader.exec_module(enum_controls)
        report['enum_customer'] = enum_controls.run(work, vm, producer, realize, seconds, composition, compiler)
        report['stage'] = 'actual-request-and-storage'
        checkpoint()
        report['stored_customers'] = stored_customers(work, observe, compile_delta, reference, compiler, vm.pack)
        report['stage'] = 'lexer-observations'
        checkpoint()
        scan_spec = importlib.util.spec_from_file_location('epsilon_lexer_scan', FIXTURES / 'lexer_scan_test.py')
        scan_controls = importlib.util.module_from_spec(scan_spec)
        scan_spec.loader.exec_module(scan_controls)
        predecessor = ROOT / 'build/independent-native-reference'
        alpha = predecessor / 'alpha-compiler'
        assert (identity((predecessor / ('alpha-compiler' + vm.native_extension())).read_bytes())
                == report['enum_customer']['alpha_compiler_image'])

        def alpha_program(name, receipt):
            tape = observe(alpha, receipt)
            tape_path = work / f'{name}.alpha.tape'
            tape_path.write_bytes(tape)
            executable = work / f'{name}-alpha'
            vm.stamp(tape_path, executable)
            return executable, tape

        def check_alpha(name, payload, expected):
            receipt = (work / f'{name}.gamma').read_bytes()
            executable, tape = alpha_program(name, receipt)
            actual = observe(executable, payload)
            (work / f'{name}.alpha.output').write_bytes(actual)
            assert actual == expected, (name, actual.hex())
            return {'alpha_compiler_exit': 0, 'alpha_compiler_output': identity(tape), 'alpha_tape': identity(tape)}

        line_output = (work / 'console-lines-reference-2.observation').read_bytes()
        report['stored_customers']['console_lines'].update(check_alpha('console-lines', b'\x02', line_output))
        signature_output = (work / 'compiler-signature-reference.observation').read_bytes()
        report['stored_customers']['compiler_signature'].update(check_alpha('compiler-signature', b'', signature_output))
        report['lexer_scan'] = scan_controls.run(
            work, composition, CONSOLE_BOUNDARY, compiler,
            observe, compile_delta, reference, identity, alpha_program, check_alpha)
        report.update(state='passed', stage='complete', refusal_controls=3, finished=time.time())
        checkpoint()
        return report
    except BaseException:
        report.update(state='failed', error=traceback.format_exc(), finished=time.time())
        checkpoint()
        raise
