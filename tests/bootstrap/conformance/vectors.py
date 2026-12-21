"""Shared bootstrap inputs, wire framing, and expected process observations."""
import hashlib
from pathlib import Path
import struct


GAMMA_CASES = [
    ("constant", "(def main () Int 42)", b"", (0, b"*")),
    ("wrap", "(def main () Int (+ 18446744073709551615 43))", b"", (0, b"*")),
    ("signed", "(def main () Int (+ (/ -85 2) 84))", b"", (0, b"*")),
    ("modulo", "(def main () Int (+ (% -85 2) 43))", b"", (0, b"*")),
    ("character", "(def main () Int ' ')", b"", (0, b" ")),
    ("character-delimiters",
     "(def 4id ((a'b Int)) Int a'b) (def main () Int (let ((x Int (write '(')) (y Int (write ')')) "
     "(z Int (write ';')) (s Int (write '\\s'))) (4id '\\n')))", b"", (0, b"(); \n")),
    ("packed-eight", "(def main () Int (eq 'ABCDEFGH' {}))".format(int.from_bytes(b"ABCDEFGH", "little")),
     b"", (0, b"\x01")),
    ("packed-delimiters", "(def main () Int (eq ');\\n\\s' {}))".format(int.from_bytes(b");\n ", "little")),
     b"", (0, b"\x01")),
    ("near-application-marker", "(def $applicatioN () Int 42) (def main () Int ($applicatioN))",
     b"", (0, b"*")),
    ("grouped", "(def main () Int (let ((first Int 40) (second Int (+ first 2))) second))", b"", (0, b"*")),
    ("binder-let", "(def main () Int (let ((let Int 42)) let))", b"", (0, b"*")),
    ("minimum-word", "(def main () Int (+ 41 (lt -9223372036854775808 0)))", b"", (0, b"*")),
    ("cr-comment", "(def main () Int (f)); comment\r(def f () Int 42)", b"", (0, b"*")),
    ("intrinsic-prefix-calls",
     "(def secondX () Int (second (pair 0 40))) (def secondXY () Int (+ 1 (secondX))) "
     "(def secondXYZ () Int (+ 1 (secondXY))) (def main () Int (secondXYZ))",
     b"", (0, b"*")),
    ("nested-pair", "(def main () Int (first (second (pair 0 (pair 42 9)))))", b"", (0, b"*")),
    ("order", "(def f ((a Int) (b Int)) Int (+ a b)) (def main () Int (f (write 20) (write 22)))", b"", (0, bytes([20,22,42]))),
    ("sealed", "(def main () Int (+ (input) (read 1)))", b"AB", (0, b"D")),
    ("recursive", "(def sum ((n Int)) Int (if (eq n 0) 0 (+ n (sum (- n 1))))) (def main () Int (sum 7))", b"", (0, bytes([28]))),
    ("tail-swap", "(def loop ((n Int) (a Int) (b Int)) Int (if (eq n 0) a (loop (- n 1) b a))) (def main () Int (loop 100001 41 42))", b"", (0, b"*")),
    ("tail-arity", "(def one ((n Int)) Int (if (eq n 0) 42 (two (- n 1) 9))) (def two ((n Int) (x Int)) Int (one n)) (def main () Int (one 10000))", b"", (0, b"*")),
    ("tail-nested", "(def f ((n Int)) Int (if (eq n 0) 40 (f (- n 1)))) (def main () Int (let x Int 2 (+ (f 100) x)))", b"", (0, b"*")),
    ("tail-pair", "(def f ((p Int) (n Int)) Int (if (eq n 0) p (g n p 7))) (def g ((n Int) (p Int) (x Int)) Int (let next Int (- n 1) (f p next))) (def main () Int (first (f (pair 42 43) 100)))", b"", (0, b"*")),
    ("bad-projection", "(def main () Int (first 42))", b"", (2, b"")),
    ("tagged-condition", "(def main () Int (if (pair 0 0) 42 41))", b"", (2, b"")),
    ("tagged-arithmetic", "(def main () Int (+ (pair 0 0) 42))", b"", (2, b"")),
    ("tagged-io", "(def main () Int (write (pair 0 0)))", b"", (2, b"")),
    ("pair-main", "(def main () Int (pair 0 1))", b"", (2, b"")),
    ("atomic", "(def main () Int (let x Int (write 42) (/ x 0)))", b"", (2, b"")),
    ("divide-overflow", "(def main () Int (/ -9223372036854775808 -1))", b"", (2, b"")),
    ("mod-overflow", "(def main () Int (% -9223372036854775808 -1))", b"", (2, b"")),
    ("read-negative", "(def main () Int (read -1))", b"A", (2, b"")),
    ("read-end", "(def main () Int (read 1))", b"A", (2, b"")),
    ("write-range", "(def main () Int (write 256))", b"", (2, b"")),
    ("app-publish", "(def $application () Int 1) (def main () Int (let x Int (write 42) (pair 7 1)))", b"", (7, b"*")),
    ("app-discard", "(def $application () Int 1) (def main () Int (let x Int (write 42) (pair 7 0)))", b"", (7, b"")),
    ("app-trap", "(def $application () Int 1) (def main () Int (let x Int (write 42) (pair 0 0)))", b"", (249, b"")),
    ("app-empty-error", "(def $application () Int 1) (def main () Int (pair 7 1))", b"", (249, b"")),
]

INVALID_GAMMA = [
    b"(def main () Int 42", b"(def main () Int 42)\x00",
    b"(def main () Int 42) (def main () Int 43)",
    b"(def main ((x Int)) Int x)", b"(def main () Bytes 42)",
    b"(def main () Int (if 1 42 unknown))",
    b"(def main () Int 42) (def unused () Int (missing 1))",
    b"(def main () Int (let x Int x x))",
    b"(def main () Int (let ((x Int 1) (x Int 2)) x))",
    b"(def f ((x Int) (x Int)) Int x) (def main () Int 42)",
    b"(def f ((x Int)) Int x) (def main () Int (f))",
    b"(def main () Int (+ 1))",
    b"(def main () Int '')", b"(def main () Int 'abcdefghi')",
    b"(def main () Int 'abcdefgh\\s')", b"(def main () Int 'a\\q')",
    b"(def 'if' () Int 0) (def main () Int 42)",
    b"(def main () Int 'a\tb')", b"(def main () Int 'unfinished)",
    b"(def main () Int 42);comment\r(def unused () Wrong 0)",
    b"(def main () Int '\t')", b"(def main () Int '\n')", b"(def main () Int '\r')",
    b"(def '\\q' () Int 0) (def main () Int 42)",
    b"(def main () Int (let '\\q' Int 6 '\\q'))",
    b"(def 'x' () Int 0) (def main () Int 42)",
    b"(def unused (('x' Int)) Int 0) (def main () Int 42)",
    b"(def main () Int (let (('x' Int 1)) 42))",
    b"(def 42 () Int 0) (def main () Int 42)",
    b"(def main () Int (let -42 Int 1 42))",
    b"(def main () Int ''')", b"(def main () Int '\\')",
]


EPSILON_FIXTURES = Path(__file__).resolve().with_name("epsilon")


def _epsilon_console(view, receiver):
    return b"""boundary trait Console {
  machine exit_process(return_code: i32) -> never;
  machine write_byte(value: i32);
  machine read_byte() -> i32;
  machine write_line(text: %s);
}
data Main { console: Console; }
machine Main::main(%s) {
""" % (view, receiver)


def epsilon_observations(closure):
    return _epsilon_observations(closure, _epsilon_console(b"@[u8]", b"@mutable self"))


def epsilon_historical_at_observations(closure):
    # The inputs and observations originally published in 3507de61f2b8.
    return _epsilon_observations(closure, _epsilon_console(b"@[u8]", b"@mut self"))


def epsilon_input_view_cases():
    source = (EPSILON_FIXTURES / "input_views.epsilon").read_bytes()
    exited = struct.pack("<Bi", 0, 42)
    yield "empty input", source, b"", exited
    yield "view at EOF", source, b"\xff", exited + b"\xff\xff\n"
    yield "retained and advanced views", source, b"\0Z\xff", exited + b"\0\0Z\xff\n"

    source = (EPSILON_FIXTURES / "index_empty_view.epsilon").read_bytes()
    yield "index empty view", source, b"", bytes((1, 6))
    source = (EPSILON_FIXTURES / "write_input_view.epsilon").read_bytes()
    yield "write to input view", source, b"Z", struct.pack("<BBI", 2, 20, source.index(b"self.console"))
    source = (EPSILON_FIXTURES / "authored_input_field.epsilon").read_bytes()
    yield "authored field with same name", source, b"", exited


def epsilon_input_view_observations(closure):
    for name, source, stdin, expected in epsilon_input_view_cases():
        yield name, epsilon_request(closure, source, stdin), (0, expected)


def epsilon_literal_index_cases(closure, repetitions):
    """Check an odd-sized decoded subview across chunk boundaries against independent stdin."""
    template = (EPSILON_FIXTURES / "literal_index.epsilon").read_bytes()
    escaped = br'A\xff\x00\"\\\nZ' * repetitions + b"end"
    content = b'A\xff\x00"\\\nZ' * repetitions + b"end"
    source = template.replace(b"@PAYLOAD@", escaped)
    admitted = (0, struct.pack("<Bi", 0, 42))
    refused = (0, struct.pack("<Bi", 0, 3))
    yield "decoded literal equals stdin", epsilon_request(closure, source, content), admitted
    for index in (0, len(content) // 2, len(content) - 1):
        changed = bytearray(content)
        changed[index] ^= 1
        yield f"decoded literal differs at {index}", epsilon_request(closure, source, changed), refused
    yield "decoded literal differs in length", epsilon_request(closure, source, content[:-1]), refused


def epsilon_syntax_controls(closure):
    yield from epsilon_literal_index_cases(closure, 4)
    for name, view, receiver in [
        ("retired & in view type", b"&[u8]", b"@mutable self"),
        ("retired &mut receiver", b"@[u8]", b"&mut self"),
    ]:
        source = _epsilon_console(view, receiver) + b"self.console.exit_process(42); }"
        rejection = struct.pack("<BBI", 2, 7, source.index(b"&"))
        yield name, epsilon_request(closure, source, b""), (0, rejection)

    literals = (EPSILON_FIXTURES / "literal_escapes.epsilon").read_bytes()
    yield "longest operators and both literal escapes", epsilon_request(closure, literals, b""), (
        0, b"\x00" + struct.pack("<i", 1) + b"BA\n")
    for label, old, new, reason, anchor in (
        ("lone exclamation", b"!=", b"!", 2, b"! 'b'"),
        ("bad character escape", br"'\x42'", br"'\x4G'", 5, br"\x4G"),
        ("bad string escape", br'"\x41"', br'"\xG1"', 5, br"\xG1"),
    ):
        source = literals.replace(old, new)
        rejection = struct.pack("<BBI", 2, reason, source.index(anchor))
        yield label, epsilon_request(closure, source, b""), (0, rejection)

    source = (EPSILON_FIXTURES / "infix.epsilon").read_bytes()
    yield "infix precedence and left associativity", epsilon_request(closure, source, b""), (
        0, b"\x00" + struct.pack("<i", 42) + bytes((3, 3, 32, 0, 1, 3)))
    malformed = source.replace(b"1 + 2 * 2", b"1 + ")
    close = malformed.index(b")", malformed.index(b"1 + )"))
    yield "missing right operand before close paren", epsilon_request(closure, malformed, b""), (
        0, struct.pack("<BBI", 2, 7, close))

    source = (EPSILON_FIXTURES / "quoted_selectors.epsilon").read_bytes()
    for label, value, status in (("slash", 47, 42), ("escaped high byte", 255, 17),
                                 ("wildcard", 65, 9)):
        yield f"quoted selector {label}", epsilon_request(closure, source, bytes([value])), (
            0, struct.pack("<Bi", 0, status))

    console = _epsilon_console(b"@[u8]", b"@mutable self")
    for first, second in ((b"'/'", b"47"), (b"47", br"'\x2f'"),
                          (b"true", br"'\x01'")):
        source = (console + b"transition 0 { " + first + b" -> {} "
                  + second + b" -> {} } }")
        offset = source.index(second + b" -> {} }")
        label = f"duplicate selectors {first!r} and {second!r}"
        yield label, epsilon_request(closure, source, b""), (
            0, struct.pack("<BBI", 2, 25, offset))

    # epsilon-expression-arm-results positive and negative controls:
    # direct value results, forwarded machine-call results, explicit {} for
    # resultless completion, state transfers, never calls, ordinary return;,
    # and malformed-legacy arm-return / non-empty brace controls.
    arm_value_program = (
        console
        + b"let b: i32 = self.console.read_byte(); "
        + b"noop(b); "
        + b"let t: Tag = make_tag(b); "
        + b"let extra: i32 = eval(b); "
        + b"transition t { "
        + b"Tag::Zero -> self.console.exit_process(extra) "
        + b"Tag::One { v } -> self.console.exit_process(extra + v) } } "
        + b"data Tag { case One(value: i32); case Zero; } "
        + b"machine helper(x: i32) -> i32 { return x + 10; } "
        + b"machine noop(x: i32) { transition x { 0 -> {} _ -> {} } } "
        + b"machine make_tag(x: i32) -> Tag { "
        + b"transition x { 0 -> Tag::Zero _ -> Tag::One(x) } } "
        + b"machine eval(x: i32) -> i32 { "
        + b"transition x { 0 -> 7 1 -> -3 2 -> x + 40 3 -> helper(x) _ -> step(x) } "
        + b"machine step(y: i32) { return y * 2; } }"
    )
    for label, inp, code in (
        ("arm direct literal and empty", b"\x00", 7),
        ("arm direct unary negate", b"\x01", -2),
        ("arm direct binary", b"\x02", 44),
        ("arm forwarded machine call", b"\x03", 16),
        ("arm state transfer", b"\x05", 15),
    ):
        yield label, epsilon_request(closure, arm_value_program, inp), (
            0, struct.pack("<Bi", 0, code))

    for label, body, reason, anchor in (
        ("legacy bare arm return", b"transition 0 { 0 -> return }", 7, b"return"),
        ("legacy value arm return", b"transition 0 { 0 -> return 1 }", 7, b"return"),
        ("non-empty brace arm", b"transition 0 { 0 -> { 1 } }", 7, b"1"),
    ):
        source = console + body + b" }"
        yield label, epsilon_request(closure, source, b""), (
            0, struct.pack("<BBI", 2, reason, len(console) + body.index(anchor)))

    for label, decl, reason, anchor in (
        ("empty arm in value machine",
         b"machine f() -> i32 { transition 0 { _ -> {} } }", 18, b"{}"),
        ("value arm in resultless machine",
         b"machine f() { transition 0 { _ -> 1 } }", 18, b"1"),
        ("empty arm in never machine",
         b"machine f() -> never { transition 0 { _ -> {} } }", 18, b"{}"),
    ):
        source = console + b"self.console.exit_process(0); } " + decl
        yield label, epsilon_request(closure, source, b""), (
            0, struct.pack("<BBI", 2, reason, source.index(anchor)))


def epsilon_envelope_observations(closure):
    """Exact EEREQ v1 identity bytes and first-error coordinates."""
    header = epsilon_request(closure, b"", b"")

    def changed(*offsets):
        request = bytearray(header)
        for offset in offsets:
            request[offset] ^= 0xff
        return bytes(request)

    def refusal(code, coordinate, limit=0, requested=0):
        return 0, struct.pack("<8sBBHIQQQ", b"\xffEEOUT\x01\0", 1, 1, 0, code,
                              coordinate, limit, requested)

    yield "exact envelope admits empty source", header, (0, b"\x02\x08\0\0\0\0")
    for offset in range(8):
        yield f"incorrect identity byte {offset}", changed(offset), refusal(2, offset)
    for index in range(32):
        offset = 20 + index
        yield f"incorrect digest byte {index}", changed(offset), refusal(5, offset)

    # Supply multiple faults in the same request to exercise validation order.
    yield "short header before identity", changed(0)[:51], refusal(1, 51)
    yield "first identity byte before profile", changed(1, 7, 8), refusal(2, 1)
    yield "profile before lengths", changed(8, 15, 19), refusal(3, 8)
    yield "source length before stdin length", changed(15, 19), refusal(4, 15)
    yield "stdin length before digest", changed(19, 20), refusal(4, 19)
    yield "first digest byte before extent", changed(12, 21, 51), refusal(5, 21)
    yield "source extent before stdin extent", changed(12, 16), refusal(6, 12, 0, 255)
    yield "unexpected trailing byte", header + b"x", refusal(7, 52)


def epsilon_program_cases(console=None):
    if console is None:
        console = _epsilon_console(b"@[u8]", b"@mutable self")
    return [
        ("empty source", b"", b"", b"\x02\x08\x00\x00\x00\x00"),
        ("exit", console + b"self.console.write_byte(65); self.console.exit_process(42); }", b"", b"\x00" + struct.pack("<i", 42) + b"A"),
        ("stdin", console + b"let x: i32 = self.console.read_byte(); self.console.write_byte(x); self.console.exit_process(x); }", b"Z", b"\x00" + struct.pack("<i", 90) + b"Z"),
        ("trap", console + b"self.console.write_byte(66); let x: i32 = 1 / 0; }", b"", b"\x01\x02B"),
    ]


def _epsilon_observations(closure, console):
    for name, source, stdin, expected in epsilon_program_cases(console):
        yield name, epsilon_request(closure, source, stdin), (0, expected)
    malformed = struct.pack("<8sBBHIQQQ", b"\xffEEOUT\x01\x00", 1, 1, 0, 1, 0, 0, 0)
    yield "empty EEREQ", b"", (0, malformed)


def epsilon_request(closure, source, stdin):
    return (b"EEREQ\x01\x00\x00" + struct.pack("<III", 1, len(source), len(stdin))
            + hashlib.sha256(closure).digest() + source + stdin)


_BLAKE3_IV = (
    0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A,
    0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19,
)
_BLAKE3_PERM = (2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8)
_BLAKE3_CHUNK_START = 1
_BLAKE3_CHUNK_END = 2
_BLAKE3_PARENT = 4
_BLAKE3_ROOT = 8


def _blake3_rotr(x, n):
    return ((x >> n) | ((x << (32 - n)) & 0xFFFFFFFF)) & 0xFFFFFFFF


def _blake3_g(s, a, b, c, d, mx, my):
    s[a] = (s[a] + s[b] + mx) & 0xFFFFFFFF
    s[d] = _blake3_rotr(s[d] ^ s[a], 16)
    s[c] = (s[c] + s[d]) & 0xFFFFFFFF
    s[b] = _blake3_rotr(s[b] ^ s[c], 12)
    s[a] = (s[a] + s[b] + my) & 0xFFFFFFFF
    s[d] = _blake3_rotr(s[d] ^ s[a], 8)
    s[c] = (s[c] + s[d]) & 0xFFFFFFFF
    s[b] = _blake3_rotr(s[b] ^ s[c], 7)


def _blake3_compress(cv, block_words, counter, block_len, flags):
    s = list(cv) + list(_BLAKE3_IV[:4]) + [
        counter & 0xFFFFFFFF,
        (counter >> 32) & 0xFFFFFFFF,
        block_len,
        flags,
    ]
    m = list(block_words)
    for r in range(7):
        _blake3_g(s, 0, 4, 8, 12, m[0], m[1])
        _blake3_g(s, 1, 5, 9, 13, m[2], m[3])
        _blake3_g(s, 2, 6, 10, 14, m[4], m[5])
        _blake3_g(s, 3, 7, 11, 15, m[6], m[7])
        _blake3_g(s, 0, 5, 10, 15, m[8], m[9])
        _blake3_g(s, 1, 6, 11, 12, m[10], m[11])
        _blake3_g(s, 2, 7, 8, 13, m[12], m[13])
        _blake3_g(s, 3, 4, 9, 14, m[14], m[15])
        if r < 6:
            m = [m[i] for i in _BLAKE3_PERM]
    return [(s[i] ^ s[i + 8]) & 0xFFFFFFFF for i in range(8)]


def blake3_digest(data: bytes) -> bytes:
    """Reference pure-Python 256-bit BLAKE3 digest."""
    # Keep the independent implementation available on a blank host.
    if len(data) >= 1024 * 1024:
        try:
            from blake3 import blake3
        except ImportError:
            pass
        else:
            return blake3(data).digest()
    stack = []
    chunk_counter = 0
    pos = 0
    total = len(data)
    while True:
        chunk_end = min(pos + 1024, total)
        chunk = data[pos:chunk_end]
        is_last = chunk_end == total
        cv = list(_BLAKE3_IV)
        if not chunk:
            words = (0,) * 16
            flags = _BLAKE3_CHUNK_START | _BLAKE3_CHUNK_END
            if is_last and not stack:
                root = _blake3_compress(cv, words, chunk_counter, 0, flags | _BLAKE3_ROOT)
                return struct.pack("<8I", *root)
            cv = _blake3_compress(cv, words, chunk_counter, 0, flags)
        else:
            blocks = [chunk[i:i + 64] for i in range(0, len(chunk), 64)]
            for idx, blk in enumerate(blocks):
                padded = blk + b"\x00" * (64 - len(blk))
                words = struct.unpack("<16I", padded)
                flags = 0
                if idx == 0:
                    flags |= _BLAKE3_CHUNK_START
                if idx == len(blocks) - 1:
                    flags |= _BLAKE3_CHUNK_END
                    if is_last and not stack:
                        root = _blake3_compress(cv, words, chunk_counter, len(blk), flags | _BLAKE3_ROOT)
                        return struct.pack("<8I", *root)
                cv = _blake3_compress(cv, words, chunk_counter, len(blk), flags)
        if is_last:
            while len(stack) > 1:
                left = stack.pop()
                cv = _blake3_compress(_BLAKE3_IV, left + cv, 0, 64, _BLAKE3_PARENT)
            left = stack.pop()
            root = _blake3_compress(_BLAKE3_IV, left + cv, 0, 64, _BLAKE3_PARENT | _BLAKE3_ROOT)
            return struct.pack("<8I", *root)
        chunk_counter += 1
        rem = chunk_counter
        while (rem & 1) == 0:
            left = stack.pop()
            cv = _blake3_compress(_BLAKE3_IV, left + cv, 0, 64, _BLAKE3_PARENT)
            rem >>= 1
        stack.append(cv)
        pos = chunk_end


def _word(value):
    return struct.pack("<I", value)


def _field(payload):
    return _word(len(payload)) + payload


def _owner(kind, build, core=b"C" * 32, default=b"D" * 32):
    return _word(kind) + _word(build) + core + (default if build == 2 else b"")


OCREQ_SUBJECT_LIMIT = 192 * 1024 * 1024
OCREQ_INVOCATION_LIMIT = 1024 * 1024


def alpha_invocation(subject):
    if len(subject) > OCREQ_SUBJECT_LIMIT:
        raise ValueError("OCREQ subject exceeds capacity")
    commitment = blake3_digest(b"omega.ocreq.subject.blake3.v1\x00" + subject)
    return _word(4) + _field(b"alpha_bootstrap") + _word(0) + commitment


def _ocreq(subject):
    invocation = alpha_invocation(subject)
    return (b"OCREQ\x01\x00\x00" + _word(len(subject)) + _word(len(invocation))
            + subject + invocation)


def ocreq_request(source, path, *, lineage_field=None):
    """Frame the OCREQ V1 structure fixture for this gate's single-source
    program: one application package whose snapshot is exactly `path` as a
    non-executable regular file, an empty edge table, and an invocation
    selecting the alpha_bootstrap_tape product on the alpha_bootstrap
    target profile with the bound BLAKE3 subject commitment."""
    if lineage_field is None:
        workspace = blake3_digest(b"OCREQ test workspace")
        lineage_field = _field(b"\x03" + workspace + _field(b"program"))
    snapshot_row = _word(2) + _field(path) + _word(0) + _field(source)
    package_row = (
        _owner(1, 2) + _field(b"program")  # named, default Build
        + lineage_field          # framed source lineage
        + _field(b"")             # revision
        + _field(b"")             # tree
        + _field(b"")             # content
        + _field(b"")             # member projection
        + _word(2)                 # role: application
        + _word(1) + snapshot_row  # snapshot table
    )
    subject = _word(1) + package_row + _word(0) + _word(0) + _word(2)
    return _ocreq(subject)


def ocreq_provenance_cases():
    """Change one provenance input at a time, rebinding the subject each time."""
    def file(path, body):
        return _word(2) + _field(path) + _word(0) + _field(body)

    def row(prefix, files, role=2):
        return prefix + _word(role) + _word(len(files)) + b"".join(files)

    def request(rows, edges=(), root=None):
        selected = len(rows) - 1 if root is None else root
        return _ocreq(_word(len(rows)) + b"".join(rows) + _word(len(edges))
                      + b"".join(edges) + _word(selected) + _word(2))

    main = file(b"main.omg", b"machine main() -> u8 { 42 }")
    local = file(b"build.omg", b"malformed")
    anonymous = _owner(2, 2)
    root = row(anonymous, [main])
    yield "anonymous-default", request([root]), None
    yield "anonymous-local", request([row(_owner(2, 1), [local, main])]), None
    yield "hidden-local", request([row(anonymous, [local, main])]), 24
    yield "missing-local", request([row(_owner(2, 1), [main])]), 24
    yield "owner-tag", request([row(_owner(3, 2), [main])]), 20
    yield "build-tag", request([row(_owner(2, 3), [main])]), 24
    yield "zero-core", request([row(_owner(2, 2, core=bytes(32)), [main])]), 28
    yield "zero-default", request([row(_owner(2, 2, default=bytes(32)), [main])]), 60
    yield "swapped-domain", request([row(_owner(2, 2, default=b"C"*32), [main])]), 60
    for path in (b"/build.omg", b"./build.omg", b"../build.omg", b"dir//file", b"a\x00b", b"dir\\file"):
        yield f"bad-path-{path!r}", request([row(anonymous, [file(path, b"")])]), 20 + len(anonymous) + 16
    yield "build-symlink", request([row(anonymous, [_word(3) + _field(b"build.omg") + _field(b"main.omg"), main])]), 20 + len(anonymous) + 8
    yield "duplicate-root", request([root, root]), 20
    yield "duplicate-file", request([row(anonymous, [main, main])]), 20 + len(root) + 8

    identity = (_field(b"lib") + _field(b"\x03" + b"W"*32 + _field(b"lib"))
                + _field(b"rev") + _field(b"tree") + _field(b"content") + _field(b""))
    library = row(_owner(1, 2) + identity, [main], 1)
    rows = [library, root]
    def edge(alias, target=0):
        return _word(1) + _word(1) + _field(alias) + _word(target)

    yield "duplicate-named", request([library, library, root]), 20 + len(library) + len(_owner(1, 2))
    changed = library.replace(b"rev", b"new")
    yield "conflicting-resolution", request([library, changed, root]), 20 + len(library) + len(_owner(1, 2))
    yield "unreachable", request(rows), 20 + len(library) + len(root) + 4
    yield "wrong-role", request([row(anonymous, [main], 1)]), 20 + len(root) + 8
    first = edge(b"a")
    second = edge(b"b")
    start = 20 + len(library) + len(root) + 4
    other = library.replace(b"lib", b"alt")
    cycle = [_word(0) + _word(1) + _field(b"b") + _word(1), first,
             _word(2) + _word(1) + _field(b"a") + _word(0)]
    yield "cycle", request([library, other, root], cycle), start + len(other) + sum(map(len, cycle))
    yield "shared-target", request(rows, [first, second]), None
    yield "duplicate-alias", request(rows, [first, first]), start + len(first) + 8
    yield "unordered-alias", request(rows, [second, first]), start + len(first) + 8
    yield "dangling-target", request(rows, [edge(b"a", 2)]), start + len(first) - 4
    yield "anonymous-target", request(rows, [edge(b"a", 1)]), start + len(first) - 4
    yield "anonymous-nonroot", request(rows, [first], 0), start + len(first)


def _ocreq_lineage_payloads():
    """Wire examples and first malformed offsets relative to the lineage payload."""
    def field(text):
        return struct.pack("<I", len(text)) + text

    digest = bytes(range(32))
    repo = field(b"org/pkg")
    host = field(b"git.example")
    git = b"\x02\x00\x00" + host + b"\x00" + repo
    ssh = b"\x02\x01\x01" + field(b"git") + host + b"\x01"
    yield "github", b"\x00" + field(b"example") + field(b"pkg"), None
    yield "gitlab", b"\x01" + repo, None
    yield "git-https", git, None
    yield "git-ssh", ssh + struct.pack("<H", 2222) + repo, None
    yield "git-scp", b"\x02\x02\x01" + field(b"git") + host + b"\x00" + repo, None
    yield "workspace", b"\x03" + digest + field(b"member"), None
    yield "external-local", b"\x04" + digest + field(b"/example/pkg"), None
    yield "bundled", b"\x05" + digest + field(b"system"), None
    yield "empty", b"", 0
    yield "unassigned-family", b"\x06", 0
    yield "unassigned-transport", b"\x02\x03", 1
    yield "unassigned-user-option", b"\x02\x01\x02", 2
    yield "unassigned-port-option", b"\x02\x01\x00" + host + b"\x02", 3 + len(host)
    yield "truncated-port", ssh + b"\x16", len(ssh) + 1
    yield "truncated-digest", b"\x05" + digest[:-1], 32
    yield "high-bit-path-length", b"\x01\x00\x00\x00\x80", 1
    yield "truncated-path", b"\x01" + repo[:-1], len(repo)
    yield "trailing", git + b"\x00", len(git)


def ocreq_lineage_cases():
    """Complete requests and absolute refusal coordinates for both compilers."""
    # The envelope precedes the package count, name and outer lineage frame.
    payload_at = 16 + 4 + len(_owner(1, 2)) + 4 + len(b"program") + 4
    for label, payload, bad in _ocreq_lineage_payloads():
        framed = struct.pack("<I", len(payload)) + payload
        request = ocreq_request(b"", b"program.omg", lineage_field=framed)
        yield label, request, None if bad is None else payload_at + bad
    for kind, text in [(1, b""), (2, b"git")]:
        old = struct.pack("<II", kind, len(text)) + text
        request = ocreq_request(b"", b"program.omg", lineage_field=old)
        # Kind becomes a one- or two-byte frame. Its contents cannot encode
        # a complete GitHub or workspace lineage.
        yield f"retired-origin-{kind}", request, payload_at + kind


def _hash_field_be(payload):
    return struct.pack(">Q", len(payload)) + payload


def blake3_package_key(name, lineage_payload):
    """Compute the spec PackageKeyIdentity BLAKE3 digest from (name, structured lineage)."""
    def take_bytes(buf, cursor):
        length = struct.unpack_from("<I", buf, cursor)[0]
        start = cursor + 4
        return buf[start:start + length], start + length

    parts = [
        _hash_field_be(b"omega-package-key-identity-v1"),
        _hash_field_be(name),
    ]
    family = lineage_payload[0]
    cursor = 1
    if family == 0:
        owner, cursor = take_bytes(lineage_payload, cursor)
        repo, cursor = take_bytes(lineage_payload, cursor)
        parts.extend([_hash_field_be(b"github"), _hash_field_be(owner), _hash_field_be(repo)])
    elif family == 1:
        repo_path, cursor = take_bytes(lineage_payload, cursor)
        parts.extend([_hash_field_be(b"gitlab"), _hash_field_be(repo_path)])
    elif family == 2:
        transport_tag = {0: b"https", 1: b"ssh-url", 2: b"scp-like"}[lineage_payload[cursor]]
        cursor += 1
        parts.extend([_hash_field_be(b"git"), _hash_field_be(transport_tag)])
        has_user = lineage_payload[cursor]
        cursor += 1
        parts.append(bytes([has_user]))
        if has_user == 1:
            user, cursor = take_bytes(lineage_payload, cursor)
            parts.append(_hash_field_be(user))
        host, cursor = take_bytes(lineage_payload, cursor)
        parts.append(_hash_field_be(host))
        has_port = lineage_payload[cursor]
        cursor += 1
        parts.append(bytes([has_port]))
        if has_port == 1:
            port_val = struct.unpack_from("<H", lineage_payload, cursor)[0]
            cursor += 2
            parts.append(_hash_field_be(str(port_val).encode("ascii")))
        repo_path, cursor = take_bytes(lineage_payload, cursor)
        parts.append(_hash_field_be(repo_path))
    elif family in (3, 4, 5):
        tag = {3: b"workspace", 4: b"external-local", 5: b"bundled"}[family]
        digest = lineage_payload[cursor:cursor + 32]
        cursor += 32
        path, cursor = take_bytes(lineage_payload, cursor)
        parts.extend([_hash_field_be(tag), _hash_field_be(digest), _hash_field_be(path)])
    else:
        raise ValueError(f"unknown lineage family {family}")
    assert cursor == len(lineage_payload), (cursor, len(lineage_payload))
    return blake3_digest(b"".join(parts))


def ocreq_snapshot(snaps):
    snap_bytes = [_word(len(snaps))]
    for kind, path, extra in snaps:
        if kind == 1:
            snap_bytes.append(_word(1) + _field(path))
        elif kind == 2:
            executable, content = extra
            snap_bytes.append(_word(2) + _field(path) + _word(executable) + _field(content))
        else:
            snap_bytes.append(_word(3) + _field(path) + _field(extra))
    return b"".join(snap_bytes)


def ocreq_package_row(pkg):
    """Encode one complete owner row, including the exact snapshot."""
    owner = pkg.get("owner", 1)
    row = _owner(owner, pkg.get("build", 2), pkg.get("core", b"C" * 32), pkg.get("default", b"D" * 32))
    if owner == 1:
        row += (_field(pkg["name"]) + _field(pkg["lineage_payload"])
                + _field(pkg.get("revision", b"")) + _field(pkg.get("tree", b""))
                + _field(pkg.get("content", b"")) + _field(pkg.get("member", b"")))
    return row + _word(pkg.get("role", 2)) + ocreq_snapshot(pkg.get("snapshots", ()))


def ocreq_multi_package_request(
    packages,
    edges=(),
    root_package=0,
    root_role=2,
    *,
    product=4,
    target_profile=b"alpha_bootstrap",
    commitment_override=None,
):
    """Frame a multi-package OCREQ V1 request with explicit resolutions and edges.

    Each element of `packages` is a dict with keys:
      name, lineage_payload, revision (default b""), tree (default b""),
      content (default b""), member (default b""), role (default 2),
      snapshots (default ()).
    Each element of `edges` is `(requester, scope, alias, target)`.
    Returns `(request_bytes, row_offsets)` where `row_offsets[i]` is the
    request-space byte offset of package row `i`.
    """
    subject_parts = [_word(len(packages))]
    row_offsets = []
    offset = 16 + 4
    for pkg in packages:
        row_offsets.append(offset)
        row = ocreq_package_row(pkg)
        subject_parts.append(row)
        offset += len(row)

    subject_parts.append(_word(len(edges)))
    for requester, scope, alias, target in edges:
        subject_parts.append(_word(requester) + _word(scope) + _field(alias) + _word(target))
    subject_parts.append(_word(root_package) + _word(root_role))
    subject = b"".join(subject_parts)
    if product == 4 and target_profile == b"alpha_bootstrap" and commitment_override is None:
        return _ocreq(subject), row_offsets
    commitment = (
        commitment_override
        if commitment_override is not None
        else blake3_digest(b"omega.ocreq.subject.blake3.v1\x00" + subject)
    )
    invocation = _word(product) + _field(target_profile) + _word(0) + commitment
    request = b"OCREQ\x01\x00\x00" + _word(len(subject)) + _word(len(invocation)) + subject + invocation
    return request, row_offsets


def ocreq_phase3_lineage_cases():
    """Shared Phase 3 identity & ordering vectors for Omega D and Omega C.

    Yields `(label, request_bytes, expected_phase3_failure_offset_or_None, expected_last_key_or_None)`.
    Covers every supported origin (tags 0..5), alias-only changes, changed
    lineage, changed resolution (same key, different instance), canonicality
    rejections, strict unsigned lexicographic ordering, duplicate keys, and
    Phase 3 failure precedence before later phases.
    """
    def field(text):
        return struct.pack("<I", len(text)) + text

    digest = bytes(range(32))
    host = field(b"git.example")
    repo = field(b"org/pkg")

    origins = [
        ("origin-github", b"\x00" + field(b"example") + field(b"pkg")),
        ("origin-gitlab", b"\x01" + repo),
        ("origin-git-https", b"\x02\x00\x00" + host + b"\x00" + repo),
        ("origin-git-ssh", b"\x02\x01\x01" + field(b"git") + host + b"\x01" + struct.pack("<H", 2222) + repo),
        ("origin-git-scp", b"\x02\x02\x01" + field(b"git") + host + b"\x00" + repo),
        ("origin-workspace", b"\x03" + digest + field(b"member")),
        ("origin-external-local", b"\x04" + digest + field(b"/example/pkg")),
        ("origin-bundled", b"\x05" + digest + field(b"system")),
    ]
    for label, payload in origins:
        key = blake3_package_key(b"program", payload)
        req, _ = ocreq_multi_package_request([{"name": b"program", "lineage_payload": payload}])
        yield label, req, None, key

    gh_payload = origins[0][1]
    ssh_payload = origins[3][1]
    gh_key = blake3_package_key(b"program", gh_payload)
    ssh_key = blake3_package_key(b"program", ssh_payload)
    assert gh_key < ssh_key

    # Changed resolution: same (name, lineage) with different revision/tree/content -> identical key.
    req_res1, _ = ocreq_multi_package_request([{
        "name": b"program", "lineage_payload": gh_payload,
        "revision": b"rev-1", "tree": b"tree-1", "content": b"cnt-1",
    }])
    req_res2, _ = ocreq_multi_package_request([{
        "name": b"program", "lineage_payload": gh_payload,
        "revision": b"rev-2", "tree": b"tree-2", "content": b"cnt-2",
    }])
    yield "changed-resolution-a", req_res1, None, gh_key
    yield "changed-resolution-b", req_res2, None, gh_key

    # Alias-only change on dependency edges -> identical package keys, both pass Phase 3.
    two_ordered = [
        {"name": b"program", "lineage_payload": gh_payload, "role": 2},
        {"name": b"program", "lineage_payload": ssh_payload, "role": 1},
    ]
    req_alias_a, _ = ocreq_multi_package_request(two_ordered, edges=[(0, 1, b"alpha_dep", 1)])
    req_alias_b, _ = ocreq_multi_package_request(two_ordered, edges=[(0, 1, b"beta_dep", 1)])
    yield "alias-only-a", req_alias_a, None, ssh_key
    yield "alias-only-b", req_alias_b, None, ssh_key

    # Changed lineage (same name, distinct structured lineage), strictly ordered.
    req_ordered, _ = ocreq_multi_package_request(two_ordered)
    yield "changed-lineage-ordered", req_ordered, None, ssh_key

    # Misordered package rows (0xf4.. before 0x42..): rejected at second row start.
    two_misordered = [two_ordered[1], two_ordered[0]]
    req_mis, offsets_mis = ocreq_multi_package_request(two_misordered)
    yield "misordered-keys", req_mis, offsets_mis[1], None

    # Keep the same ordering failure with a connected graph and matching root role.
    connected, offsets = ocreq_multi_package_request(
        two_misordered, root_package=1, edges=[(1, 1, b"dep", 0)])
    yield "misordered-connected", connected, offsets[1], None

    # Duplicate key (same name + lineage, different resolution): rejected at second row start.
    two_dup = [
        {"name": b"program", "lineage_payload": gh_payload, "revision": b"r1"},
        {"name": b"program", "lineage_payload": gh_payload, "revision": b"r2"},
    ]
    req_dup, offsets_dup = ocreq_multi_package_request(two_dup)
    yield "duplicate-key-diff-resolution", req_dup, offsets_dup[1], None

    # Phase 3 precedes Phase 4 (dangling edge target) and Phase 8 (bad commitment).
    req_precedence, offsets_prec = ocreq_multi_package_request(
        two_misordered,
        edges=[(0, 1, b"bad_edge", 99)],
        commitment_override=b"\x00" * 32,
    )
    yield "phase3-before-phase4-and-phase8", req_precedence, offsets_prec[1], None

    # Canonical spelling rejections (Phase 3 on Phase-2-valid shapes).
    payload_at = 16 + 4 + len(_owner(1, 2)) + 4 + len(b"program") + 4
    canonical_bad = [
        ("bad-github-owner-upper", b"\x00" + field(b"Example") + field(b"pkg"), 1 + 4),
        ("bad-github-repo-dotgit", b"\x00" + field(b"example") + field(b"pkg.git"), 1 + 4 + len(b"example") + 4),
        ("bad-gitlab-no-slash", b"\x01" + field(b"pkg"), 1 + 4),
        ("bad-gitlab-dotgit", b"\x01" + field(b"org/pkg.git"), 1 + 4),
        ("bad-git-https-user", b"\x02\x00\x01" + field(b"git") + host + b"\x00" + repo, 2),
        ("bad-git-host-github", b"\x02\x00\x00" + field(b"github.com") + b"\x00" + repo, 3 + 4),
        ("bad-git-scp-port", b"\x02\x02\x01" + field(b"git") + host + b"\x01" + struct.pack("<H", 22) + repo, 3 + 4 + len(b"git") + len(host)),
        ("bad-git-port-zero", b"\x02\x01\x01" + field(b"git") + host + b"\x01" + struct.pack("<H", 0) + repo, 3 + 4 + len(b"git") + len(host) + 1),
        ("bad-workspace-dotdot", b"\x03" + digest + field(b"a/../b"), 33 + 4),
        ("bad-external-relative", b"\x04" + digest + field(b"relative/path"), 33 + 4),
    ]
    for label, payload, rel_bad in canonical_bad:
        req, _ = ocreq_multi_package_request([{"name": b"program", "lineage_payload": payload}])
        yield label, req, payload_at + rel_bad, None

    # Non-canonical package name (uppercase) rejected at name start.
    req_bad_name, offsets_bn = ocreq_multi_package_request([{"name": b"Program", "lineage_payload": gh_payload}])
    yield "bad-package-name", req_bad_name, offsets_bn[0] + len(_owner(1, 2)) + 4, None


def _ocreq_service_cases(ws_lineage):
    # Two suppliers publish the same service name. Authenticate the alias
    # and source file before applying the grant to its registered edge.
    def service_package(name):
        member = b"src/" + name
        build = (b'machine build(builder:@mutable BuildPlan){'
                 b'builder.product=BuildProduct::Package{name:"' + name + b'"};}')
        return dict(name=name, role=1, build=1, member=member, lineage_payload=ws_lineage(member), snapshots=[
            (2, b"build.omg", (0, build)),
            (2, b"mod.omg", (0, b"public boundary trait Audit {} public boundary trait Admin: Audit {} "
                                b"public machine answer()->u8 reaches Audit {42}")),
        ])

    def register(name, granted):
        return (b'let ' + name + b':DependencyDescription=|dependency|::from_source('
                b'Source::Path{location:"../' + name + b'"});'
                b'_ = |dependency|::add(builder, ' + name
                + (b', @allowed[..]' if granted else b'') + b');')

    def allowance(service):
        return b"let allowed:[BoundaryServiceReference;1]=[Build::service::<" + service + b">(builder)];"

    for label, service, granted, onward_grant, expected in (
        ("service-grant", b"|one|::Audit", b"left", None, 42),
        ("service-grant-child", b"|one|::Admin", b"left", None, 42),
        ("refuse-grant-other-edge", b"|one|::Audit", b"right", None, None),
        ("refuse-grant-other-owner", b"|two|::Audit", b"left", None, None),
        ("refuse-grant-unregistered", b"|one|::Audit", b"", None, None),
        ("refuse-grant-missing", b"|one|::Absent", b"left", None, None),
        ("service-grant-transitive", b"|two|::Audit", b"left", True, 42),
        ("refuse-grant-transitive", b"|two|::Audit", b"left", False, None),
    ):
        left, right = service_package(b"left"), service_package(b"right")
        main = b"use {left}/mod.omg; public machine start()->u8 reaches |mod|::Audit { |mod|::answer() }"
        transitive = onward_grant is not None
        if transitive:
            # The application names right's Audit directly but calls through
            # left. Both crossed edges must grant that same service.
            main = b"use {right}/mod.omg as leaf; " + main.replace(b"|mod|::Audit", b"|leaf|::Audit")
            middle = (b"use {omega}/build/dependency.omg; use {right}/mod.omg as leaf; "
                      b"machine build(builder:@mutable BuildPlan){"
                      b'builder.product=BuildProduct::Package{name:"left"};'
                      + allowance(b"|leaf|::Audit") + register(b"right", onward_grant) + b"}")
            helper = (b"use {right}/mod.omg as leaf; public machine answer()->u8 "
                      b"reaches |leaf|::Audit { |leaf|::answer() }")
            left["snapshots"] = [(2, b"build.omg", (0, middle)), (2, b"mod.omg", (0, helper))]
        build = (b"use {omega}/build/dependency.omg; use run.omg; "
                 b"use {left}/mod.omg as one; use {right}/mod.omg as two; "
                 b"machine build(builder:@mutable BuildPlan){"
                 b'builder.product=BuildProduct::Application{name:"app"};'
                 b"Build::bind(builder,alpha_bootstrap::ProgramEntry,|run|::start);"
                 + allowance(service))
        # Deliberately register in reverse wire order.
        for name in (b"right", b"left"):
            build += register(name, granted == name)
        app = dict(name=b"app", role=2, build=1, member=b"src/app", lineage_payload=ws_lineage(b"src/app"),
                   snapshots=[(2, b"build.omg", (0, build + b"}")), (2, b"run.omg", (0, main))])
        ordered = sorted([app, left, right], key=lambda row: blake3_package_key(row["name"], row["lineage_payload"]))
        root = ordered.index(app)
        edges = [(root, 1, row["name"], ordered.index(row)) for row in (left, right)]
        if transitive:
            edges.append((ordered.index(left), 1, b"right", ordered.index(right)))
        request, _ = ocreq_multi_package_request(ordered, sorted(edges), root)
        yield label, request, expected


def ocreq_multifile_cases():
    """Shared multi-file and cross-package OCREQ V1 vectors for Omega D.

    Yields `(label, request_bytes, expected_exit)` where `expected_exit` is an
    integer Alpha exit status for accepted programs or `None` for refusals.
    """
    digest = b"\x11" * 32

    def ws_lineage(member: bytes, workspace=digest) -> bytes:
        return b"\x03" + workspace + struct.pack("<I", len(member)) + member

    # The indexed linker relocates field and case ordinals independently.
    # Each file stays below the per-unit parser budget. The four files
    # together fill both directories, then one extra row must fail closed.
    fields = b"".join(b"field%d:u8;" % index for index in range(128))
    cases = b"".join(b"case Item%d;" % index for index in range(128))
    declarations = b"".join(b"data Record%d{" % index + fields + b"}data Sum%d{" % index + cases + b"}"
                            for index in range(32))
    imports = b"".join(b"use {pkg}/part%d.omg;" % index for index in range(4))
    for label, extra, expected in (
        ("indexed-field-case-limits", b"", 42),
        ("refuse-indexed-field-overflow", b"data Extra{field:u8;}", None),
        ("refuse-indexed-case-overflow", b"data Extra{case Item;}", None),
    ):
        units = [(2, b"part%d.omg" % index, (0, declarations + (extra if index == 3 else b"")))
                 for index in range(4)]
        request, _ = ocreq_multi_package_request([
            dict(name=b"pkg", lineage_payload=ws_lineage(b"pkg"), role=1, snapshots=units),
            dict(owner=2, role=2, snapshots=[(2, b"main.omg", (0, imports + b"machine main()->u8{42}"))]),
        ], edges=[(1, 1, b"pkg", 0)], root_package=1)
        yield label, request, expected

    # The Build sorts between two same-named entries. Change only the
    # executed Alpha binding while keeping the Linux binding fixed.
    alpha = b"Build::bind(builder,alpha_bootstrap::ProgramEntry,|one|::entry_start);"
    riscv = alpha.replace(b"alpha_bootstrap", b"linux_riscv64").replace(b"|one|", b"|two|")
    for label, binding, expected, anonymous in (
        ("local-build-riscv-entry", riscv + alpha, 42, False),
        ("refuse-local-build-riscv-entry-duplicate", riscv + alpha + riscv, None, False),
        ("refuse-local-build-profile-entry", alpha + riscv.replace(b"linux_riscv64", b"cross_platform_cli"), None, False),
        ("local-build-first", alpha, 42, False),
        ("local-build-second", alpha.replace(b"|one|", b"|two|"), 43, False),
        ("refuse-local-build-no-alpha", b"", None, False),
        ("refuse-local-build-duplicate", alpha + alpha, None, False),
        ("refuse-local-build-unknown", alpha.replace(b"entry_start", b"missing"), None, False),
        ("refuse-local-build-unexecuted", b"", None, False),
        ("local-build-anonymous", alpha, 42, True),
        ("refuse-local-build-anonymous-no-alpha", b"", None, True),
    ):
        build = (b"use a.omg as one; use other.omg as two;"
                 b"machine build(builder:@mutable BuildPlan){"
                 b'builder.product=BuildProduct::Application{name:"app"};'
                 b"Build::bind(builder,linux_x86_64::ProgramEntry,|two|::entry_start);"
                 + binding + b"}")
        if label == "refuse-local-build-unexecuted":
            build += b"machine unused(builder:@mutable BuildPlan){" + alpha + b"}"
        snapshots = [
            (2, b"a.omg", (0, b"public machine entry_start() -> u8 { 42 }")),
            (2, b"build.omg", (0, build)),
            (2, b"other.omg", (0, b"public machine entry_start() -> u8 { 43 }")),
        ]
        # A usable default entry must never rescue a failed local Build.
        if expected is None:
            snapshots.insert(2, (2, b"main.omg", (0, b"machine main() -> u8 { 99 }")))
        owner = ({"owner": 2} if anonymous else
                 {"name": b"app", "lineage_payload": ws_lineage(b"app")})
        payload, _ = ocreq_multi_package_request([dict(owner, build=1, snapshots=snapshots)])
        yield label, payload, expected

    # The Build sees only its imports. Additional Product declarations can
    # renumber the service and both providers before calls are resolved.
    providers = (b"public boundary trait Target{machine value()->u8 reaches none;"
                 b"machine prepare() reaches none;}"
                 b"public First satisfies Target{machine prepare() reaches none{}"
                 b"machine value()->u8 reaches none{42}}"
                 b"public Second satisfies Target{machine value()->u8 reaches none{43}"
                 b"machine prepare() reaches none{}}")
    choose = b"Build::select_provider::<|env|::Target,|env|::First>(builder,alpha_bootstrap);"
    other = choose.replace(b"First", b"Second")
    with_tests = providers + b"public trait Checks { machine run(); }"
    test_only = (b"let checks: TestGroup = builder.tests.group::<|env|::Checks::run>();"
                 + other.replace(b"alpha_bootstrap)", b"alpha_bootstrap, checks)"))
    caller = (b"use env.omg;public machine start()->u8 reaches none{"
              b"|env|::Target::prepare();|env|::Target::value()}")
    # The bundled Linux exit helper selects all three Linux targets.
    linux = other.replace(b"alpha_bootstrap", b"linux_arm64") + other.replace(b"alpha_bootstrap", b"linux_riscv64")
    # The installed system package alone can select more than 256 rows.
    # Resolve the final Alpha choice after the hosted targets, then reject
    # a second implementation for that same service and target.
    hosted = (b"linux_arm64", b"linux_x86_64", b"macos_arm64", b"macos_x86_64",
              b"windows_arm64", b"windows_x86_64")
    directory = bytearray(providers)
    selections = bytearray()
    for ordinal in range(43):
        suffix = str(ordinal).encode()
        directory.extend(providers.replace(b"Target", b"Target" + suffix)
                         .replace(b"First", b"First" + suffix).replace(b"Second", b"Second" + suffix))
        pick = choose.replace(b"Target", b"Target" + suffix).replace(b"First", b"First" + suffix)
        for target in hosted:
            selections.extend(pick.replace(b"alpha_bootstrap", target))
    for label, selection, run, definitions, expected in (
        ("provider-directory", bytes(selections) + choose, caller, bytes(directory), 42),
        ("refuse-local-build-provider-directory-duplicate", bytes(selections) + choose + other, caller, bytes(directory), None),
        ("provider-linux-targets", linux + choose, caller, providers, 42),
        ("refuse-local-build-unknown-linux-target", linux.replace(b"riscv64", b"riscv65") + choose, caller, providers, None),
        ("provider-first", choose, caller, providers, 42),
        ("provider-second", other, caller, providers, 43),
        ("provider-isolated", choose + test_only, caller, with_tests, 42),
        ("refuse-provider-test-only", test_only, caller, with_tests, None),
        ("provider-indexed", choose, caller, providers + b" " * 32768, 42),
        ("refuse-provider-no-alpha", b"", caller, providers, None),
        ("refuse-local-build-provider-duplicate", choose + other, caller, providers, None),
        ("refuse-provider-direct", choose, caller.replace(b"Target", b"First"), providers, None),
        ("refuse-provider-unknown-operation", choose, caller.replace(b"value", b"missing"), providers, None),
        ("refuse-provider-wrong-type", choose, caller, providers.replace(b"{42}", b"{true}"), None),
        ("refuse-provider-reach", choose, caller,
         providers.replace(b"value()->u8 reaches none;", b"value()->u8 reaches Target;"), None),
    ):
        build = (b"use env.omg;use run.omg;machine build(builder:@mutable BuildPlan){"
                 b'builder.product=BuildProduct::Application{name:"app"};'
                 + choose.replace(b"alpha_bootstrap", b"linux_x86_64") + selection
                 + b"Build::bind(builder,alpha_bootstrap::ProgramEntry,|run|::start);}")
        payload, _ = ocreq_multi_package_request([{
            "name": b"app", "lineage_payload": ws_lineage(b"app"), "build": 1,
            "snapshots": [
                (2, b"a.omg", (0, b"boundary trait Other{}")),
                (2, b"build.omg", (0, build)),
                (2, b"env.omg", (0, definitions)),
                (2, b"run.omg", (0, run)),
            ],
        }])
        yield label, payload, expected

    # The implementation precedes its service and spells the members in
    # reverse order. The service's parameter types belong to its own file.
    service = (b"public boundary trait Target{machine value(x:u8)->u8 reaches none;"
               b"machine prepare() reaches none;}")
    adapter = (b"use env.omg;public First satisfies |env|::Target{machine prepare() reaches none{}"
               b"machine value(x:u8)->u8 reaches none{x}}")
    config = (b"use adapter.omg;use env.omg;use run.omg;machine build(builder:@mutable BuildPlan){"
              b'builder.product=BuildProduct::Application{name:"app"};'
              + choose.replace(b"|env|::First", b"|adapter|::First")
              + b"Build::bind(builder,alpha_bootstrap::ProgramEntry,|run|::start);}")
    call = caller.replace(b"value()", b"value(42)")
    for label, body, expected in (
        ("provider-cross-file", adapter, 42),
        ("provider-cross-file-indexed", adapter + b" " * 32768, 42),
        ("refuse-provider-cross-file-duplicate", adapter.replace(b"prepare", b"value"), None),
        ("refuse-provider-cross-file-unknown", adapter.replace(b"prepare", b"other"), None),
        ("refuse-provider-cross-file-missing", adapter.replace(b"machine prepare() reaches none{}", b""), None),
        ("refuse-provider-cross-file-parameter", adapter.replace(b"x:u8", b"x:u16").replace(b"{x}", b"{42}"), None),
    ):
        payload, _ = ocreq_multi_package_request([{
            "name": b"app", "lineage_payload": ws_lineage(b"app"), "build": 1,
            "snapshots": [(2, b"adapter.omg", (0, body)), (2, b"build.omg", (0, config)),
                          (2, b"env.omg", (0, service)), (2, b"run.omg", (0, call))],
        }])
        yield label, payload, expected

    # Service callers see the requirement's published blocking effect
    # even when this implementation can return immediately.
    requirement = b'public boundary trait Reader{machine read()->u8 reaches none blocks?;}'
    implementation = b'public Local satisfies Reader{machine read()->u8 reaches none{42}}'
    select = b'Build::select_provider::<|env|::Reader,|env|::Local>(builder,alpha_bootstrap);'
    config = (b'use env.omg;use run.omg;machine build(builder:@mutable BuildPlan){'
              b'builder.product=BuildProduct::Application{name:"app"};' + select
              + b'Build::bind(builder,alpha_bootstrap::ProgramEntry,|run|::start);}')
    caller = b'use env.omg;public machine start()->u8 reaches none blocks?{blocks? |env|::Reader::read()}'
    announced = implementation.replace(b'none{', b'none blocks?{')
    strict = implementation.replace(b'none{', b'none blocks false{')
    via_helper = (b'use env.omg;machine relay()->u8 reaches none blocks?{blocks? |env|::Reader::read()}'
                  b'public machine start()->u8 reaches none blocks?{blocks? relay()}')
    both = b'crashes? Trap crashes? Abort'
    crash_bound = requirement.replace(b'blocks?', both)
    crash_call = caller.replace(b'{blocks?', b'{').replace(b'blocks?', both)
    trap_body = implementation.replace(b'none{', b'none crashes? Trap{')
    via_crash = via_helper.replace(b'{blocks?', b'{').replace(b'blocks?', both)
    for label, interface, body, run, expected in (
        ("provider-crash", crash_bound, trap_body, crash_call, 42),
        ("provider-crash-narrow", crash_bound, implementation, via_crash, 42),
        ("provider-crash-indexed", crash_bound, trap_body + b" " * 32768, crash_call, 42),
        ("provider-crash-blocks", requirement.replace(b'blocks?', b'blocks? ' + both),
         announced.replace(b'blocks?', b'blocks? crashes? Abort'), caller.replace(b'none blocks?', b'none blocks? ' + both), 42),
        ("refuse-provider-crash-missing", crash_bound, implementation, crash_call.replace(both, b''), None),
        ("refuse-provider-crash-transitive", crash_bound, trap_body, via_crash.replace(both + b'{ relay', b'crashes? Trap{ relay'), None),
        ("refuse-provider-crash-other", crash_bound.replace(both, b'crashes? Abort'), trap_body, crash_call, None),
        ("refuse-provider-crash-unannounced", requirement.replace(b'blocks?', b''), trap_body, crash_call, None),
        ("refuse-provider-crash-guarantee", crash_bound.replace(both, b'crashes Trap'), trap_body, crash_call, None),
        ("provider-blocks", requirement, announced, caller, 42),
        ("provider-blocks-narrow", requirement, implementation, caller, 42),
        ("provider-blocks-false", requirement, strict, caller, 42),
        ("provider-blocks-transitive", requirement, strict, via_helper, 42),
        ("provider-blocks-never", requirement.replace(b' blocks?', b' blocks false'), strict,
         caller.replace(b'blocks?', b''), 42),
        ("refuse-provider-blocks-transitive", requirement, strict, via_helper.replace(b'blocks? relay', b'relay'), None),
        ("refuse-provider-blocks-guaranteed", requirement.replace(b'blocks?', b'blocks'), strict, caller, None),
        ("refuse-provider-blocks-duplicate", requirement.replace(b'blocks?', b'blocks false blocks?'), strict, caller, None),
        ("refuse-provider-blocks-body", requirement, announced.replace(b'blocks?', b'blocks'), caller, None),
        ("refuse-provider-blocks-unmarked", requirement, implementation, caller.replace(b'{blocks?', b'{'), None),
        ("refuse-provider-blocks-bound", requirement, implementation,
         caller.replace(b'none blocks?', b'none blocks false'), None),
        ("refuse-provider-blocks-wider", requirement.replace(b' blocks?', b''), announced, caller, None),
        ("refuse-provider-blocks-fast", requirement.replace(b' blocks?', b' blocks false'), announced, caller, None),
    ):
        payload, _ = ocreq_multi_package_request([{
            "name": b"app", "lineage_payload": ws_lineage(b"app"), "build": 1,
            "snapshots": [(2, b"build.omg", (0, config)), (2, b"env.omg", (0, interface + body)),
                          (2, b"run.omg", (0, run))],
        }])
        yield label, payload, expected

    # Check a buffer count against the same parameter ordinal even when
    # the implementation renames its parameters.
    rule = b' ensures result <= buffer.length'
    args = b'(buffer:@mutable [u8],other:@[u8])->u64'
    slot = b'public boundary trait Reader{machine read' + args + rule + b' reaches none;}'
    body = (b'public Local satisfies Reader{machine read' + args + rule + b' reaches none{0}}').replace(
        b'buffer', b'out_line')
    selection = (config.replace(b'use env.omg;', b'use env.omg;use adapter.omg;')
                 .replace(b'|env|::Local', b'|adapter|::Local'))
    trivial = b'public machine start()->u8 reaches none{42}'
    call = (b'use env.omg;public machine start()->u8 reaches none{'
            b'let count:u64=|env|::Reader::read("abc","d");transition count==0u64{true -> 42,_ -> 1}}')
    fixed = b'public boundary trait Reader{machine read(buffer:@[u8;2])->u8 reaches none;}'
    reader = b'public Local satisfies Reader{machine read(data:@[u8;2])->u8 reaches none{data[1]}}'
    consume = (b'use env.omg;public machine start()->u8 reaches none{'
               b'mutable pair:[u8;2]=[7,42];|env|::Reader::read(@pair)}')
    for label, interface, impl, run, expected in (
        ("provider-array", fixed, reader, consume, 42),
        ("provider-array-indexed", fixed, reader + b" " * 32768, consume, 42),
        ("provider-array-exclusive", fixed.replace(b'@[', b'@mutable ['), reader.replace(b'@[', b'@mutable ['),
         consume.replace(b'@pair', b'@mutable pair'), 42),
        ("refuse-provider-array-length", fixed, reader.replace(b';2]', b';3]'), trivial, None),
        ("refuse-provider-array-length-indexed", fixed, reader.replace(b';2]', b';3]') + b" " * 32768, trivial, None),
        ("refuse-provider-array-access", fixed, reader.replace(b'@[', b'@mutable ['), trivial, None),
        ("refuse-provider-array-element", fixed, reader.replace(b'[u8;', b'[u16;').replace(b'data[1]', b'42'), trivial, None),
        ("provider-length", slot, body, trivial, 42),
        ("provider-length-indexed", slot, body + b" " * 32768, trivial, 42),
        ("provider-length-shared", slot.replace(b'@mutable ', b'@'), body.replace(b'@mutable ', b'@'), call, 42),
        ("refuse-provider-length-wrong-slot", slot, body.replace(b'out_line.length', b'other.length'), trivial, None),
        ("refuse-provider-length-body", slot, body.replace(b'{0}', b'{1}'), trivial, None),
        ("refuse-provider-length-absent", slot, body.replace(b' ensures result <= out_line.length', b''), trivial, None),
        ("refuse-provider-length-entry", slot, body.replace(b' ensures', b' requires'), trivial, None),
        ("refuse-provider-length-access", slot, body.replace(b'@mutable ', b'@'), trivial, None),
    ):
        adapter = b'use env.omg;' + impl.replace(b'satisfies Reader', b'satisfies |env|::Reader')
        payload, _ = ocreq_multi_package_request([{
            "name": b"app", "lineage_payload": ws_lineage(b"app"), "build": 1,
            "snapshots": [(2, b"adapter.omg", (0, adapter)), (2, b"build.omg", (0, selection)),
                          (2, b"env.omg", (0, interface)), (2, b"run.omg", (0, run))],
        }])
        yield label, payload, expected

    # A member returns the declared type, even across files and local aliases.
    response = b'public data Response [copy]{case Empty;case Value(byte:u8);}'
    interface = (response + b'public boundary trait Reader{machine read()->Response reaches none;}'
                 b'public machine query()->u8 reaches none{let x:Response=Reader::read();'
                 b'match x{Response::Value{byte as answer} -> answer,_ -> 1}}')
    responder = (b'use env.omg;public Local satisfies |env|::Reader{'
                 b'machine read()->|env|::Response reaches none{|env|::Response::Value{byte:42}}}')
    invoke = b'use env.omg;public machine start()->u8 reaches none{|env|::query()}'
    record = b'public data Response [copy]{byte:u8;}'
    record_slot = interface.replace(response, record).replace(
        b'match x{Response::Value{byte as answer} -> answer,_ -> 1}', b'x.byte')
    record_body = responder.replace(b'::Value{', b'{')
    for label, header, impl, expected in (
        ("provider-result", interface, responder, 42),
        ("provider-result-indexed", interface, responder + b" " * 32768, 42),
        ("provider-result-record", record_slot, record_body, 42),
        ("refuse-provider-result-other", interface, responder.replace(b'|env|::Response', b'Response') + response, None),
        ("refuse-provider-result-record", record_slot, record_body.replace(b'|env|::Response', b'Response') + record, None),
        ("refuse-provider-result-payload", interface, responder.replace(b'Value{byte:42}', b'Value{byte:true}'), None),
        ("refuse-provider-result-private", interface.replace(b'public data', b'data'), responder, None),
    ):
        payload, _ = ocreq_multi_package_request([{
            "name": b"app", "lineage_payload": ws_lineage(b"app"), "build": 1,
            "snapshots": [(2, b"adapter.omg", (0, impl)), (2, b"build.omg", (0, selection)),
                          (2, b"env.omg", (0, header)), (2, b"run.omg", (0, invoke))],
        }])
        yield label, payload, expected

    def prepare(path, extra=b""):
        return (b"machine build(builder:@mutable BuildPlan){" + extra
                + b' builder.product=BuildProduct::InterpretedBuild{entry:"' + path + b'"};}')

    product = (b"use run.omg as app;"
               b"machine build(builder:@mutable BuildPlan){"
               b'builder.product=BuildProduct::Application{name:"app"};'
               b"Build::bind(builder,alpha_bootstrap::ProgramEntry,|app|::start);}")
    # A preparing registration must have an admitted supplier. A valid
    # successor in the same snapshot cannot satisfy that obligation.
    registration = (b'let dep: DependencyDescription = |dependency|::from_source('
                    b'Source::Bundled { name:"system" }); _ = |dependency|::add(builder, dep);')
    unbound = b"use {omega}/build/dependency.omg;" + prepare(b"product.omg", registration)
    for label, next_stage, expected in (
        ("staged-build", prepare(b"product.omg"), 47),
        ("refuse-local-build-cycle", prepare(b"config/next.omg"), None),
        ("refuse-local-build-root-cycle", prepare(b"build.omg"), None),
        ("refuse-local-build-absent", prepare(b"absent.omg"), None),
        ("refuse-local-build-traversal", prepare(b"config/../product.omg"), None),
        ("refuse-local-build-invalid-stage", prepare(b"product.omg", b"Build::unknown(builder);"), None),
        ("refuse-local-build-unbound-supplier", unbound, None),
    ):
        payload, _ = ocreq_multi_package_request([{
            "name": b"app", "lineage_payload": ws_lineage(b"app"), "build": 1,
            "snapshots": [
                (2, b"build.omg", (0, prepare(b"config/next.omg"))),
                (1, b"config", None),
                (2, b"config/next.omg", (0, next_stage)),
                (2, b"main.omg", (0, b"machine main() -> u8 { 99 }")),
                (2, b"product.omg", (0, product)),
                (2, b"run.omg", (0, b"public machine start() -> u8 { 47 }")),
            ],
        }])
        yield label, payload, expected

    # Multi-file same-package: helper.omg sorts before main.omg in snapshot order.
    req_mf, _ = ocreq_multi_package_request(
        [
            {
                "owner": 2,
                "build": 2,
                "role": 2,
                "snapshots": [
                    (2, b"helper.omg", (0, b"machine answer() -> u8 ensures result == 40 { 40 }\n")),
                    (2, b"main.omg", (0, b"use helper.omg;\nmachine main() -> u8 { let base: u8 = |helper|::answer(); base + 2 }\n")),
                ],
            }
        ],
        edges=(),
        root_package=0,
        root_role=2,
    )
    yield "multifile-same-pkg", req_mf, 42

    # The default Build does not use its supplied input. Only the Product
    # edge exposes the hyphenated supplier; its unused invalid file stays private.
    anonymous = [
        {
            "owner": 1,
            "build": 2,
            "name": b"my-lib",
            "lineage_payload": ws_lineage(b"my-lib"),
            "role": 1,
            "snapshots": [
                (2, b"mod.omg", (0, b"public machine base() -> u8 ensures result == 30 { 30 }\n")),
                (2, b"unused.omg", (0, b"not valid omega syntax @@@\n")),
            ],
        },
        {
            "owner": 2,
            "build": 2,
            "role": 2,
            "snapshots": [
                (2, b"helper.omg", (0, b"use {pkg}/mod.omg;\nmachine add_ten() -> u8 ensures result == 40 { let value: u8 = |mod|::base(); value + 10 }\n")),
                (2, b"main.omg", (0, b"use helper.omg;\nmachine main() -> u8 { let value: u8 = |helper|::add_ten(); value + 2 }\n")),
            ],
        },
    ]
    for label, edges, expected in (
        ("multifile-cross-pkg-anon-root", [(1, 1, b"pkg", 0), (1, 2, b"pkg", 0)], 42),
        ("refuse-anon-build-only-import", [(1, 2, b"pkg", 0)], None),
    ):
        payload, _ = ocreq_multi_package_request(anonymous, edges=edges, root_package=1)
        yield label, payload, expected

    # Named root + cross-package subdirectory import.
    req_sub, _ = ocreq_multi_package_request(
        [
            {
                "owner": 1,
                "build": 2,
                "name": b"mathlib",
                "lineage_payload": ws_lineage(b"mathlib"),
                "role": 1,
                "snapshots": [
                    (2, b"sub/ops.omg", (0, b"public machine seven() -> u8 ensures result == 7 { 7 }\n")),
                ],
            },
            {
                "owner": 1,
                "build": 2,
                "name": b"app",
                "lineage_payload": ws_lineage(b"app"),
                "role": 2,
                "snapshots": [
                    (2, b"main.omg", (0, b"use {math}/sub/ops.omg;\nmachine main() -> u8 { let factor: u8 = |ops|::seven(); factor * 6 }\n")),
                ],
            },
        ],
        edges=[(1, 1, b"math", 0)],
        root_package=1,
        root_role=2,
    )
    yield "cross-pkg-named-subdir", req_sub, 42

    # Refusal: private machine across packages.
    req_priv, _ = ocreq_multi_package_request(
        [
            {
                "owner": 1, "build": 2, "name": b"pkg",
                "lineage_payload": ws_lineage(b"pkg"), "role": 1,
                "snapshots": [(2, b"mod.omg", (0, b"machine secret() -> u8 { 42 }\n"))],
            },
            {
                "owner": 2, "build": 2, "role": 2,
                "snapshots": [(2, b"main.omg", (0, b"use {pkg}/mod.omg;\nmachine main() -> u8 { |mod|::secret() }\n"))],
            },
        ],
        edges=[(1, 1, b"pkg", 0)], root_package=1, root_role=2,
    )
    yield "refuse-private-cross-pkg", req_priv, None

    # Refusal: unknown package alias.
    req_unk, _ = ocreq_multi_package_request(
        [{
            "owner": 2, "build": 2, "role": 2,
            "snapshots": [(2, b"main.omg", (0, b"use {missing}/mod.omg;\nmachine main() -> u8 { 42 }\n"))],
        }],
        edges=(), root_package=0, root_role=2,
    )
    yield "refuse-unknown-pkg-alias", req_unk, None

    # Refusal: missing file in same package.
    req_miss, _ = ocreq_multi_package_request(
        [{
            "owner": 2, "build": 2, "role": 2,
            "snapshots": [(2, b"main.omg", (0, b"use nope.omg;\nmachine main() -> u8 { 42 }\n"))],
        }],
        edges=(), root_package=0, root_role=2,
    )
    yield "refuse-missing-same-pkg-file", req_miss, None

    # Refusal: unranked call cycle across files.
    req_cyc, _ = ocreq_multi_package_request(
        [{
            "owner": 2, "build": 2, "role": 2,
            "snapshots": [
                (2, b"helper.omg", (0, b"use main.omg;\nmachine pong() -> u8 { |main|::ping() }\n")),
                (2, b"main.omg", (0, b"use helper.omg;\nmachine ping() -> u8 { |helper|::pong() }\nmachine main() -> u8 { ping() }\n")),
            ],
        }],
        edges=(), root_package=0, root_role=2,
    )
    yield "refuse-unranked-cross-file-cycle", req_cyc, None

    # Same Product and dependency graph. Only the executed Package
    # declaration can admit the dependency under the requested name.
    for label, body, expected in (
        ("local-build-in-dep", b'builder.product = BuildProduct::Package { name: "pkg" };', 42),
        ("refuse-local-build-wrong-package", b'builder.product = BuildProduct::Package { name: "other" };', None),
        ("refuse-local-build-in-dep", b"", None),
    ):
        build = b"machine build(builder: @mutable BuildPlan) {" + body + b"}\n"
        req_bld, _ = ocreq_multi_package_request(
            [
                {
                    "owner": 1, "build": 1, "name": b"pkg",
                    "lineage_payload": ws_lineage(b"pkg"), "role": 1,
                    "snapshots": [
                        (2, b"build.omg", (0, build)),
                        (2, b"mod.omg", (0, b"public machine ok() -> u8 { 42 }\n")),
                    ],
                },
                {
                    "owner": 2, "build": 2, "role": 2,
                    "snapshots": [(2, b"main.omg", (0, b"use {pkg}/mod.omg;\nmachine main() -> u8 { |mod|::ok() }\n"))],
                },
            ],
            edges=[(1, 1, b"pkg", 0)], root_package=1, root_role=2,
        )
        yield label, req_bld, expected

    # The app sorts before its supplier by key. The dependency's default
    # alias is its declared name, while its location names a different directory.
    registration = (b'_ = Build::dependency(builder, |dependency|::from_source('
                    b'Source::Path { location: "../lib" }));')
    for label, body, workspace, alias, scope, expected in (
        ("local-build-path", registration, digest, b"pkg", 1, 42),
        ("refuse-local-build-missing-path", b"", digest, b"pkg", 1, None),
        ("refuse-local-build-extra-path", registration * 2, digest, b"pkg", 1, None),
        ("refuse-local-build-wrong-path", registration.replace(b"../lib", b"../pkg"), digest, b"pkg", 1, None),
        ("refuse-local-build-other-workspace", registration, b"\x22" * 32, b"pkg", 1, None),
        ("refuse-local-build-wrong-alias", registration, digest, b"other", 1, None),
        ("refuse-local-build-wrong-scope", registration, digest, b"pkg", 2, None),
    ):
        build = (b'use {omega}/build/dependency.omg; use run.omg; machine build(builder:@mutable BuildPlan){'
                 b'builder.product=BuildProduct::Application{name:"app"};'
                 b'Build::bind(builder,alpha_bootstrap::ProgramEntry,|run|::start);' + body + b'}')
        app = dict(name=b"app", role=2, build=1, lineage_payload=ws_lineage(b"src/app"), member=b"src/app",
                   snapshots=[
                       (2, b"build.omg", (0, build)),
                       (2, b"run.omg", (0, b'use {' + alias + b'}/mod.omg; public machine start()->u8 { |mod|::answer() }')),
                   ])
        supplier = dict(name=b"pkg", role=1, build=1, member=b"src/lib",
                        lineage_payload=ws_lineage(b"src/lib", workspace),
                        snapshots=[
                            (2, b"build.omg", (0, b'machine build(builder:@mutable BuildPlan){'
                                                  b'builder.product=BuildProduct::Package{name:"pkg"};}')),
                            (2, b"mod.omg", (0, b'public machine answer()->u8 { 42 }')),
                        ])
        ordered = sorted([app, supplier], key=lambda row: blake3_package_key(row["name"], row["lineage_payload"]))
        root = ordered.index(app)
        request, _ = ocreq_multi_package_request(ordered, [(root, scope, alias, 1 - root)], root)
        yield label, request, expected
        if expected is not None:
            supplier["member"] = b"src/other"
            changed, _ = ocreq_multi_package_request(ordered, [(root, scope, alias, 1 - root)], root)
            yield "refuse-local-build-member-drift", changed, None

            # The supplier preflights mod.omg. Promoting product.omg then
            # shifts both run.omg and mod.omg down by one Product ordinal.
            supplier["member"] = b"src/lib"
            supplier_build = supplier["snapshots"][0][2][1]
            supplier["snapshots"][0] = (2, b"build.omg", (0, b"use mod.omg;" + supplier_build))
            app["snapshots"][0:1] = [
                (2, b"build.omg", (0, prepare(b"product.omg"))),
                (2, b"product.omg", (0, build)),
            ]
            staged, _ = ocreq_multi_package_request(ordered, [(root, scope, alias, 1 - root)], root)
            yield "local-build-staged-path", staged, 42
            app["snapshots"][1] = (2, b"product.omg", (0, build.replace(b"../lib", b"../bad")))
            invalid, _ = ocreq_multi_package_request(ordered, [(root, scope, alias, 1 - root)], root)
            yield "refuse-local-build-staged-path", invalid, None

            # The first Build supplies the successor. Only the final Build
            # registers suppliers for run.omg, even with the same alias.
            import_pkg = b"use {pkg}/mod.omg;"
            dependency = b"use {omega}/build/dependency.omg;"
            first = dependency + prepare(b"product.omg", registration)
            successor = import_pkg + build.replace(registration, b"")
            local = b"public machine start()->u8 {42}"
            caller = app["snapshots"][-1][2][1]
            stage_edge = (root, 2, alias, 1 - root)
            both = [(root, 1, alias, 1 - root), stage_edge]
            for case, initial, next_build, run, edges, status in (
                ("local-build-scope-only", first, successor, local, [stage_edge], 42),
                ("local-build-scope-both", first, import_pkg + build, caller, both, 42),
                ("refuse-local-build-scope-unmatched", prepare(b"product.omg"), successor, local, [stage_edge], None),
                ("refuse-local-build-scope-wrong-source", first.replace(b"../lib", b"../bad"),
                 successor, local, [stage_edge], None),
                ("refuse-local-build-scope-duplicate", dependency + prepare(b"product.omg", registration * 2),
                 successor, local, [stage_edge], None),
                ("refuse-local-build-scope-file", first, successor.replace(b"mod.omg", b"absent.omg"),
                 local, [stage_edge], None),
                ("refuse-local-build-scope-product-missing", first, import_pkg + build, caller, [stage_edge], None),
                ("refuse-local-build-scope-build-missing", first, import_pkg + build, caller, both[:1], None),
                ("refuse-product-uses-build-scope", first, successor, caller, [stage_edge], None),
                ("refuse-local-build-scope-expired", first.replace(b"product.omg", b"next.omg"),
                 successor, local, [stage_edge], None),
            ):
                app["snapshots"] = [(2, b"build.omg", (0, initial)),
                                    (2, b"product.omg", (0, next_build)), (2, b"run.omg", (0, run))]
                if b"next.omg" in initial:
                    app["snapshots"].insert(1, (2, b"next.omg", (0, prepare(b"product.omg"))))
                payload, _ = ocreq_multi_package_request(ordered, edges, root)
                yield case, payload, status

            # Selections name declarations by source site. The supplier
            # completes before the app promotes product.omg and renumbers
            # the catalog. Only a Product path can carry its provider.
            caller_source = b"use env.omg;public machine answer()->u8 reaches none{ |env|::Target::value() }"
            bad_provider = providers.replace(b"{42}", b"{true}")
            for case, picks, body, edges, expected in (
                ("supplier-provider", linux + choose, providers, both, 42),
                ("supplier-provider-indexed", other, providers + b" " * 32768, both, 43),
                ("supplier-provider-private", choose, bad_provider, [stage_edge], 42),
                ("refuse-supplier-provider-body", choose, bad_provider, both, None),
                ("refuse-supplier-unused-member", choose,
                 providers.replace(b"prepare() reaches none{}", b"prepare() reaches none{unknown()}", 1), both, None),
                ("refuse-supplier-other-target", linux + choose, providers.replace(b"{43}", b"{true}"), both, None),
                ("refuse-supplier-inactive", choose.replace(b"alpha_bootstrap", b"linux_arm64"), providers, both, None),
                ("refuse-local-build-supplier-duplicate", choose + other, providers, both, None),
            ):
                config = b"use env.omg;" + supplier_build[:-1] + picks + b"}"
                dep = dict(supplier, snapshots=[(2, b"build.omg", (0, config)),
                                                (2, b"env.omg", (0, body)),
                                                (2, b"mod.omg", (0, caller_source))])
                product_build, run = (import_pkg + build, caller) if edges == both else (successor, local)
                application = dict(app, snapshots=[(2, b"build.omg", (0, first)),
                                                   (2, b"product.omg", (0, product_build)),
                                                   (2, b"run.omg", (0, run))])
                owners = [application, dep] if root == 0 else [dep, application]
                payload, _ = ocreq_multi_package_request(owners, edges, root)
                yield case, payload, expected

            # The helper's imports are outside the Build's initial demand.
            # One attempt can request all of them. On replay every choice,
            # including a failure between two missing declarations, must hold.
            services = [b"service%d" % i for i in range(12)]
            imports = b"".join(b"use " + name + b".omg;" for name in services)
            operations = b"".join(choose.replace(b"|env|", b"|" + name + b"|") for name in services)
            duplicate = other.replace(b"|env|", b"|service0|")
            config = b"use config.omg;" + supplier_build[:-1] + b"|config|::configure(builder);}"
            app_build = dict(app, snapshots=[(2, b"build.omg", (0, first)),
                                             (2, b"product.omg", (0, import_pkg + build)),
                                             (2, b"run.omg", (0, caller))])
            # Identically named services and implementations in different
            # files are legal. A second declaration in the same file is not.
            for case, calls, middle, expected in (
                ("build-demand-providers", operations, providers, 42),
                ("refuse-local-build-demand-duplicate", operations + duplicate, providers, None),
                ("refuse-local-build-demand-missing", operations.replace(b"|service5|::First", b"|service5|::Missing"), providers, None),
                ("refuse-local-build-demand-service-collision", operations, providers + b"boundary trait Target{}", None),
                ("refuse-local-build-demand-ambiguous-provider", operations, providers.replace(b"Second", b"First"), None),
            ):
                helper = imports + b"machine configure(builder:@mutable BuildPlan){" + calls + b"}"
                sources = [(2, b"build.omg", (0, config)), (2, b"config.omg", (0, helper)),
                           (2, b"mod.omg", (0, caller_source.replace(b"env", services[-1])))]
                sources.extend((2, name + b".omg", (0, middle if name == b"service5" else providers)) for name in services)
                dep = dict(supplier, snapshots=sorted(sources))
                owners = [app_build, dep] if root == 0 else [dep, app_build]
                payload, _ = ocreq_multi_package_request(owners, both, root)
                yield case, payload, expected

            # The same alias can name different owners in different scopes.
            # Only the Build supplier contains settings.omg. Only the Product
            # supplier contains mod.omg.
            settings = dict(supplier, lineage_payload=ws_lineage(b"src/config"), member=b"src/config",
                            snapshots=[(2, b"build.omg", (0, supplier_build)),
                                       (2, b"settings.omg", (0, b"public machine answer()->u8 { 7 }"))])
            app["snapshots"] = [
                (2, b"build.omg", (0, first.replace(b"../lib", b"../config"))),
                (2, b"product.omg", (0, b"use {pkg}/settings.omg;" + build)),
                (2, b"run.omg", (0, caller)),
            ]
            ordered = sorted([app, supplier, settings], key=lambda row: blake3_package_key(row["name"], row["lineage_payload"]))
            root = ordered.index(app)
            for label, product_owner, build_owner, expected in (
                ("local-build-scope-split", supplier, settings, 42),
                ("refuse-local-build-scope-swapped", settings, supplier, None),
            ):
                edges = [(root, 1, alias, ordered.index(product_owner)), (root, 2, alias, ordered.index(build_owner))]
                payload, _ = ocreq_multi_package_request(ordered, edges, root)
                yield label, payload, expected

    yield from _ocreq_service_cases(ws_lineage)

    # psi_artifact_codec registers a requirement and a fixture adapter
    # from different files. Both parameters must denote the same record.
    def codec_build(registrations, imports=b""):
        return (b"use codec_test.omg as ctest;" + imports
                + b"machine build(builder:@mutable BuildPlan) {"
                b'builder.product = BuildProduct::Package { name: "psi_artifact_codec" };'
                + registrations + b"}")

    build = codec_build(
        b"_ = builder.tests.group::<|measured|::MeasuredIndexTests::run, |ctest|::with_publish_bufs>(); ",
        b" use measured_index_evidence_test.omg as measured;")
    record = b"public data PublishTestBufs { value:u8; }"
    adapter = (record + b"public data PublishTestFn = machine(bufs:@mutable PublishTestBufs) crashes? Trap;"
               b"public machine with_publish_bufs<const Test:PublishTestFn>() crashes? Trap {"
               b"mutable bufs:PublishTestBufs; Test(@mutable bufs); }")
    for label, origin, expected in (
        ("cross-file-fixture", b"codec_test.omg", 42),
        ("refuse-cross-file-fixture-identity", b"other.omg", None),
        ("refuse-cross-file-fixture-missing", b"missing.omg", None),
    ):
        checks = (b"use " + origin + b" as fixtures; public trait MeasuredIndexTests {"
                  b"machine run(buffers:@mutable |fixtures|::PublishTestBufs) crashes? Trap; }")
        request, _ = ocreq_multi_package_request([
            dict(name=b"psi_artifact_codec", lineage_payload=ws_lineage(b"codec"), build=1, role=1,
                 snapshots=[(2, b"build.omg", (0, build)),
                            (2, b"codec_test.omg", (0, adapter)),
                            (2, b"measured_index_evidence_test.omg", (0, checks)),
                            (2, b"other.omg", (0, record))]),
            dict(owner=2, build=2, role=2, snapshots=[(2, b"main.omg", (0, b"machine main()->u8 { 42 }"))]),
        ], edges=[(1, 1, b"psi_artifact_codec", 0)], root_package=1)
        yield label, request, expected

    # One trait can register several operations with a shared adapter.
    contract = (b"public trait PublishTests {machine run(bufs:@mutable PublishTestBufs) crashes? Trap;"
                b"machine constructor_limits(bufs:@mutable PublishTestBufs) crashes? Trap;}")
    run = b"_ = builder.tests.group::<|ctest|::PublishTests::run, |ctest|::with_publish_bufs>();"
    limits = run.replace(b"::run,", b"::constructor_limits,")
    for label, trait, registrations, expected in (
        ("multi-operation-fixture", contract, limits + run, 42),
        ("refuse-local-build-multi-operation-duplicate", contract.replace(b"constructor_limits", b"run"), run, None),
        ("refuse-local-build-multi-operation-missing", contract, limits.replace(b"limits", b"missing"), None),
        ("refuse-local-build-multi-operation-mismatch",
         contract.replace(b"limits(bufs:@mutable PublishTestBufs", b"limits(bufs:@mutable u8"), run + limits, None),
    ):
        request, _ = ocreq_multi_package_request([
            dict(name=b"psi_artifact_codec", lineage_payload=ws_lineage(b"codec"), build=1, role=1,
                 snapshots=[(2, b"build.omg", (0, codec_build(registrations))),
                            (2, b"codec_test.omg", (0, adapter + trait))]),
            dict(owner=2, build=2, role=2, snapshots=[(2, b"main.omg", (0, b"machine main()->u8 { 42 }"))]),
        ], edges=[(1, 1, b"psi_artifact_codec", 0)], root_package=1)
        yield label, request, expected

    # Both inline and named satisfactions resolve the requested operation,
    # independent of member order. The second operation has a different result.
    trait = b"public trait Values{machine flag()->bool8;machine answer()->u8;}"
    block = b"public Local satisfies Values{machine answer()->u8{42} machine flag()->bool8{true}}"
    inline = b"use values.omg;machine main()->u8{|values|::Local::answer()}"
    named = (b"use values.omg;machine main()->u8{result()}"
             b"machine result()->u8 satisfies |values|::Values::answer {42}")
    for label, definition, caller, expected in (
        ("multi-operation-inline", trait + block, inline, 42),
        ("multi-operation-named", trait, named, 42),
        ("multi-operation-indexed", trait + block + b" " * 32768, inline, 42),
        ("multi-operation-named-indexed", trait + b" " * 32768, named, 42),
        ("refuse-multi-operation-missing", trait + block.replace(b"machine flag()->bool8{true}", b""), inline, None),
        ("refuse-multi-operation-duplicate", trait + block.replace(b"flag", b"answer"), inline, None),
        ("refuse-multi-operation-signature", trait + block.replace(b"bool8{true}", b"u8{12}"), inline, None),
        ("refuse-multi-operation-named", trait, named.replace(b"::answer", b"::flag"), None),
    ):
        payload, _ = ocreq_multi_package_request([{
            "owner": 2, "build": 2, "role": 2,
            "snapshots": [(2, b"main.omg", (0, caller)), (2, b"values.omg", (0, definition))],
        }])
        yield label, payload, expected

    # Validate the same group as a supplier and as the application.
    # The checks file is only imported by the Build in both requests.
    group = b"_ = builder.tests.group::<|checks|::Checks::run>();"
    named = group.replace(b"_ =", b"let tests: TestGroup =")
    tag = b'TestGroup::tag(tests, "storage");'
    private = b"tests.inputs.private_filesystem = true;"
    clock = (b"public boundary trait Clock { machine now() -> u8 reaches Clock; } "
             b"public LocalClock satisfies Clock { machine now() -> u8 reaches Clock { 1 } }")
    select = b"Build::select_provider::<|checks|::Clock, |checks|::LocalClock>(builder, alpha_bootstrap, tests);"
    adapted = group.replace(b"run>", b"run, |checks|::setup>")
    fixture = (b"public data Buffer { value:u8; } public data Action = machine(buf:@mutable Buffer); "
               b"public machine setup<const Test:Action>() { mutable buf:Buffer; Test(@mutable buf); }")
    forwarding = (b"public data Action = machine() crashes? Trap; "
                  b"public machine setup<const Test:Action>() crashes? Trap { Test(); }")
    bounded = forwarding.replace(b"Trap;", b"Trap reaches none;")

    def restrict_adapter(source):
        return source.replace(b"Trap {", b"Trap reaches none {")

    for label, declaration, registration, adapter, expected in (
        ("local-build-dep-group", b"run() crashes? Trap", group, b"", 42),
        ("local-build-dep-group-fixture", b"run(buf:@mutable Buffer)", adapted, fixture, 42),
        ("local-build-dep-group-forward", b"run() crashes? Trap", adapted, forwarding, 42),
        ("local-build-dep-group-forward-open", b"run() crashes? Trap reaches none", adapted, forwarding, 42),
        ("local-build-dep-group-forward-infer", b"run() crashes? Trap reaches none", adapted, bounded, 42),
        ("local-build-dep-group-forward-empty", b"run() crashes? Trap reaches none", adapted, restrict_adapter(bounded), 42),
        ("refuse-local-build-dep-group-forward-open-requirement", b"run() crashes? Trap", adapted, bounded, None),
        ("refuse-local-build-dep-group-forward-open-callback", b"run() crashes? Trap reaches none",
         adapted, restrict_adapter(forwarding), None),
        ("refuse-local-build-dep-group-forward-arity", b"run()", adapted, fixture, None),
        ("refuse-local-build-dep-group-forward-effect", b"run()", adapted, forwarding, None),
        ("refuse-local-build-dep-group-fixture", b"run(buf:@mutable u8)", adapted, fixture, None),
        ("refuse-local-build-dep-group-missing", b"other()", group, b"", None),
        ("refuse-local-build-dep-group-duplicate", b"run()", group * 2, b"", None),
        ("refuse-local-build-dep-group-parameter", b"run(value:u8)", group, b"", None),
        ("refuse-local-build-dep-group-return", b"run()->u8", group, b"", None),
        ("local-build-dep-group-tags", b"run()", named + tag + tag.replace(b"storage", b"st\\x6frage") +
         tag.replace(b"storage", "café".encode()) + private, b"", 42),
        ("local-build-dep-group-tags-adapter", b"run(buf:@mutable Buffer)", adapted.replace(b"_ =", b"let tests: TestGroup =") + tag,
         fixture, 42),
        ("refuse-local-build-dep-group-tag-empty", b"run()", named + tag.replace(b"storage", b""), b"", None),
        ("refuse-local-build-dep-group-tag-nul", b"run()", named + tag.replace(b"storage", b"a\\x00b"), b"", None),
        ("refuse-local-build-dep-group-tag-utf8", b"run()", named + tag.replace(b"storage", b"\\xff"), b"", None),
        ("refuse-local-build-dep-group-tag-unissued", b"run()", group + tag, b"", None),
        ("refuse-local-build-dep-group-tag-kind", b"run()", named + tag.replace(b"tests,", b"builder,"), b"", None),
        ("local-build-dep-group-private", b"run()", named + private, b"", 42),
        ("local-build-dep-group-provider", b"run()", named + select, clock, 42),
        ("refuse-local-build-dep-group-unknown", b"run()", group + private, b"", None),
        ("refuse-local-build-dep-group-nonboolean", b"run()", named + private.replace(b"true", b"1"), b"", None),
        ("refuse-local-build-dep-group-provider-repeat", b"run()", named + select * 2, clock, None),
        ("refuse-local-build-dep-group-provider-missing", b"run()", named + select, b"", None),
    ):
        build = (b"use checks.omg; machine build(builder: @mutable BuildPlan) {"
                 b'builder.product = BuildProduct::Package { name: "pkg" };' + registration + b"}")
        checks = b"public trait Checks { machine " + declaration + b"; }" + adapter
        request, _ = ocreq_multi_package_request(
            [
                {
                    "name": b"pkg", "lineage_payload": ws_lineage(b"pkg"), "build": 1, "role": 1,
                    "snapshots": [
                        (2, b"build.omg", (0, build)),
                        (2, b"checks.omg", (0, checks)),
                        (2, b"mod.omg", (0, b"public machine ok() -> u8 { 42 }")),
                    ],
                },
                {
                    "owner": 2, "build": 2, "role": 2,
                    "snapshots": [(2, b"main.omg", (0, b"use {pkg}/mod.omg; machine main()->u8 { |mod|::ok() }"))],
                },
            ],
            edges=[(1, 1, b"pkg", 0)], root_package=1, root_role=2,
        )
        yield label, request, expected

        app_build = (b"use checks.omg; use main.omg; machine build(builder: @mutable BuildPlan) {"
                     b'builder.product = BuildProduct::Application { name: "app" };' + registration
                     + b"Build::bind(builder,alpha_bootstrap::ProgramEntry,|main|::start);}")
        request, _ = ocreq_multi_package_request([
            dict(name=b"app", lineage_payload=ws_lineage(b"app"), build=1, role=2, snapshots=[
                (2, b"build.omg", (0, app_build)),
                (2, b"checks.omg", (0, checks)),
                (2, b"main.omg", (0, b"public machine start()->u8 { 42 }")),
            ])])
        yield label.replace("-dep-group", "-app-group"), request, expected

    # A supplier can request private backing for a blocking host test.
    # Its declared services must resolve even though no test root runs.
    host = b"machine run() blocks? terminates? reaches |io|::Read + |io|::Write crashes? Trap;"
    for label, operation, expected in (
        ("local-build-dep-group-host", host, 42),
        ("local-build-dep-group-host-abort", host.replace(b"Trap", b"Abort"), 42),
        ("local-build-dep-group-host-both", host.replace(b"Trap", b"Trap crashes? Abort"), 42),
        ("refuse-local-build-dep-group-host-cause", host.replace(b"Trap", b"Unknown"), None),
        ("refuse-local-build-dep-group-host-abort-repeat", host.replace(b"Trap", b"Abort crashes? Abort"), None),
        ("refuse-local-build-dep-group-host-unknown", host.replace(b"Write", b"Missing"), None),
        ("refuse-local-build-dep-group-host-repeat", host.replace(b"blocks?", b"blocks? blocks?"), None),
    ):
        settings = (b"use checks.omg; machine build(builder:@mutable BuildPlan){"
                    b'builder.product=BuildProduct::Package{name:"pkg"};' + named + private + b"}")
        checks = b"use io.omg;public trait Checks{" + operation + b"}"
        services = b"public boundary trait Read{}public boundary trait Write{}"
        request, _ = ocreq_multi_package_request([
            dict(name=b"pkg", lineage_payload=ws_lineage(b"pkg"), build=1, role=1,
                 snapshots=[(2, b"build.omg", (0, settings)),
                            (2, b"checks.omg", (0, checks)),
                            (2, b"io.omg", (0, services))]),
            dict(owner=2, build=2, role=2, snapshots=[(2, b"main.omg", (0, b"machine main()->u8 { 42 }"))]),
        ], edges=[(1, 1, b"pkg", 0)], root_package=1)
        yield label, request, expected

    # A supplier imports tests whose implementation-only dependencies
    # need not enter Build checking. Referencing another package in the
    # requirement itself must load the exact declaring file and its peers.
    settings = (b"use {omega}/build/dependency.omg;use checks.omg;"
                b"machine build(builder:@mutable BuildPlan){"
                b'builder.product=BuildProduct::Package{name:"pkg"};'
                b'_ = Build::dependency(builder,|dependency|::from_source(Source::Path{location:"../io"}));'
                + group + b"}")
    imports = b"use {io}/read.omg;use {io}/write.omg;"
    both = b"reaches |read|::Read + |write|::Write"
    for label, reach, read, write, expected in (
        ("build-demand-indirect", both, b"public boundary trait Read{}", b"public boundary trait Write{}", 42),
        ("build-demand-unused", b"reaches none", b"machine broken(", b"public boundary trait Write{}", 42),
        ("refuse-local-build-demand-invalid", both, b"machine broken(", b"public boundary trait Write{}", None),
        ("refuse-local-build-demand-private", both, b"public boundary trait Read{}", b"boundary trait Write{}", None),
        ("refuse-local-build-demand-wrong", both, b"public boundary trait Read{}", b"public boundary trait Other{}", None),
    ):
        checks = imports + b"public trait Checks {machine run() " + reach + b";}"
        io = dict(name=b"io", member=b"src/io", lineage_payload=ws_lineage(b"src/io"), build=2, role=1,
                  snapshots=[(2, b"read.omg", (0, read)), (2, b"write.omg", (0, write))])
        pkg = dict(name=b"pkg", member=b"src/pkg", lineage_payload=ws_lineage(b"src/pkg"), build=1, role=1,
                   snapshots=[(2, b"build.omg", (0, settings)), (2, b"checks.omg", (0, checks))])
        ordered = sorted([io, pkg], key=lambda row: blake3_package_key(row["name"], row["lineage_payload"]))
        ordered.append(dict(owner=2, build=2, role=2, snapshots=[(2, b"main.omg", (0, b"machine main()->u8 {42}"))]))
        edges = [(ordered.index(pkg), 1, b"io", ordered.index(io)), (2, 1, b"pkg", ordered.index(pkg))]
        request, _ = ocreq_multi_package_request(ordered, edges, root_package=2)
        yield label, request, expected

        if label == "build-demand-unused":
            # Reaching that same file in the Product still checks it.
            ordered[2]["snapshots"] = [(2, b"main.omg", (0, b"use {io}/read.omg;machine main()->u8 {42}"))]
            edges.insert(-1, (2, 1, b"io", ordered.index(io)))
            request, _ = ocreq_multi_package_request(ordered, edges, root_package=2)
            yield "refuse-product-demand-invalid", request, None

    # A qualified group uses only its own signature. A bare one must
    # establish uniqueness even if an indirect sibling has the same name.
    signature = b"public trait Checks{machine run();}"
    bare = group.replace(b"|checks|::", b"")
    indirect = b"use sibling.omg;public trait Checks{machine run() reaches |sibling|::Clock;}"
    for label, registration, checks, sibling, expected in (
        ("build-demand-local", group, indirect, b"public boundary trait Clock{}", 42),
        ("refuse-local-build-demand-local-private", group, indirect, b"boundary trait Clock{}", None),
        ("build-demand-local-unused", group, b"use sibling.omg;" + signature, b"machine broken(", 42),
        ("refuse-local-build-demand-local", group, indirect, b"machine broken(", None),
        ("refuse-local-build-demand-local-name", group, indirect, b"boundary trait Other{}", None),
        ("build-demand-bare", bare, b"use sibling.omg;", signature, 42),
        ("refuse-local-build-demand-bare-ambiguous", bare, b"use sibling.omg;" + signature, signature, None),
    ):
        build = (b"use checks.omg;machine build(builder:@mutable BuildPlan){"
                 b'builder.product=BuildProduct::Package{name:"pkg"};' + registration + b"}")
        request, _ = ocreq_multi_package_request([
            dict(name=b"pkg", lineage_payload=ws_lineage(b"pkg"), build=1, role=1,
                 snapshots=[(2, b"build.omg", (0, build)), (2, b"checks.omg", (0, checks)),
                            (2, b"sibling.omg", (0, sibling))]),
            dict(owner=2, build=2, role=2, snapshots=[(2, b"main.omg", (0, b"machine main()->u8 {42}"))]),
        ], edges=[(1, 1, b"pkg", 0)], root_package=1)
        yield label, request, expected

    # Refusal: executable .omg in dependency package.
    req_exec, _ = ocreq_multi_package_request(
        [
            {
                "owner": 1, "build": 2, "name": b"pkg",
                "lineage_payload": ws_lineage(b"pkg"), "role": 1,
                "snapshots": [(2, b"mod.omg", (1, b"public machine ok() -> u8 { 42 }\n"))],
            },
            {
                "owner": 2, "build": 2, "role": 2,
                "snapshots": [(2, b"main.omg", (0, b"use {pkg}/mod.omg;\nmachine main() -> u8 { |mod|::ok() }\n"))],
            },
        ],
        edges=[(1, 1, b"pkg", 0)], root_package=1, root_role=2,
    )
    yield "refuse-executable-omg-in-dep", req_exec, None

    # Refusal: multi-file root package without main.omg.
    req_nm, _ = ocreq_multi_package_request(
        [{
            "owner": 2, "build": 2, "role": 2,
            "snapshots": [
                (2, b"a.omg", (0, b"machine a() -> u8 { 42 }\n")),
                (2, b"b.omg", (0, b"machine main() -> u8 { 42 }\n")),
            ],
        }],
        edges=(), root_package=0, root_role=2,
    )
    yield "refuse-multifile-root-without-main-omg", req_nm, None

    # Refusal: Build-scoped edge (scope == 2) not visible to Product sources.
    req_bscope, _ = ocreq_multi_package_request(
        [
            {
                "owner": 1, "build": 2, "name": b"pkg",
                "lineage_payload": ws_lineage(b"pkg"), "role": 1,
                "snapshots": [(2, b"mod.omg", (0, b"public machine ok() -> u8 { 42 }\n"))],
            },
            {
                "owner": 2, "build": 2, "role": 2,
                "snapshots": [(2, b"main.omg", (0, b"use {pkg}/mod.omg;\nmachine main() -> u8 { |mod|::ok() }\n"))],
            },
        ],
        edges=[(1, 2, b"pkg", 0)], root_package=1, root_role=2,
    )
    yield "refuse-build-scope-edge-in-product", req_bscope, None

    # Refusal: non-identifier Product dependency alias.
    req_bad_alias, _ = ocreq_multi_package_request(
        [
            {
                "owner": 1, "build": 2, "name": b"my-lib",
                "lineage_payload": ws_lineage(b"my-lib"), "role": 1,
                "snapshots": [(2, b"mod.omg", (0, b"public machine ok() -> u8 { 42 }\n"))],
            },
            {
                "owner": 2, "build": 2, "role": 2,
                "snapshots": [(2, b"main.omg", (0, b"machine main() -> u8 { 42 }\n"))],
            },
        ],
        edges=[(1, 1, b"my-lib", 0)], root_package=1, root_role=2,
    )
    yield "refuse-non-ident-product-alias", req_bad_alias, None
