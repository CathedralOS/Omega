"""Run the four sealed core byte observations against actual Alpha byte views."""
from compiler_cases import ROOT, encode, run_cases


CATALOG_PATH = "collections/byte_observation.omg"
CATALOG = (ROOT / "source/library/core" / CATALOG_PATH).read_bytes()
IMPORT = "use {omega}/language/core/collections/byte_observation.omg as obs;"


def packet(driver, source=CATALOG, path=CATALOG_PATH, role=1, edges=()):
    return encode([("app", 0), ("omega_language_core", role)], list(edges),
                  [(0, driver.encode()), (1, source)], 0, b"main",
                  paths=["main.omg", path])[0]


def checks(rows):
    declarations = []
    predicates = []
    for index, (operation, data, expected) in enumerate(rows):
        argument = '""'
        if data:
            name = f"input{index}"
            items = ",".join(map(str, data))
            declarations.append(f"let {name}:[u8;{len(data)}]=[{items}];")
            argument = f"@{name}[..]"
        predicates.append(f"(|obs|::{operation}({argument})=={str(expected).lower()})")
    body = "".join(declarations) + "match " + " && ".join(predicates) + "{true->42,_->7}"
    return packet(IMPORT + "machine main()->u8 {" + body + "}")


def valid_utf8(data):
    try:
        data.decode("utf-8")
    except UnicodeDecodeError:
        return False
    return True


utf8_inputs = (
    b"", b"a", b"\x00", b"\xc2\x80", b"\xdf\xbf", b"\xe0\xa0\x80", b"\xed\x9f\xbf",
    b"\xef\xbf\xbf", b"\xf0\x90\x80\x80", b"\xf4\x8f\xbf\xbf", b"a\xf1\x80\x80\x80z",
    b"\x80", b"\xc0\x80", b"\xc1\xbf", b"\xe0\x9f\xbf", b"\xed\xa0\x80",
    b"\xf0\x8f\xbf\xbf", b"\xf4\x90\x80\x80", b"\xf5\x80\x80\x80",
    b"\xff", b"\xc2", b"\xe0\xa0", b"\xf0\x90\x80", b"a\xe2(\xa1",
)
rows = [("valid_utf8", data, valid_utf8(data)) for data in utf8_inputs]
programs = [(f"utf8-{i}", checks(rows[i:i+3]), 42) for i in range(0, len(rows), 3)]
for operation, predicate in (("non_empty", bool), ("no_nul", lambda data: 0 not in data),
                             ("ascii_only", bytes.isascii)):
    programs.append((operation, checks([(operation, data, predicate(data))
                                        for data in (b"", b"a", b"a\x00", b"\xff")]), 42))
programs.extend([
    ("selected-subrange", packet(IMPORT + "machine main()->u8{let frame:[u8;4]=[255,104,105,0]; "
        "match |obs|::valid_utf8(@frame[1..3]) && |obs|::no_nul(@frame[1..3]) {true->42,_->7}}"), 42),
    ("same-name-authored-body", 'machine valid_utf8(value:@[u8])->bool{false} '
        'machine main()->u8{match valid_utf8("ascii"){true->7,_->42}}', 42),
])
demanded_driver = IMPORT + 'machine main()->u8 {match |obs|::valid_utf8("a"){true->42,_->7}}'
other_driver = 'use {omega}/language/core/other.omg as obs;machine main()->u8 {match |obs|::valid_utf8("a"){true->42,_->7}}'
unowned_driver = 'use {dep}/collections/byte_observation.omg as obs;machine main()->u8 {match |obs|::valid_utf8("a"){true->42,_->7}}'
refusals = [
    ("edited-catalog", packet(demanded_driver, CATALOG + b"// edited\n"), 1),
    ("uncatalogued-file", packet(other_driver, path="other.omg"), 1),
    ("uncatalogued-owner", packet(unowned_driver, role=0, edges=[(0, 1, "dep")]), 1),
    ("authored-bodyless", "machine innocent()->u8; machine main()->u8{42}", 1),
    ("authored-bodyless-contract", "machine unknown(x:u8)->u8 ensures result==x; "
     "machine main()->u8 {unknown(42)}", 1),
    ("predicate-missing-operand", "boundary trait Fetch { machine get(x:u8)->u8 requires x < ; } "
     "machine main()->u8 {42}", 1),
    ("predicate-missing-after-comma", "boundary trait Fetch { machine get(x:u8)->u8 requires x < 5,; } "
     "machine main()->u8 {42}", 1),
]

if __name__ == "__main__":
    run_cases(__doc__, programs, refusals)
