"""Check reference-only opaque declarations with an Epsilon-built Omega compiler."""
from compiler_cases import ROOT, run_cases

END = "machine main()->u8{42}"
HANDLE = "public boundary data Handle; "
CELL = "data Registration{token:Handle;count:u64;} "
FORWARD = "machine observer(token:@Handle)->u8{42} "
SHARED = "machine pair(a:@Handle,b:@Handle)->u8{42} "
EXCLUSIVE = "machine pair(a:@mutable Handle,b:@mutable Handle)->u8{42} "
MIXED = "machine pair(a:@Handle,b:@mutable Handle)->u8{42} "

def linux_process_arguments():
    source = (ROOT / "source/library/system/linux_arguments.omg").read_text()
    table = source.index("public boundary data ArgumentTable;")
    record = source.index("public data Arguments {", table)
    declarations = source[table:source.index("\n}", record) + 2]
    consumer = ("use part1.omg; machine observe(args:@|part1|::Arguments)->u8{42} "
                "machine forward(args:@|part1|::Arguments)->u8{observe(args)} " + END)
    return consumer, declarations


PROGRAMS = (
    ("linux-process-arguments", linux_process_arguments(), 42),
    ("private", "boundary data Handle; " + END, 42),
    ("public-linear", "public boundary data Handle [linear]; " + END, 42),
    ("declared-copy", "boundary data Handle [copy]; " + END, 42),
    ("borrow-in-import", ("use part1.omg; machine check(t:@|part1|::Handle)->u8{42} " + END, HANDLE), 42),
    ("forward", HANDLE + FORWARD + "machine forward(t:@mutable Handle)->u8{observer(t)} " + END, 42),
    ("shared-twice", HANDLE + SHARED + "machine share(t:@mutable Handle)->u8{pair(t,t)} " + END, 42),
    ("independent-roots", HANDLE + EXCLUSIVE +
     "machine forward(a:@mutable Handle,b:@mutable Handle)->u8{pair(a,b)} " + END, 42),
    ("unbound-container", HANDLE + CELL + "machine observe(c:@Registration)->u8{42} " + END, 42),
    ("nested-unbound-container", CELL + HANDLE + "data Outer{r:Registration;} " + END, 42),
)

REFUSALS = (
    ("local-needs-layout", HANDLE + "machine main()->u8{let t:Handle;42}", 2),
    ("record-literal", HANDLE + "machine main()->u8{let t:Handle=Handle{};42}", 2),
    ("opaque-result", HANDLE + "machine forge()->Handle{Handle{}} " + END, 2),
    ("copy-cannot-construct", "boundary data Handle [copy]; machine forge()->Handle{Handle{}} " + END, 2),
    ("parameter-needs-layout", HANDLE + "machine take(t:Handle)->u8{42} " + END, 2),
    ("field-access", HANDLE + "machine read(t:@Handle)->u8{t.x} " + END, 1),
    ("container-by-value", HANDLE + CELL + "machine main()->u8{let r:Registration;42}", 2),
    ("container-offset", HANDLE + CELL + "machine read(r:@Registration)->u64{r.count} " + END, 2),
    ("different-declaration", HANDLE + "boundary data Other; " + FORWARD +
     "machine wrong(t:@Other)->u8{observer(t)} " + END, 2),
    ("overlapping-exclusive", HANDLE + EXCLUSIVE + "machine bad(t:@mutable Handle)->u8{pair(t,t)} " + END, 1),
    ("overlapping-shared-exclusive", HANDLE + MIXED + "machine bad(t:@mutable Handle)->u8{pair(t,t)} " + END, 1),
    ("duplicate-type", HANDLE + "data Handle{} " + END, 1),
    ("unbound-hides-duplicate-field", HANDLE + "data Bad{a:Handle;a:u8;} " + END, 1),
    ("unbound-hides-unknown-type", HANDLE + "data Bad{a:Handle;b:Missing;} " + END, 2),
)


if __name__ == "__main__":
    run_cases(__doc__, PROGRAMS, REFUSALS)
