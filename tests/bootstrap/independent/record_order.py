"""Verify an entry bound on the exact record and field supplied at a call."""
from compiler_cases import encode, run_cases


schema = "public data Packet {start:u32;length:u32;}"
select = "public machine select(p:@Packet,i:u32)->u8 requires i<p.length{42}"
inside = "public machine inside(p:@Packet,i:u32)->u8 requires i<=p.length{42}"
main = "machine main()->u8{let mutable p:|api|::Packet;p.length=2;checked(@p,1)}"
checked = ("machine checked(p:@|api|::Packet,i:u32)->u8{"
           "transition i<p.length{true->|api|::select(p,i),_->7}}")
relay = ("public machine relay(p:@Packet,i:u32)->u8 requires i<p.length"
         "{inside(p,i+1)}")


def product(caller, provider):
    return encode([("app", 0), ("records", 0)], [(0, 1, "records")],
                  [(0, ("use {records}/api.omg;" + caller).encode()), (1, (schema + provider).encode())],
                  0, b"main", paths=["main.omg", "api.omg"])[0]


programs = [
    ("checked-guard", product(main + checked, select), 42),
    ("forward-successor", product(main + checked.replace("|api|::select", "|api|::relay"), relay + inside), 42),
    ("nested-field", product("data Both{padding:u32;right:|api|::Packet;}"
        "machine main()->u8{let mutable both:Both;both.right.length=2;checked(@both,1)}"
        "machine checked(both:@Both,i:u32)->u8{transition i<both.right.length{"
        "true->|api|::select(@both.right,i),_->7}}", select), 42),
]
refusals = [
    ("different-field", product(main + checked.replace("i<p.length", "i<p.start"), select), 2),
    ("inclusive-guard", product(main + checked.replace("i<p.length", "i<=p.length"), select), 2),
    ("different-instance", product("machine main()->u8{let mutable a:|api|::Packet;"
        "let mutable b:|api|::Packet;a.length=2;checked(@a,@b,1)}"
        "machine checked(a:@|api|::Packet,b:@|api|::Packet,i:u32)->u8{"
        "transition i<a.length{true->|api|::select(b,i),_->7}}", select), 2),
    ("stale-after-call", product("machine main()->u8{let mutable p:|api|::Packet;p.length=2;checked(@mutable p,1)}"
        "machine checked(p:@mutable |api|::Packet,i:u32)->u8{transition i<p.length{"
        "true->|api|::consume(clear(p),p,i),_->7}}"
        "machine clear(p:@mutable |api|::Packet)->u8{p.length=0;0}",
        "public machine consume(ignored:u8,p:@Packet,i:u32)->u8 requires i<p.length{42}"), 2),
]
if __name__ == "__main__":
    run_cases(__doc__, programs, refusals)
