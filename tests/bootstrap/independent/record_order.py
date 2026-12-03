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
# A reverse-indexed context is the lookup shape used by the proof kernel.
context = "data Context { size: u32; entries: [u32; 128]; }"
lookup = """
machine lookup(context: @Context, index: u32) -> u32 {
    let size: u32 = context.size;
    transition index < size && size <= 128 {
        true -> read(context, index),
        _ -> 0
    }
    machine read(context: @Context, index: u32) -> u32
    requires index < context.size, context.size <= 128 {
        let distance: u32 = index + 1;
        let position: u32 = context.size - distance;
        context.entries[position]
    }
}
"""
driver = """
machine main() -> u8 {
    let mutable context: Context;
    context.size = 5;
    context.entries[4] = 17;
    context.entries[0] = 25;
    match lookup(@context, 0) == 17 && lookup(@context, 4) == 25 && lookup(@context, 5) == 0 {
        true -> 42,
        _ -> 7
    }
}
"""
programs.extend([
    ("reverse-index", context + lookup + driver, 42),
    ("second-copy", context + lookup.replace("let size: u32 = context.size;",
        "let initial: u32 = context.size; let size: u32 = initial;") + driver, 42),
])
refusals.extend([
    ("one-past-end", context + lookup.replace("requires index <", "requires index <=") + driver, 2),
    ("different-distance", context + lookup.replace("index + 1", "index + 2") + driver, 2),
    ("reversed-subtraction", context + lookup.replace("context.size - distance", "distance - context.size") + driver, 2),
    ("changed-field", product(main.replace("checked(@p", "checked(@mutable p") +
        """machine checked(p:@mutable |api|::Packet,i:u32)->u8 {
            let length:u32=p.length; p.length=0;
            transition i<length {true->|api|::select(@p,i),_->7}
        }""", select), 2),
    ("changed-index", context + """
        machine main()->u8 {let mutable ctx:Context; ctx.size=5; read(@ctx,0)}
        machine read(ctx:@Context,mutable index:u32)->u8 requires index<128 {
            let distance:u32=index+1;
            index=0;
            transition index<ctx.size {
                true->match ctx.size-distance==0 {true->42,_->7}, _->7
            }
        }""", 2),
    ("snapshot-from-other-record", product(
        """machine main()->u8 {
            let mutable empty:|api|::Packet; let mutable full:|api|::Packet;
            full.length=2; checked(@empty,@full,1)
        }
        machine checked(p:@|api|::Packet,q:@|api|::Packet,i:u32)->u8 {
            let length:u32=q.length;
            transition i<length {true->|api|::select(p,i),_->7}
        }""", select), 2),
])

if __name__ == "__main__":
    run_cases(__doc__, programs, refusals)
