"""Check literal ceilings on exact unsigned terms and their substituted call arguments."""
from compiler_cases import run_cases


def application(term="a+b+c", guard=None, limit=64, operator="<", arguments="a,b,c"):
    guard = guard or f"{term} < 64"
    return f"""
    machine checked(a:u32,b:u32,c:u32)->u8 requires {term} {operator} {limit} {{42}}
    machine route(a:u32,b:u32,c:u32)->u8 requires a<=16,b<=16,c<=16 {{
        transition {guard} {{true -> forward(a,b,c), _ -> 7}}
        machine forward(a:u32,b:u32,c:u32)->u8 requires {term} < 64 {{
            checked({arguments})
        }}
    }}
    machine main()->u8 {{route(2,3,4)}}
    """


THREE = application()
PRODUCT = application("a*b+c")
GROUND = "machine bound(a:u32,b:u32,c:u32)->u8 requires a+b+c<65 {42} machine main()->u8{bound(32,16,16)}"
CALLER = """
    use part1.omg as checks;
    machine route(a:u32,b:u32,c:u32)->u8 requires a<=16,b<=16,c<=16 {
        transition a+b+c < 64 {true -> |checks|::bound(a,b,c), _ -> 7}
    }
    machine main()->u8 {route(1,2,3)}
"""
BOUND = "public machine bound(a:u32,b:u32,c:u32)->u8 requires a+b+c <= 63 {42}"

PROGRAMS = (
    ("cross-file-ceiling", (CALLER, BOUND), 42),
    ("three-formals", THREE, 42),
    ("product-and-sum", PRODUCT, 42),
    ("same-or-weaker", application(limit=63, operator="<="), 42),
    ("reversed-guard", application(guard="64 > a+b+c"), 42),
    ("weaker-bound", application(limit=100, operator="<="), 42),
    ("constant-grounded", GROUND, 42),
    ("guard-false", application("a*b+c").replace("route(2,3,4)", "route(8,8,4)"), 7),
)
REFUSALS = (
    ("cross-file-wrong-cell", (CALLER.replace("bound(a,b,c)", "bound(a,b,b)"), BOUND), 2),
    ("wrong-cell", application(arguments="a,b,b"), 2),
    ("wrong-operation", application(guard="a*b+c < 64"), 2),
    ("strict-at-end", application(guard="a+b+c <= 64"), 2),
    ("incorrect-ground", GROUND.replace("bound(32,16,16)", "bound(33,16,16)"), 2),
    ("overflow-ground", GROUND.replace("bound(32,16,16)", "bound(4294967295u32,1,0)"), 2),
    ("stale-cell", THREE.replace("machine forward(a:u32", "machine forward(mutable a:u32").replace("checked(a,b,c)", "a=100;checked(a,b,c)"), 2),
    ("wrapping-guard", application(guard="(a +% b)+c < 64"), 2),
)


if __name__ == "__main__":
    run_cases(__doc__, PROGRAMS, REFUSALS)
