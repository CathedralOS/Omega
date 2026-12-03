"""Check that each boundary operation binds the lifetimes in its own signature."""
from compiler_cases import run_cases


def service(operations):
    return f"public boundary trait Input {{{operations}}} machine main()->u8{{42}}"


SCOPED = "machine view<'a>(value:@'a u32)->@'a u32 reaches none;"
FIRST = "machine first<'a>(value:@'a u32)->u32 reaches none;"

# Well-scoped generic operations reach the compiler's native-operation coverage
# limit. Invalid binders and unbound uses must instead get source rejections.
REFUSALS = (
    ("scoped", service(SCOPED), 2),
    ("independent-binders", service(FIRST + SCOPED), 2),
    ("duplicate-binder", service(SCOPED.replace("<'a>", "<'a,'a>")), 1),
    ("second-binder-list", service(SCOPED.replace("<'a>", "<'a><'b>")), 1),
    ("unbound-result", service(SCOPED.replace("->@'a", "->@'b")), 1),
    ("unbound-parameter", service("machine first(value:@'a u32)->u32 reaches none;"), 1),
    ("sibling-binder", service(FIRST + "machine second(value:@'a u32)->u32 reaches none;"), 1),
)


if __name__ == "__main__":
    run_cases(__doc__, (), REFUSALS)
