"""Check named regions on machine signatures and keep returned slices tied to their backing."""
from compiler_cases import run_cases
from returned_views import application, words, write


PICK = "machine pick<'left,'right>(left:@'left [u8],right:@'right [u8])->@'right [u8]{right}"
LABEL = """machine label<'name>(scratch:@[u8])->@'name [u8]{"*"}"""
PICK_ARRAY = ("machine pick<'left,'right>(left:@'left [u8;2],right:@'right [u8;2])"
              "->@'right [u8]{right as @[u8]}")
OTHER = "let mutable other:[u8;2]=[7,8];"
CHILD = ("machine f<'s>(arg:@'s [u8])->@'s [u8]{transition true{true->g(arg)} "
         "machine g(x:@'s [u8])->@'s [u8]{x}}")

PROGRAMS = (
    ("choose-second", application('first(pick("a","*"))', PICK), 42),
    ("result-image", application('first(label("x"))', LABEL), 42),
    ("exact-backing", application(words + OTHER + "change(pick(@other,@words),@mutable other)", PICK_ARRAY + write), 42),
    ("no-result-borrow", """machine n<'a>(s:@'a [u8])->u8{42} machine main()->u8{n("x")}""", 42),
    ("nested-binder", application('first(f("*"))', CHILD), 42),
)
REFUSALS = (
    ("wrong-input", application('first(pick("*","b"))', PICK.replace("{right}", "{left}")), 1),
    ("false-image", application('first(label("x"))', LABEL.replace('{"*"}', "{scratch}")), 1),
    ("borrow-conflict", application(words + OTHER + "change(pick(@other,@words),@mutable words)", PICK_ARRAY + write), 1),
    ("unbound-parameter", application('first(pick("*","b"))', PICK.replace("right:@'right", "right:@'bad")), 1),
    ("unbound-result", application('first(pick("*","b"))', PICK.replace("->@'right", "->@'bad")), 1),
    ("duplicate-binder", application("42", PICK.replace("'left,'right", "'left,'left")), 1),
    ("two-inputs-one-region", application('first(pick("*","b"))',
        PICK.replace("right:@'right", "right:@'left").replace("->@'right", "->@'left")), 2),
    ("type-specialization", application("42", "machine gen<'a,T>(s:@'a [u8])->u8{42}"), 2),
)

if __name__ == "__main__":
    run_cases(__doc__, PROGRAMS, REFUSALS)
