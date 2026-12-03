"""Execute named sum matches through the bootstrap and reject invalid case or binding identities."""
from compiler_cases import run_cases


CARRIER = "data Choice [copy] {case Empty;case Item(code:u8,tag:u8);}"
ITEM = "Choice::Item {code:42,tag:7}"
ARMS = "Choice::Item { code as answer, tag as _ } -> answer, Choice::Empty -> 9"


def select(arms=ARMS, actual=ITEM):
    return CARRIER + f"""
        machine select(input:Choice)->u8 {{ match input {{ {arms} }} }}
        machine main()->u8 {{select({actual})}}"""


def counted(actual, check):
    return CARRIER + f"""
        data Counter {{reads:u8;first:bool;second:bool;}}
        machine get(state:@mutable Counter)->Choice {{state.reads=match state.reads==0 {{true->1,_->2}}; {actual}}}
        machine take(state:@mutable Counter, x:u8)->u8 {{state.first=true;x}}
        machine miss(state:@mutable Counter)->u8 {{state.second=true;9}}
        machine main()->u8 {{
            let mutable count:Counter;
            let answer:u8=match get(@mutable count) {{
                Choice::Item {{code,tag as _}}->take(@mutable count,code),
                Choice::Empty->miss(@mutable count)
            }};
            match {check} && count.reads==1 {{true->42,_->7}}
        }}"""


def imports(pattern):
    return (f"""use part1.omg as owner;use part2.omg as other;
        machine project(value:|owner|::Choice)->u8 {{match value {{
            {pattern}::Item {{code as answer,tag as _}}->answer, |owner|::Choice::Empty->9,
        }}}}
        machine main()->u8 {{project(|owner|::Choice::Item {{code:42,tag:7}})}}""",
        "public " + CARRIER, "public " + CARRIER)


def nested(inner):
    return CARRIER + f"""
        machine select(left:Choice,right:Choice)->u8 {{
            match left {{Choice::Item {{code as outer,tag as _}} -> match right {{
                Choice::Item {{code as inner,tag as _}} -> match outer==42 {{true->inner,_->1}},
                Choice::Empty -> outer
            }},Choice::Empty->9}}
        }}
        machine main()->u8 {{select({ITEM},{inner})}}"""


PROGRAMS = (
    ("captured", select(), 42),
    ("empty", select(actual="Choice::Empty"), 9),
    ("trailing-comma", select(ARMS+","), 42),
    ("fallback", select("Choice::Empty->9,_->42"), 42),
    ("source-order", select("Choice::Item {..}->7,Choice::Item {..}->1,Choice::Empty->9"), 7),
    ("nested-scope", nested("Choice::Item {code:7,tag:1}"), 7),
    ("inner-uses-outer", nested("Choice::Empty"), 42),
    ("file-identity", imports("|owner|::Choice"), 42),
    ("statement-initializer", counted(ITEM, "answer==42 && count.first && !count.second"), 42),
    ("only-selected-effect", counted("Choice::Empty", "answer==9 && count.second && !count.first"), 42),
)

REFUSALS = (
    ("missing-case", select("Choice::Item {..}->42"), 1),
    ("duplicate-no-coverage", select("Choice::Item {..}->42,Choice::Item {..}->7"), 1),
    ("wrong-owner", imports("|other|::Choice"), 1),
    ("unknown-case", select(ARMS.replace("::Empty","::Gone")), 1),
    ("unknown-field", select(ARMS.replace("tag as _","absent as _")), 1),
    ("unaccounted-field", select(ARMS.replace(", tag as _","")), 1),
    ("duplicate-name", select(ARMS.replace("tag as _","tag as answer")), 1),
    ("parameter-shadow", select(ARMS.replace("answer","input")), 1),
    ("use-after-arm", select(ARMS.replace("Empty -> 9","Empty -> answer")), 1),
    ("unselected-wrong-type", select(ARMS.replace("Empty -> 9","Empty -> false")), 1),
    ("affine-subject", select().replace(" [copy]", ""), 2),
)
if __name__ == "__main__":
    run_cases(__doc__, PROGRAMS, REFUSALS)
