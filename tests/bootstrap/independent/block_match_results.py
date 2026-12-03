"""Check the result of each arm when a Boolean block match returns from a state."""
from compiler_cases import run_cases


def selected(test):
    return f"""data Log {{value:u8;}}
        machine record(log:@mutable Log) {{log.value=41;}}
        machine check(log:@mutable Log,ok:bool)->bool {{
            match ok {{true->true,_->{{
                record(log);
                false
            }}}}
        }}
        machine main()->u8 {{
            let mutable log:Log;
            let okay:bool=check(@mutable log,{test});
            match (okay && log.value==0) || (!okay && log.value==41) {{true->42,_->7}}
        }}"""


PROGRAMS = [
    ("cli-success", selected("true"), 42),
    ("cli-failure", selected("false"), 42),
    ("two-blocks", """machine pick(ok:bool)->u8 ensures result<=42 {
        match ok {true->{let left:u8=7;left},_->{let right:u8=42;right}}
    } machine main()->u8 {pick(false)}""", 42),
    ("before-nested-state", """machine main()->u8 {
        match false {true->{let result:u8=0;result},_->next()}
        machine next()->u8 {42}
    }""", 42),
    ("nested-statement", """machine pick(ok:bool)->u8 {
        let mutable value:u8;
        match ok {true->{match ok {true->{value=42;},_->{}}; value},_->0}
    } machine main()->u8 {pick(true)}""", 42),
]
REFUSALS = [
    ("missing-result", "machine main()->u8 {match true {true->{},_->42}}", 1),
    ("other-arm-breaks-contract", """machine main()->u8 ensures result<=42 {
        match true {true->{42},_->{43}}
    }""", 1),
    ("local-scope-ended", """machine main()->u8 {
        match false {true->{let answer:u8=42;answer},_->{answer}}
    }""", 1),
]


if __name__ == "__main__":
    run_cases(__doc__, PROGRAMS, REFUSALS)
