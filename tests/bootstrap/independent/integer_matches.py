"""Check integer dispatch and run the math kernel's term tag dispatch on Alpha."""
from pathlib import Path

from compiler_cases import run_cases


KERNEL = Path(__file__).resolve().parents[3] / "source/subsystems/compiler/math-kernel"


def kernel_dispatch(file, machine):
    source = (KERNEL / file).read_text()
    start = source.index(machine)
    return source[start:source.index("\n}", start) + 2]


def value_match(subject, arms):
    return f"machine main()->u8 {{match {subject} {{{arms}}}}}"


TERM = kernel_dispatch("term.omg", "public machine term_subterm_count(")
FOCUS = kernel_dispatch("whnf.omg", "machine whnf_focus_slot(")
PROGRAMS = (
    ("kernel-tag-dispatch", TERM + FOCUS + """
        machine main()->u8 terminates? {
            match term_subterm_count(3)==2u32 && term_subterm_count(13)==4u32 &&
                term_subterm_count(24)==3u32 && term_subterm_count(255)==0u32 &&
                whnf_focus_slot(5)==0u8 && whnf_focus_slot(13)==3u8 && whnf_focus_slot(0)==255u8
                {true->42,_->7}
        }""", 42),
    ("first-identical-pattern", value_match("7u8", "7->42,7->3,_->4"), 42),
    ("max-word", value_match("18446744073709551615u64", "0->1,18446744073709551615->42,_->3"), 42),
    ("wide", """machine select(key:u64)->u8 {match key {0->7,4294967296->42,_->1}}
        machine main()->u8 {select(4294967296)}""", 42),
    ("nested", """machine select(key:u8)->u8 {
        match key {1->match key {2->7,_->41},2->42,_->7}}
        machine main()->u8 {match select(1)==41u8 {true->select(2),_->7}}""", 42),
    ("subject-once", """data Cell {value:u8;}
        machine take(cell:@mutable Cell)->u8 {
            let initial:u8=cell.value; cell.value=99; initial
        }
        machine main()->u8 {
            let mutable cell:Cell;cell.value=2;
            let selected:u8=match take(@mutable cell) {1->7,2->42,99->8,_->1};
            match cell.value==99 {true->selected,_->3}
        }""", 42),
)
REFUSALS = (
    ("out-of-range-pattern", """machine pick(key:u8)->u8 {match key {1->42,256->3,_->2}}
        machine main()->u8 {pick(1)}""", 1),
    ("unreachable-bad-arm", """machine pick(key:u8)->u8 {match key {1->42,2->true,_->3}}
        machine main()->u8 {pick(1)}""", 1),
    ("boolean-subject", value_match("true", "1->42,_->3"), 1),
    ("missing-fallback", value_match("7u8", "7->42"), 2),
    ("after-fallback", value_match("7u8", "7->42,_->3,2->4"), 2),
)


def dispatch(form, carrier, arms, argument):
    return (f"machine choose(code:{carrier})->u8 {{{form} code {{{arms}}}}} "
            f"machine main()->u8 {{choose({argument})}}")


for form in ("transition", "match"):
    for name, carrier, arms, argument in (
        ("second-negative", "i32", "-4->8,-11->42,_->7", "-11"),
        ("minimum-i32", "i32", "-2_147_483_648->42,_->7", "-2147483648"),
        ("fallback", "i32", "-4->7,_->42", "10"),
        ("hex-with-comment", "i32", "- /* gap */ 0x10->42,_->7", "-16"),
        ("unsigned-zero", "u8", "-0->42,0->7,_->1", "0"),
        ("wide-transition-word", "u64", "0->7,4294967296->42,_->8", "4294967296"),
    ):
        PROGRAMS += ((f"{form}-{name}", dispatch(form, carrier, arms, argument), 42),)
    for name, carrier, arms in (
        ("below-minimum", "i32", "-2147483649->42,_->7"),
        ("negative-unsigned", "u8", "-1->42,_->7"),
        ("negative-boolean", "bool", "-1->42,_->7"),
    ):
        argument = "true" if carrier == "bool" else "0"
        REFUSALS += ((f"{form}-{name}", dispatch(form, carrier, arms, argument), 1),)


if __name__ == "__main__":
    run_cases(__doc__, PROGRAMS, REFUSALS)
