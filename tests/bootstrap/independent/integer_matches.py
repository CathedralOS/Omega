"""Check integer match patterns and run the math kernel's term tag dispatch on Alpha."""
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


if __name__ == "__main__":
    run_cases(__doc__, PROGRAMS, REFUSALS)
