"""Prove and enforce exact unsigned sum bounds at their callers."""
from compiler_cases import run_cases


def add(body, requires="a+b<=42", ty="u32"):
    return f"machine add(a:{ty},b:{ty})->{ty} requires {requires} {{{body}}} "


def caller(actual="30,12", result="42u32"):
    return f"machine main()->u8 {{match add({actual})=={result} {{true->42,_->7}}}}"


def gate(guard="a+b<=42", actual="a,b", a="30", b="12", checked=True):
    pre = "requires a<=100,b<=100" if checked else ""
    return (add("a+b") + f"machine limited(a:u32,b:u32)->u32 {pre} "
            f"{{transition {guard} {{true->add({actual}),_->0}}}} "
            f"machine main()->u8{{match limited({a},{b})==42u32 {{true->42,_->7}}}}")


def offset_arrival(expression, precondition, target):
    return f"""machine accept(value:u32)->u32 requires {target} {{value}}
        machine offset(index:u32)->u32 requires {precondition} {{
            let shifted:u32={expression};
            accept(shifted)
        }}
        machine main()->u8 {{match offset(39)==42 {{true->42,_->7}}}}"""


PROGRAMS = (
    ("literal-offset-floor", offset_arrival("index+3", "index<100", "value>=1"), 42),
    ("literal-left-floor", offset_arrival("3+index", "index<100", "value>=3"), 42),
    ("offset-translates-range", offset_arrival("index+3", "index>=39,index<100", "value>=42,value<=102"), 42),
    ("literal-boundary", add("a+b") + caller(), 42),
    ("strict-boundary", add("a+b", "a+b<43") + caller(), 42),
    ("guarded-call", gate(), 42),
    ("permuted-arrival", gate(actual="b,a"), 42),
    ("forward-contract", add("a+b") + "machine relay(a:u32,b:u32)->u32 requires b+a<=42 {add(a,b)} "
     "machine main()->u8{match relay(19,23)==42u32 {true->42,_->7}}", 42),
    ("smaller-arrival", add("a+b") + "machine relay(a:u32,b:u32,i:u32)->u32 requires a+b<=42,i<=b {add(a,i)} "
     "machine main()->u8{match relay(30,12,5)==35u32 {true->42,_->7}}", 42),
    ("match-before-store", """data Cell { value:u32; }
        machine change(cell:@mutable Cell)->u32 { cell.value=1; 1 }
        machine set(cell:@mutable Cell,a:u32,b:u32)->u32 requires a+b<=42 {
            let old:u32=cell.value;
            let changed:u32=change(cell);
            match cell.value>old {true->{cell.value=a+b;},_->{}};
            cell.value
        }
        machine main()->u8 {
            let mutable cell:Cell;
            let first:u32=set(@mutable cell,30,12);
            let second:u32=set(@mutable cell,30,12);
            match first==42 && second==1 {true->42,_->7}
        }""", 42),
    ("u64-sum", add("a+b", ty="u64") + caller(result="42u64"), 42),
)
REFUSALS = (
    ("offset-insufficient-floor", offset_arrival("index+3", "index<100", "value>=4"), 2),
    ("offset-excessive-ceiling", offset_arrival("index+3", "index<100", "value<=100"), 2),
    ("offset-lacks-overflow-proof", offset_arrival("index+3", "index>=1", "value>=1"), 2),
    ("one-past", add("a+b") + caller("31,12"), 2),
    ("strict-one-past", add("a+b","a+b<42") + caller(),2),
    ("weaker-guard", gate("a+b<=43"), 2),
    ("different-operands", gate(actual="a,a"), 2),
    ("unchecked-guard-add", gate(checked=False), 2),
    ("rewritten-left", add("a+b") + "machine relay(mutable a:u32,b:u32)->u32 requires a+b<=42 {a=100;add(a,b)} "
     "machine main()->u8{42}", 2),
    ("rewritten-upper", add("a+b") + "machine relay(a:u32,mutable b:u32,i:u32)->u32 requires a+b<=42,i<=b "
     "{b=100;add(a,i)} machine main()->u8{42}", 2),
    ("excessive-u64-literal", add("a+b", ty="u64") + caller("4294967308u64,30u64", "42u64"), 2),
    ("no-order-on-substitution", add("a+b") + "machine relay(a:u32,b:u32,i:u32)->u32 requires a+b<=42 {add(a,i)} "
     "machine main()->u8{42}", 2),
)

if __name__ == "__main__":
    run_cases(__doc__, PROGRAMS, REFUSALS)
