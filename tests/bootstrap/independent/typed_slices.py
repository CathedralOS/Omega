"""Check typed shared slice elements, lengths and reborrows on the audited Alpha seed."""
from compiler_cases import ROOT, run_cases


def kernel_lookup():
    source = (ROOT / "source/subsystems/compiler/math-kernel/levels.omg").read_text()
    constants = [line for line in source.splitlines() if line.startswith((
        "public const ERR_OK:", "public const ERR_UNBOUND_LEVEL_PARAM:"))]
    start = source.index("public data LevelRes")
    result = source[start:source.index("}", start) + 1]
    start = source.index("    machine lookup_param(")
    states = source[start:source.index("    machine run_worklist(", start)]
    return "\n".join(constants) + "\n" + result + """
        machine lookup(index:u32,args:@[u16])->LevelRes terminates? {
            transition { _ -> lookup_param(index,args) }
        """ + states + """}
        machine main()->u8 {
            let mutable args:[u16;3]; args[1]=513;
            let found:LevelRes=lookup(1,@args[..]);
            let absent:LevelRes=lookup(3,@args[..]);
            match found.handle==513u16 && found.err==ERR_OK && absent.err==ERR_UNBOUND_LEVEL_PARAM {
                true->42, _->7
            }
        }"""


def slice_read(element, value, selection="1..3", index=0):
    return f"""machine read(view:@[{element}], index:u64)->{element}
            requires index < view.length {{view[index]}}
        machine main()->u8 {{
            let mutable values:[{element};3]; values[1]={value};
            match read(@values[{selection}],{index})=={value} {{true->42,_->7}}
        }}"""


SUBRANGE = """machine head(part:@[u16])->u16 {
        transition part.length>0 {true->read(part),_->0}
        machine read(part:@[u16])->u16 requires part.length>0 {part[0]}
    }
    machine cut(source:@[u16],lo:u64,hi:u64)->u16
        requires lo<=hi && hi<=source.length { head(@source[lo..hi]) }
    machine main()->u8 {
        let mutable values:[u16;3]; values[0]=8; values[1]=513; values[2]=7;
        match cut(@values[..],1,2)==513u16 {true->42,_->7}
    }"""

PROGRAMS = (
    ("kernel-parameter-lookup", kernel_lookup(), 42),
    ("imported-element-type", (
        "use part1.omg; machine main()->u8 {let mutable ids:[u16;2]; ids[1]=513; "
        "match |part1|::last(@ids[..])==513u16 {true->42,_->7}}",
        "public machine last(items:@[u16])->u16 requires items.length>1 {items[1]}",
    ), 42),
    ("wide-fixed-range", slice_read("u16", "513u16"), 42),
    ("wide-index", slice_read("u32", "65793u32", "..", 1), 42),
    ("odd-width-elements", slice_read("u13", "4097u13"), 42),
    ("boolean-elements", """machine at(a:@[bool])->bool requires a.length>0 {a[0]}
        machine main()->u8 {let mutable values:[bool;2];values[1]=true;
            match at(@values[1..]) {true->42,_->7}}""", 42),
    ("dynamic-reborrow", SUBRANGE, 42),
    ("empty-wide-slice", """machine empty(a:@[u16])->bool {a.length==0}
        machine main()->u8 {let mutable values:[u16;3];
            match empty(@values[3..]) {true->42,_->7}}""", 42),
)
REFUSALS = (
    ("guard-on-different-index", kernel_lookup().replace("ret_arg(args, pu)", "ret_arg(args, 99)"), 2),
    ("guard-on-different-slice", """machine at(items:@[u16],index:u64)->u16
        requires index < items.length {items[index]}
        machine select(left:@[u16],right:@[u16],p:u32)->u16 {
            let index:u64=p as u64;
            transition index < left.length {true -> at(right,index), _ -> 0}
        } machine main()->u8 {42}""", 2),
    ("unproved-index", slice_read("u16", "513u16").replace("requires index < view.length", ""), 2),
    ("past-element-length", slice_read("u16", "513u16", "..", 3), 2),
    ("wrong-backing-element", slice_read("u16", "513u16").replace("values:[u16;3]", "values:[u32;3]").replace("values[1]=513u16", "values[1]=513u32"), 2),
    ("literal-is-bytes", """machine width(a:@[u16])->u8 {42}
        machine main()->u8 {width("ab")}""", 2),
    ("wrong-reborrow-element", SUBRANGE.replace("machine head(part:@[u16])", "machine head(part:@[u8])"), 2),
    ("shared-cannot-write", """machine write(a:@[u16])->u16 requires a.length>0 {a[0]=513; a[0]}
        machine main()->u8 {42}""", 1),
)


if __name__ == "__main__":
    run_cases(__doc__, PROGRAMS, REFUSALS)
