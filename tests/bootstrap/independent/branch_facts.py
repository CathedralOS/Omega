"""Execute checked branch arithmetic and the production universe-level walk on Alpha."""
from compiler_cases import ROOT, run_cases


def level_walk():
    source = (ROOT / "source/subsystems/compiler/math-kernel/levels.omg").read_text()
    return source[:source.index("machine norm_upsert(")] + """
        machine main()->u8 terminates? {
            let mutable arena:LevelArena;
            let a:u16=level_const(@mutable arena,3);
            let b:u16=level_const(@mutable arena,7);
            let folded:u16=level_max(@mutable arena,a,b);
            let p:u16=level_param(@mutable arena,9);
            let same:u16=level_max(@mutable arena,p,p);
            let s:LevelRes=level_succ(@mutable arena,p);
            let pair:u16=level_max(@mutable arena,b,s.handle);
            let cached:u16=level_max(@mutable arena,b,s.handle);
            let extreme:u16=level_param(@mutable arena,4294967295);
            let count:u32=level_param_arity(@arena,pair);
            let saturated:u32=level_param_arity(@arena,extreme);
            let unknown:u8=level_check(@arena,9,pair);
            let known:u8=level_check(@arena,10,pair);
            match a!=b && folded==b && same==p && s.err==ERR_OK && pair==cached
                && arena.tag[4]==LVL_MAX && arena.left[4]==b && arena.right[4]==s.handle
                && count==10u32 && saturated==4294967295u32 &&
                unknown==ERR_UNBOUND_LEVEL_PARAM && known==ERR_OK {true->42,_->7}
        }"""


def guarded(body, value, expected):
    return f"""machine operate(n:u32)->u32 {{{body}}}
        machine main()->u8 {{match operate({value})=={expected}u32 {{true->42,_->7}}}}"""


def shifted_record(keyword="transition", actual="idx+amount"):
    return f'''data Res [copy] {{handle:u32;}}
    data State {{seen:u32;}}
    machine record(state:@mutable State, n:u32)->u32 {{state.seen=n;n}}
    machine shift(state:@mutable State,idx:u32,amount:u32)->Res {{
        {keyword} idx <= 4294967295 - amount {{
            true -> Res{{handle:record(state,{actual})}},
            _ -> Res{{handle:0}}
        }}
    }}
    machine main()->u8 {{
        let mutable state:State;
        let value:Res=shift(@mutable state,39,3);
        match value.handle==42 && state.seen==42 {{true->42,_->7}}
    }}'''


def range_use(guard,subject):
    return f'''data Cell {{index:u32;}}
        machine bump(cell:@mutable Cell)->u32 {{cell.index=3;42}}
        machine bounded(value:u32,i:u32)->u32 requires i<3 {{value}}
        machine run(cell:@mutable Cell,i:u32)->u32 {{
            transition {guard} {{true->bounded(bump(cell),{subject}),_->0}}
        }}
        machine main()->u8 {{let mutable cell:Cell;match run(@mutable cell,2)==42 && cell.index==3 {{true->42,_->7}}}}'''


PROGRAMS = (
    ("transition-nested-record-call", shifted_record(), 42),
    ("match-nested-record-call", shifted_record("match"), 42),
    ("earlier-call-preserves-immutable-index", range_use("i<3", "i"), 42),
    ("production-universe-walk", level_walk(), 42),
    ("selected-match", guarded("match n<4294967295 {true->n+1,_->0}", 4294967294, 4294967295), 42),
    ("fallback-match", guarded("match n<1 {true->0,_->n-1}", 43, 42), 42),
    ("terminal-value", guarded("transition n>0 {true->n-1,_->0}", 43, 42), 42),
    ("predicate-arguments", guarded("""transition {n>0 && n<=64 -> next(n-1), _->0}
        machine next(n:u32)->u32 requires n<64 {n}""", 43, 42), 42),
    ("match-index", """machine at(n:u64)->u8 {let mutable buf:[u8;2];buf[1]=42;
        match n<2 {true->buf[n],_->0}} machine main()->u8 {at(1)}""", 42),
)
REFUSALS = (
    ("different-summand", shifted_record(actual="idx+idx"), 2),
    ("field-mutated-before-bounded-call", range_use("cell.index<3", "cell.index"), 2),
    ("wrong-match-arm", guarded("match n>0 {true->0,_->n-1}", 0, 0), 2),
    ("false-fact-escapes", guarded("let unused:u32=match n>0 {true->n-1,_->0};n-1", 0, 0), 2),
    ("different-place", """machine run(a:u32,b:u32)->u32 {match a>0 {true->b-1,_->0}}
        machine main()->u8 {42}""", 2),
    ("insufficient-transferred-bound", guarded("""transition n>0 && n<=65 {true->next(n-1),_->0}
        machine next(n:u32)->u32 requires n<64 {n}""", 43, 42), 2),
    ("effectful-condition", """data Cell {n:u32;}
        machine clear(c:@mutable Cell)->bool {c.n=0;true}
        machine run(c:@mutable Cell)->u32 {match c.n>0 && clear(c) {true->c.n-1,_->0}}
        machine main()->u8 {42}""", 2),
    ("earlier-argument-writes", """data Cell {n:u32;}
        machine clear(c:@mutable Cell)->u32 {c.n=0;0}
        machine run(c:@mutable Cell)->u32 {transition c.n>0 {true->take(clear(c),c.n-1),_->0}
            machine take(a:u32,b:u32)->u32 {b}}
        machine main()->u8 {42}""", 2),
    ("wildcard-index", """machine at(n:u64)->u8 {let mutable buf:[u8;2];
        match n<2 {true->0,_->buf[n]}} machine main()->u8 {42}""", 2),
)


if __name__ == "__main__":
    run_cases(__doc__, PROGRAMS, REFUSALS)
