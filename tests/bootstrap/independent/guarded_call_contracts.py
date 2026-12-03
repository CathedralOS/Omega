"""Build and execute calls whose preconditions follow from the selected match arm."""
from compiler_cases import run_cases


def comparison(condition, call="small(x,y)", values="4,8", setup="", parameters="x:u32,y:u32"):
    return f"""machine small(x:u32,y:u32)->u8 requires x<=32,y<=32 {{42}}
        machine test({parameters})->u8 {{
            {setup}
            match {condition} {{true->{call},_->7}}
        }}
        machine main()->u8 {{test({values})}}"""


def callback(body, values):
    return f"""machine peek(n:u32)->u8 requires n<3 {{42}}
        machine test(n:u32)->u8 {{{body}}}
        machine main()->u8 {{test({values})}}"""


PROGRAMS = (
    ("direct", comparison("x<=32 && y<=32"), 42),
    ("saved", comparison("ok", setup="let ok:bool=x<=32 && y<=32;"), 42),
    ("copied", comparison("copy", setup="let ok:bool=x<=32 && y<=32; let copy:bool=ok;"), 42),
    ("unselected", comparison("ok", values="40,8", setup="let ok:bool=x<=32 && y<=32;"), 7),
    ("fallback", callback("match n>=3 {true->7,_->peek(n)}", "1"), 42),
    ("short-circuit", """machine safe(n:u32)->bool requires n<4 {true}
        machine test(n:u32)->u8 {match n<4 && safe(n) {true->42,_->7}}
        machine main()->u8 {test(3)}""", 42),
    ("sibling-effects", """data Counter {value:u32;}
        machine tick(c:@mutable Counter)->u8 {c.value=1; 7}
        machine safe(n:u32, stamp:u8)->u8 requires n<=32 {stamp}
        machine compare(n:u32, c:@mutable Counter)->u8 {
            let allowed:bool=n<=32;
            match allowed {true->safe(n,tick(c)),_->0}
        }
        machine main()->u8 {let mutable c:Counter; compare(3,@mutable c)}""", 7),
)

REFUSALS = (
    ("swapped-branch", callback("match n>=3 {true->peek(n),_->7}", "1"), 2),
    ("wrong-operand", comparison("x<=32 && y<=33"), 2),
    ("disjunction", comparison("x<=32 || y<=32"), 2),
    ("changed-input", comparison("ok", setup="let ok:bool=x<=32 && y<=32; x=100;", parameters="mutable x:u32,y:u32"), 2),
    ("changed-boolean", comparison("ok", setup="let mutable ok:bool=x<=32 && y<=32; ok=true;"), 2),
    ("borrowed-source", """data Box {n:u32;}
        machine small(n:u32)->u8 requires n<=32 {42}
        machine test(cell:@mutable Box)->u8 {let ok:bool=cell.n<=32;cell.n=100;
            match ok {true->small(cell.n),_->7}}
        machine main()->u8 {let mutable cell:Box; test(@mutable cell)}""", 2),
    ("outside-arm", callback("let value:u8=match n<3 {true->peek(n),_->7}; peek(n)", "1"), 2),
)

if __name__ == "__main__":
    run_cases(__doc__, PROGRAMS, REFUSALS)
