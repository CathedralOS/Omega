"""Check which arrival facts survive a call in another argument."""
from compiler_cases import run_cases


def program(requirement, arguments, precondition="", prepare=""):
    return f"""data Cell {{index:u32;}}
        machine change(cell:@mutable Cell)->u32 {{cell.index=9;42}}
        machine take(i:u32,j:u32,result:u32)->u32 requires {requirement} {{result}}
        machine relay(cell:@mutable Cell,x:u32,y:u32)->u32 {precondition} {{
            {prepare}
            take({arguments})
        }}
        machine main()->u8 {{
            let mutable cell:Cell;
            match relay(@mutable cell,1,2)==42 && cell.index==9 {{true->42,_->7}}
        }}"""


PROGRAMS = [
    ("immutable-interval", program("i<4","x,y,change(cell)","requires x<4"), 42),
    ("literal-interval", program("i<4","1,y,change(cell)"), 42),
    ("immutable-order", program("i<j","x,y,change(cell)","requires x<y"), 42),
    ("immutable-sum", program("i+j<=4","x,y,change(cell)","requires x+y<=4"), 42),
]
REFUSALS = [
    ("unproved-interval", program("i<4","x,y,change(cell)"), 2),
    ("mutable-interval", program("j<4","change(cell),cell.index,0","requires cell.index<4"), 2),
    ("mutable-order", program("i<j","cell.index,y,change(cell)"), 2),
    ("mutable-sum", program("i+j<=4","x,cell.index,change(cell)"), 2),
]


if __name__ == "__main__":
    run_cases(__doc__, PROGRAMS, REFUSALS)
