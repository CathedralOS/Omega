"""Run checked short-circuit reads and reject facts after the selected operand."""
from compiler_cases import run_cases


def short(guard, call="2"):
    return f"""data Table {{ cells:[u8;3]; }}
        machine found(table:@Table,i:u32)->bool {{ {guard} }}
        machine main()->u8 {{
            let mutable table:Table;
            table.cells[2]=42;
            match found(@table,{call}) {{true->42,_->7}}
        }}"""


PROGRAMS = (
    ("and-index", short("i<3 && table.cells[i]==42"), 42),
    ("immutable-index-after-call", """data Table {cells:[u8;3];}
        machine mark(table:@mutable Table)->u8 {table.cells[2]=42;42}
        machine found(table:@mutable Table,i:u32)->bool {
            i<3 && mark(table)==table.cells[i]
        }
        machine main()->u8 {
            let mutable table:Table;
            match found(@mutable table,2) {true->42,_->7}
        }""", 42),
    ("or-index", short("i>=3 || table.cells[i]==42"), 42),
    ("skipped-or-index", short("i>=3 || table.cells[i]==42","3"), 42),
    ("nested-arm-and-operand", """data Table {cells:[u8;3];}
        machine both(table:@Table,i:u32,j:u32)->bool {
            match i<3 {true->j<3 && table.cells[i]==table.cells[j],_->false}
        }
        machine main()->u8 {
            let mutable table:Table;
            match both(@table,0,2) {true->42,_->7}
        }""", 42),
)
REFUSALS = (
    ("wrong-and-edge", short("i>=3 && table.cells[i]==42"), 2),
    ("wrong-or-edge", short("i<3 || table.cells[i]==42"), 2),
    ("right-fact-escaped", short("let seen:bool=i<3 && table.cells[i]==42; table.cells[i]==42"), 2),
    ("mutated-in-right", """data Cursor {index:u32; cells:[u8;3];}
        machine change(cursor:@mutable Cursor)->u8 {cursor.index=3;0}
        machine found(cursor:@mutable Cursor)->bool {
            cursor.index<3 && change(cursor)==cursor.cells[cursor.index]
        }
        machine main()->u8 {42}""", 2),
)


if __name__ == "__main__":
    run_cases(__doc__, PROGRAMS, REFUSALS)
