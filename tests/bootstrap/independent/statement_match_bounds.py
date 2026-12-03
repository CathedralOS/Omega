"""Use immutable integer bounds only within the selected statement match arm."""
from compiler_cases import run_cases


def read(body, args="2,1"):
    return f"""data Table {{cells:[u8;3];index:u32;}}
        machine set(table:@mutable Table,i:u32,j:u32)->u8 {{
            let mutable result:u8=7;
            {body}
            result
        }}
        machine main()->u8 {{
            let mutable table:Table;
            table.cells[2]=42;
            set(@mutable table,{args})
        }}"""


PROGRAMS = [
    ("true-arm", read("match i<3 {true->{result=table.cells[i];},_->{}};"), 42),
    ("false-arm", read("match i>=3 {true->{},_->{result=table.cells[i];}};"), 42),
    ("snapshot-survives-owner-write", read("""
        table.index=i;
        let snapshot:u32=table.index;
        match snapshot<3 {true->{table.index=100;result=table.cells[snapshot];},_->{}};
        """), 42),
    ("nested-scopes", read("""
        match i<3 {true->{
            match j<3 {true->{result=table.cells[i];table.cells[j]=result;},_->{}};
            result=table.cells[i];
        },_->{}};
        """), 42),
]
REFUSALS = [
    ("wrong-polarity", read("match i>=3 {true->{result=table.cells[i];},_->{}};"), 2),
    ("after-join", read("match i<3 {true->{},_->{}};result=table.cells[i];"), 2),
    ("other-index", read("match i<3 {true->{result=table.cells[j];},_->{}};"), 2),
    ("written-local", read("""
        let mutable cursor:u32=i;
        match cursor<3 {true->{cursor=3;result=table.cells[cursor];},_->{}};
        """), 2),
    ("written-owner-field", read("""
        table.index=i;
        match table.index<3 {true->{table.index=3;result=table.cells[table.index];},_->{}};
        """), 2),
    ("inner-fact-escaped", read("""
        match i<3 {true->{
            match j<3 {true->{},_->{}};
            result=table.cells[j];
        },_->{}};
        """), 2),
]


if __name__ == "__main__":
    run_cases(__doc__, PROGRAMS, REFUSALS)
