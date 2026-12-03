"""Carry an exact u32 expression from a caller's slice bound to a checked read."""
from compiler_cases import run_cases


def program(index, arguments="pos,groups,count,member"):
    bounds = "pos<=8, groups<=8, count<=8, member<=8"
    return f"""
    machine read(view:@[u8],pos:u32,groups:u32,count:u32,member:u32)->u8
    requires {bounds}, (({index}) as u64) < view.length {{
        let index:u32={index};
        view[index as u64]
    }}
    machine route(view:@[u8],other:@[u8],pos:u32,groups:u32,count:u32,member:u32)->u8
    requires {bounds} {{
        transition (({index}) as u64) < view.length {{
            true -> selected(view,{arguments}), _ -> 7
        }}
        machine selected(here:@[u8],pos:u32,groups:u32,count:u32,member:u32)->u8
        requires {bounds}, (({index}) as u64) < here.length {{
            read(here,pos,groups,count,member)
        }}
    }}
    machine main()->u8 {{
        let buf:[u8;5]=[19,19,19,42,42];
        route(@buf[..],@buf[0..1],1,1,1,1)
    }}
    """


THREE = program("pos+groups+count")
FOUR = program("pos+groups+count+member")
SCALED = program("pos+(2*groups)+member")
read, route = FOUR.split("    machine route", 1)
CROSS_FILE = ("use part1.omg; machine route" + route.replace("read(here,", "|part1|::read(here,"),
              read.replace("machine read", "public machine read"))

PROGRAMS = (
    ("three-addends", THREE, 42),
    ("four-addends", FOUR, 42),
    ("scaled-extent", SCALED, 42),
    ("short-descriptor", FOUR.replace("route(@buf[..]", "route(@buf[0..4]"), 7),
    ("ground-index", FOUR.replace("route(@buf[..],@buf[0..1],1,1,1,1)",
                                 "read(@buf[..],1,1,1,1)"), 42),
    ("commuted-leaves", FOUR.replace("let index:u32=pos+groups", "let index:u32=groups+pos"), 42),
    ("cross-file-read", CROSS_FILE, 42),
)

REFUSALS = (
    ("different-argument", program("pos+groups+count+member", "pos,groups,count,count"), 2),
    ("different-slice", THREE.replace("selected(view,pos", "selected(other,pos"), 2),
    ("weaker-guard", FOUR.replace("< view.length {\n            true",
                                  "<= view.length {\n            true"), 2),
    ("different-index", THREE.replace("let index:u32=pos+groups+count",
                                      "let index:u32=pos+groups+member"), 2),
    ("inclusive-read", FOUR.replace("as u64) <", "as u64) <="), 2),
    ("unrelated-extent", FOUR.replace("< view.length {\n            true",
                                      "< other.length {\n            true"), 2),
    ("stale-index", FOUR.replace("machine read(view:@[u8],pos:u32",
                                 "machine read(view:@[u8],mutable pos:u32")
                        .replace("let index:u32=", "pos=8;let index:u32="), 2),
    ("wrap-before-cast", FOUR.replace("pos+groups+count+member", "pos +% groups+count+member"), 2),
    ("unproved-high-word", FOUR.replace("read(here,pos,groups,count,member)",
                                        "read(here,4294967295u32,groups,count,member)"), 2),
    ("cross-file-argument", (CROSS_FILE[0].replace("::read(here,pos,groups,count,member)",
                                                   "::read(here,pos,groups,count,count)"),
                             CROSS_FILE[1]), 2),
)


if __name__ == "__main__":
    run_cases(__doc__, PROGRAMS, REFUSALS)
