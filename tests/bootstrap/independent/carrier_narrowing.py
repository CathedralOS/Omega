"""Execute lossless unsigned narrowing and reject adjacent out-of-range inputs."""
from compiler_cases import run_cases


def guarded(predicate, expr="n as u32", actual="4294967295u64"):
    return (
        f"machine fit(n:u64)->u32 {{transition {predicate} {{true->({expr}),_->0}}}} "
        f"machine main()->u8 {{match fit({actual}) == 4294967295u32 {{true->42,_->7}}}}"
    )


PROGRAMS = (
    ("last-u32", guarded("n<=4294967295u64"), 42),
    ("strict-high-limb", guarded("n<4294967296u64"), 42),
    ("false-branch", "machine fit(n:u64)->u32 {transition n>4294967295u64{true->0,_->(n as u32)}} "
     "machine main()->u8 {match fit(4294967295u64)==4294967295u32 {true->42,_->7}}", 42),
    ("exact-contract", "machine fit(n:u64)->u32 requires n<=4294967295u64 {n as u32} "
     "machine main()->u8{match fit(4294967295u64)==4294967295u32 {true->42,_->7}}", 42),
    ("immutable-snapshot", "machine main()->u8{let n:u64=4294967295u64;"
     "let result:u32=n as u32;match result==4294967295u32 {true->42,_->7}}", 42),
    ("u16-limit", "machine fit(n:u64)->u16{transition n<65536u64{true->(n as u16),_->0}} "
     "machine main()->u8{match fit(65535u64)==65535u16{true->42,_->7}}", 42),
)
REFUSALS = (
    ("includes-first-overflow", guarded("n<=4294967296u64"),2),
    ("exclusive-bound-too-high", guarded("n<4294967297u64"),2),
    ("unbounded", "machine fit(n:u64)->u32{n as u32} machine main()->u8{42}",2),
    ("different-operand", "machine fit(n:u64,x:u64)->u32 {transition x<=4294967295u64 "
     "{true->(n as u32),_->0}} machine main()->u8{42}",2),
    ("default-without-previous-arm", "machine fit(n:u64)->u32 {transition n>4294967295u64 "
     "{_->(n as u32)}} machine main()->u8{42}", 2),
    ("false-arm-includes-overflow", "machine fit(n:u64)->u32 {transition n<=4294967295u64 "
     "{true->0,_->(n as u32)}} machine main()->u8{42}", 2),
    ("subword-off-by-one", "machine fit(n:u64)->u16 {transition n<=65536u64 "
     "{true->(n as u16),_->0}} machine main()->u8{42}", 2),
    ("bad-call", "machine fit(n:u64)->u32 requires n<=4294967295u64 {n as u32} "
     "machine main()->u8{let ignored:u32=fit(4294967296u64);42}",2),
)

if __name__ == "__main__":
    run_cases(__doc__, PROGRAMS, REFUSALS)
