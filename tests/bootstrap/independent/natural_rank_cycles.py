"""Run terminating countdowns and reject unproved cycles before Alpha emission."""
from compiler_cases import run_cases
from construct import encode

COUNTDOWN = """
machine count(remaining:u64)->u8 terminates by remaining {
    transition remaining > 0 { true -> count(remaining - 1), _ -> 42 }
}
machine main()->u8 { count(250) }
"""
RELAY = """
use part1.omg;
public machine count(remaining:u64)->u8 terminates by remaining {
    transition remaining > 0 { true -> |part1|::step(remaining - 1), _ -> 42 }
}
machine main()->u8 { count(250) }
"""
STEP = """
use main.omg;
public machine step(value:u64)->u8 terminates by value {
    transition { _ -> |main|::count(value) }
}
"""
NESTED = """
machine main()->u8 {
    transition { _ -> count(4) }
    machine count(value:u32)->u8 terminates by value {
        transition value > 0 { true -> step(value - 1), _ -> 42 }
    }
    machine step(left:u32)->u8 terminates by left {transition { _ -> count(left) }}
}
"""
# Both import edges resolve. The private ranking witnesses are owned by
# different packages, so they cannot establish one cross-package cycle.
CROSS_PACKAGE = encode(
    [("app", 0), ("peer", 0)],
    [(0, 1, "peer"), (1, 0, "app")],
    [(0, RELAY.replace("use part1.omg;", "use {peer}/part1.omg;").encode()),
     (1, STEP.replace("use main.omg;", "use {app}/main.omg;").encode())],
    0, b"main", paths=["main.omg", "part1.omg"],
)[0]

PROGRAMS = (
    ('u64', COUNTDOWN.replace('count(250)', 'count(65536)'), 42),
    ('zero', COUNTDOWN.replace('count(250)', 'count(0)'), 42),
    ('u32-nested', NESTED, 42),
    ('two-files', (RELAY, STEP), 42),
)
REFUSALS = (
    ("cross-package-cycle", CROSS_PACKAGE, 2),
    ('entry-reassigned', COUNTDOWN.replace('count(remaining:u64)', 'count(mutable remaining:u64)')
        .replace('    transition', '    remaining=400; transition'), 2),
    ('different-argument-decreases', COUNTDOWN.replace('count(remaining:u64)', 'count(remaining:u64,other:u64)')
        .replace('by remaining', 'by other').replace('count(remaining - 1)', 'count(remaining - 1,other)')
        .replace('count(250)', 'count(250,0)'), 2),
    ('duplicate-rank', COUNTDOWN.replace('by remaining {', 'by remaining terminates by remaining {'), 2),
    ('signed-carrier', COUNTDOWN.replace('remaining:u64', 'remaining:i32'), 2),
    ('equal-self', COUNTDOWN.replace('count(remaining - 1)', 'count(remaining)'), 2),
    ('zero-step', COUNTDOWN.replace('remaining - 1', 'remaining - 0'), 2),
    ('wrong-subject', COUNTDOWN.replace('by remaining', 'by absent'), 2),
    ('underflow', COUNTDOWN.replace('remaining > 0', 'remaining == 0'), 2),
    ('mixed-opt-out', COUNTDOWN.replace('by remaining {','by remaining terminates? {'), 2),
    ('wrong-view', COUNTDOWN.replace('by remaining {','by remaining -> Fake::Descending {'), 2),
    ('stalled-subcycle', (RELAY, STEP.replace('transition { _ -> |main|::count(value) }',
        'transition value == 1 {true -> step(value), _ -> |main|::count(value)}')), 2),
    ('non-tail', COUNTDOWN.replace('true -> count(remaining - 1)', 'true -> call(remaining - 1)').replace('machine main()', 'machine call(n:u64)->u8 terminates by n {let x:u8=count(n);x} machine main()'), 2),
)
if __name__=='__main__':
    run_cases(__doc__,PROGRAMS,REFUSALS)
