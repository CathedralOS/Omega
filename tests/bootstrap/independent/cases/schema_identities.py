"""Exercise numbered records, cases and payloads through normal Alpha construction."""
from compiler_cases import run_cases


choice = """
data Choice [copy] {
    #0xffff_ffff_ffff_ffff case Empty;
    #29 case Item(#0xFFFF code: u8, #0 tag: u8);
}
machine select(input: Choice) -> u8 {
    match input { Choice::Item { code as answer, tag as _ } -> answer, Choice::Empty -> 7 }
}
"""
record = """
data Pair [copy] { #99 first: u8; #0 second: u8; }
machine main() -> u8 { let pair: Pair = Pair { first: 7, second: 42 }; pair.second }
"""
selected = "machine main() -> u8 { select(Choice::Item { tag: 7, code: 42 }) }"
empty = "machine main() -> u8 { select(Choice::Empty) }"

if __name__ == '__main__':
    run_cases(__doc__, [
        ('sparse-case-payload', choice + selected, 42),
        ('max-numbered-case', choice + empty, 7),
        ('sparse-record', record, 42),
    ], [
        ('duplicate-payload', choice.replace('#0 tag', '#65535 tag') + selected, 1),
        ('duplicate-case', choice.replace('#29', '#18446744073709551615') + selected, 1),
        ('mixed-record', record.replace('#0 second', 'second'), 1),
        ('overflow-case', choice.replace('#29', '#18446744073709551616') + selected, 1),
    ])
