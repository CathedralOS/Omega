"""Exercise the hosted CLI's packed byte instructions on the emitted Alpha tape."""
from compiler_cases import run_cases


def array(values):
    return "[" + ",".join(map(str, values)) + "]"


MASK = 0xA905
LEFT = [3 + 9 * i for i in range(16)]
RIGHT = [v if MASK & (1 << i) else v + 1 for i, v in enumerate(LEFT)]


def comparison(block, result):
    return f"""machine main()->u8 {{
        let mutable left:[u8;16] = {array(LEFT)};
        let right:[u8;16] = {array(RIGHT)};
        let mutable eq:[u8;16];
        let mutable mask:[u32;1];
        {block}
        match {result} {{ true -> 42, _ -> 7 }}
    }}"""


SEPARATE = 'asm { vpcmpeqb eq, left, right } asm { vpmovmskb mask, eq }'
EXPECTED = f'mask[0] == {MASK}u32 && eq[0] == 255 && eq[1] == 0 && eq[15] == 255'
MIXED = [0, 127, 128, 129, 250, 1, 0, 255, 128, 16, 96, 254, 0, 0, 0, 128]
MIXED_MASK = sum((v >> 7) << i for i, v in enumerate(MIXED))
def wrapping_add(output):
    left = [249 - i for i in range(16)]
    right = [i * i for i in range(16)]
    expected = [(x + y) % 256 for x, y in zip(left, right)]
    checks = " && ".join(f"{output}[{i}] == {value}u8" for i, value in enumerate(expected))
    return f"""machine main()->u8 {{
        let mutable left:[u8;16] = {array(left)};
        let right:[u8;16] = {array(right)};
        let mutable dest:[u8;16];
        asm {{ vpaddb {output}, left, right }}
        match {checks} {{ true -> 42, _ -> 7 }}
    }}"""


PROGRAMS = (
    ('wrapping-byte-add', wrapping_add('dest'), 42),
    ('wrapping-byte-add-in-place', wrapping_add('left'), 42),
    ('cli-instructions', comparison(SEPARATE, EXPECTED), 42),
    ('semicolon-list', comparison('asm { vpcmpeqb eq, left, right; vpmovmskb mask, eq; }', EXPECTED), 42),
    ('overlapping-destination', comparison(SEPARATE.replace('eq, left', 'left, left').replace('mask, eq', 'mask, left'),
                                           f'mask[0] == {MASK}u32 && left[0] == 255 && left[1] == 0'), 42),
    ('movemask-high-bits', f"""machine main()->u8 {{
         let bytes:[u8;16] = {array(MIXED)}; let mutable mask:[u32;1];
         asm {{ vpmovmskb mask, bytes }} match mask[0] == {MIXED_MASK}u32 {{true -> 42, _ -> 7}} }}""", 42),
    ('default-array-elements', '''machine main()->u8 {
         let mutable flags:[bool;3]; let mutable words:[i32;2]; let mutable bytes:[u8;9];
         match !flags[2] && words[1] == 0i32 && bytes[8] == 0u8 {true -> 42, _ -> 7}
     }''', 42),
    ('record-places', f"""data Buffer {{ exact:[u8;16]; saved:u32; mask:[u32;1]; }}
        machine main()->u8 {{ let mutable buf:Buffer; buf.saved = 99; buf.exact = {array(MIXED)};
        asm {{ vpmovmskb buf.mask, buf.exact }}
        match buf.mask[0] == {MIXED_MASK}u32 && buf.saved == 99u32 {{true -> 42, _ -> 7}} }}""", 42),
)
REFUSALS = (
    ('missing-instruction-operands', comparison('asm { vpaddb }', 'true'), 1),
    ('unmodeled-zero-operand-instruction', comparison('asm { other }', 'true'), 2),
    ('immutable-byte-add-destination', comparison('asm { vpaddb right, left, right }', 'true'), 1),
    ('immutable-output', comparison(SEPARATE.replace('eq, left', 'right, left'), 'true'), 1),
    ('wrong-input-lanes', comparison(SEPARATE, 'true').replace('right:[u8;16]', 'right:[u8;15]').replace(array(RIGHT), array(RIGHT[:15])), 1),
    ('wrong-output-element', comparison(SEPARATE, 'true').replace('mask:[u32;1]', 'mask:[u8;1]'), 1),
    ('wrong-output-count', comparison(SEPARATE, 'true').replace('mask:[u32;1]', 'mask:[u32;2]'), 1),
    ('wrong-source-element', comparison('asm { vpmovmskb mask, wrong }', 'true').replace('let mutable eq:[u8;16];', 'let mutable wrong:[u32;16];'), 1),
    ('missing-operand', comparison('asm { vpcmpeqb eq, left }', 'true'), 1),
    ('extra-operand', comparison('asm { vpmovmskb mask, left, right }', 'true'), 1),
    ('unknown-place', comparison('asm { vpmovmskb mask, absent }', 'true'), 1),
    ('dangling-comma', comparison('asm { vpmovmskb mask, }', 'true'), 1),
    ('unknown-instruction', comparison('asm { other mask, left }', 'true'), 2),
)


if __name__ == "__main__":
    run_cases(__doc__, PROGRAMS, REFUSALS)
