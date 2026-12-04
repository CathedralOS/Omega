#!/usr/bin/env python3
# alpha_ref.py — an INDEPENDENT, auditable reference implementation of the Alpha VM, written straight from
# SEMANTICS.md (the 21-opcode small-step machine). Reads a raw bytecode tape (argv[1]) and the program's
# stdin; writes the program's stdout; exits with the program's exit code (or 132 on a trap, matching the
# seeds' SIGILL -> shell 128+4).
#
# WHY THIS EXISTS — an executable reference for seed conformance. Hand-written
# assembly is hard to audit, so this implementation is short enough to read
# against SEMANTICS.md line by line. It is UNTRUSTED: the cross-check runs real
# and edge-case tapes through this and the host seed. Disagreement is a useful
# diagnostic; agreement does not replace the written semantics or audit.
#
# Encoding (opcode 1 byte; register operand 1 byte; immediate/address 8 bytes LE; address = absolute M
# offset). Loader: M[0..L-1] = tape, pc = 0, R[i] = 0, sp = 0x10000000 (grows down).
import struct
import sys

MEMSIZE = 0x2000000000            # AlphaBootstrapV5; sp still starts at 0x10000000
TAPE_MAX = 0x00FFFFFC             # 16 MiB stamped hole minus its four-byte length
WIDTHS = (2, 10, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 9, 10, 10, 11, 11, 2, 2, 9, 1)
MASK = (1 << 64) - 1
INT_MIN = -(1 << 63)

def s64(x):                        # interpret a 64-bit word as signed
    return x - (1 << 64) if x >= (1 << 63) else x

def trunc_div(a, b):               # signed division truncated toward zero (C semantics)
    q = abs(a) // abs(b)
    return -q if (a < 0) != (b < 0) else q

class AlphaTrap(Exception):
    def __init__(self, output):
        super().__init__('Alpha trap')
        self.output = output


def observe(tape, stdin_bytes):
    """Return the exact 32-bit HALT observation and emitted bytes."""
    out = bytearray()

    def trap():
        raise AlphaTrap(bytes(out))

    def check_range(address, width):
        if not 0 <= address <= MEMSIZE - width:
            trap()

    if len(tape) > TAPE_MAX or len(tape) > MEMSIZE:
        trap()                    # loader failure precedes allocation and copying
    # M is the flat zeroed MEMSIZE array, kept sparse so the reference runs on
    # hosts far smaller than the extent: untouched 64 KiB pages read back 0.
    PAGE = 0x10000
    zero_page = bytes(PAGE)
    pages = {}

    def writable_page(index):
        page = pages.get(index)
        if page is None:
            page = pages[index] = bytearray(PAGE)
        return page

    class SparseMemory:
        def __getitem__(self, address):
            return pages.get(address // PAGE, zero_page)[address % PAGE]

        def __setitem__(self, address, value):
            writable_page(address // PAGE)[address % PAGE] = value

    M = SparseMemory()

    def write_bytes(address, data):
        cursor = 0
        while cursor < len(data):
            index, offset = divmod(address + cursor, PAGE)
            count = min(len(data) - cursor, PAGE - offset)
            writable_page(index)[offset:offset + count] = data[cursor:cursor + count]
            cursor += count

    write_bytes(0, tape)
    R = [0] * 256
    sp = 0x10000000
    pc = 0
    inp = memoryview(stdin_bytes)
    ipos = 0

    def rd8(a):                    # read a little-endian 64-bit word at M[a..a+8]
        check_range(a, 8)
        index, offset = divmod(a, PAGE)
        page = pages.get(index, zero_page)
        if offset <= PAGE - 8:
            return struct.unpack_from('<Q', page, offset)[0]
        first = PAGE - offset
        return int.from_bytes(page[offset:] + pages.get(index + 1, zero_page)[:8 - first], 'little')

    def wr8(a, v):
        check_range(a, 8)
        index, offset = divmod(a, PAGE)
        if offset <= PAGE - 8:
            struct.pack_into('<Q', writable_page(index), offset, v & MASK)
        else:
            write_bytes(a, (v & MASK).to_bytes(8, 'little'))

    while True:
        check_range(pc, 1)
        op = M[pc]
        if op >= len(WIDTHS):
            trap()
        check_range(pc, WIDTHS[op]) # complete operands before register, memory, or I/O effects
        if op == 0x00:                                   # halt d
            return R[M[pc + 1]] & 0xFFFFFFFF, bytes(out)
        elif op == 0x01:                                 # imm d, k
            R[M[pc + 1]] = rd8(pc + 2); pc += 10
        elif op == 0x02:                                 # mov d, s
            R[M[pc + 1]] = R[M[pc + 2]]; pc += 3
        elif op == 0x03:                                 # add
            d = M[pc + 1]; R[d] = (R[d] + R[M[pc + 2]]) & MASK; pc += 3
        elif op == 0x04:                                 # sub
            d = M[pc + 1]; R[d] = (R[d] - R[M[pc + 2]]) & MASK; pc += 3
        elif op == 0x05:                                 # mul
            d = M[pc + 1]; R[d] = (R[d] * R[M[pc + 2]]) & MASK; pc += 3
        elif op == 0x06 or op == 0x07:                   # div / mod (signed)
            d = M[pc + 1]; a = s64(R[d]); b = s64(R[M[pc + 2]])
            if b == 0 or (a == INT_MIN and b == -1):
                trap()
            q = trunc_div(a, b)
            R[d] = (q if op == 0x06 else a - q * b) & MASK; pc += 3
        elif op == 0x08:                                 # loadb d, s
            check_range(R[M[pc + 2]], 1)
            R[M[pc + 1]] = M[R[M[pc + 2]]]; pc += 3
        elif op == 0x09:                                 # storeb d, s
            check_range(R[M[pc + 1]], 1)
            M[R[M[pc + 1]]] = R[M[pc + 2]] & 0xFF; pc += 3
        elif op == 0x0A:                                 # load d, s  (LE 64-bit)
            R[M[pc + 1]] = rd8(R[M[pc + 2]]); pc += 3
        elif op == 0x0B:                                 # store d, s (LE 64-bit)
            wr8(R[M[pc + 1]], R[M[pc + 2]]); pc += 3
        elif op == 0x0C:                                 # jmp a
            pc = rd8(pc + 1)
        elif op == 0x0D:                                 # jz c, a
            pc = rd8(pc + 2) if R[M[pc + 1]] == 0 else pc + 10
        elif op == 0x0E:                                 # jnz c, a
            pc = rd8(pc + 2) if R[M[pc + 1]] != 0 else pc + 10
        elif op == 0x0F:                                 # jlt a, b, a2  (signed <)
            pc = rd8(pc + 3) if s64(R[M[pc + 1]]) < s64(R[M[pc + 2]]) else pc + 11
        elif op == 0x10:                                 # jeq a, b, a2
            pc = rd8(pc + 3) if R[M[pc + 1]] == R[M[pc + 2]] else pc + 11
        elif op == 0x11:                                 # read d
            if ipos < len(inp):
                R[M[pc + 1]] = inp[ipos]; ipos += 1
            else:
                R[M[pc + 1]] = MASK                       # EOF -> all ones
            pc += 2
        elif op == 0x12:                                 # write s
            out.append(R[M[pc + 1]] & 0xFF); pc += 2
        elif op == 0x13:                                 # call a
            target = rd8(pc + 1)                         # capture before an overlapping push
            wr8(sp - 8, pc + 9); sp -= 8; pc = target
        elif op == 0x14:                                 # ret
            pc = rd8(sp); sp += 8
        else:
            trap()

def run(tape, stdin_bytes):
    try:
        status, output = observe(tape, stdin_bytes)
    except AlphaTrap as trapped:
        status, output = 132, trapped.output
    sys.stdout.buffer.write(output)
    sys.stdout.buffer.flush()
    sys.exit(status & 0xFF)


def main():
    with open(sys.argv[1], 'rb') as f:
        tape = f.read()
    run(tape, sys.stdin.buffer.read())

if __name__ == '__main__':
    main()
