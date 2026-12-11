"""Product checking and execution of direct satisfiers with borrowed fixture arguments."""
import struct

from construct import encode


def deployments():
    cell = b'public data Cell { value:u8; }'
    extra = b'public data Extra { value:u8; }'
    requirement = (b'use cell.omg as storage; use extra.omg as state;'
                   b'public trait Checks { machine run(first:@mutable |storage|::Cell,'
                   b'second:@mutable |state|::Extra) crashes? Trap terminates?; }')
    imports = b'use cell.omg as cell;use extra.omg as extra;use checks.omg as groups;'
    header = (b'machine observe(x:@mutable |cell|::Cell,y:@mutable |extra|::Extra) '
              b'satisfies |groups|::Checks::run crashes? Trap terminates?')
    body = b'{x.value=y.value;}'
    entry = (b'public machine entry_start()->u8 crashes? Trap {mutable left:|cell|::Cell;mutable right:|extra|::Extra;'
             b'right.value=42;observe(@mutable left,@mutable right);left.value}')
    build = (b'use main.omg as app;machine build(builder:@mutable BuildPlan){'
             b'builder.product=BuildProduct::Application{name:"app"};'
             b'Build::bind(builder,alpha_bootstrap::ProgramEntry,|app|::entry_start);}')
    cases = [('call', header, None),
             ('swapped', header.replace(b'|cell|::Cell', b'|extra|::Extra', 1)
                               .replace(b'y:@mutable |extra|::Extra', b'y:@mutable |cell|::Cell'), b'x:@'),
             ('shared', header.replace(b'x:@mutable', b'x:@'), b'x:@'),
             ('wrong-file', header.replace(b'|cell|::Cell', b'|extra|::Cell'), b'x:@')]
    for name, offered, refused in cases:
        user = imports + offered + body + entry
        # A same-spelling record with an identical layout belongs to a different file.
        other = extra + cell if name == 'wrong-file' else extra
        wire, _, _, rows = encode([('app', 0)], [], [(0, user), (0, requirement), (0, cell), (0, other)],
                                  0, b'entry_start', paths=['main.omg', 'checks.omg', 'cell.omg', 'extra.omg'],
                                  build_sources=[(0, 'build.omg', build)], build_entries=[(0, 0)])
        outcome = 42 if refused is None else b'\0' + struct.pack('<II', 1, rows[0][1] + user.index(refused))
        yield 'mutable-satisfaction-' + name, wire, b'', outcome
