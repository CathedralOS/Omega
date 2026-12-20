"""Deployment inputs for the two sealed core stream operations."""
from pathlib import Path
import struct

from construct import encode


LIBRARY = Path(__file__).resolve().parents[4] / 'source/library'


def deployments():
    app = (b'use main.omg as program; use {omega}/build/dependency.omg;'
           b'machine build(builder:@mutable BuildPlan){builder.product=BuildProduct::Application{name:"app"};'
           b'_ = Build::dependency(builder,|dependency|::from_source(Source::Bundled{name:"system"}));'
           b'Build::bind(builder,alpha_bootstrap::ProgramEntry,|program|::entry_start);}')
    supplier = (b'use console/console.omg;machine build(builder:@mutable BuildPlan){'
                b'builder.product=BuildProduct::Package{name:"system"};'
                b'Build::select_provider::<|console|::Console,|console|::AlphaConsole>(builder,alpha_bootstrap);}')
    console = (b'use {omega}/language/core/authority/process_authority.omg as process;'
               b'public data ByteRead { case Eof; case Byte(value:i32); case Error; }'
               b'public boundary trait Console { machine read_byte()->ByteRead reaches |process|::StandardInput blocks?;'
               b'machine write_byte(value:i32) reaches |process|::StandardOutput; }'
               b'public AlphaConsole satisfies Console {'
               b'machine read_byte()->ByteRead reaches |process|::StandardInput blocks? {ByteRead::Eof}'
               b'machine write_byte(value:i32) reaches |process|::StandardOutput {} }')
    program = (b'use {omega}/language/core/authority/process_authority.omg as process;'
               b'use {omega}/language/core/alpha_primitives.omg as p;'
               b'public machine entry_start()->u8 reaches |process|::StandardInput + |process|::StandardOutput blocks? {'
               b'let word:i32=blocks? |p|::AlphaConsoleReadBytePrimitive();'
               b'|p|::AlphaConsoleWriteBytePrimitive(65u8);'
               b'transition word == -1 {true -> 42, _ -> 43}}')
    authority = (LIBRARY / 'core/authority/process_authority.omg').read_bytes()
    primitives = (LIBRARY / 'core/alpha_primitives.omg').read_bytes()
    default = (LIBRARY / 'core/defaults/build.omg').read_bytes()

    def case(name, body=program, build=supplier, core=primitives, refusal=None):
        units = [(0, body), (1, console), (2, authority), (2, core)]
        files = [(0, 'build.omg', app), (1, 'build.omg', build), (2, 'defaults/build.omg', default)]
        wire, _, _, rows = encode(
            [('app', 0), ('system', 2), ('core', 1)], [(0, 1, 'system')], units, 0, b'entry_start',
            paths=['main.omg', 'console/console.omg', 'authority/process_authority.omg', 'alpha_primitives.omg'],
            build_sources=files, build_entries=[(0, 0), (1, 1), (2, 2)])
        expected = [(b'', 42, b'A'), (b'\x00', 43, b'A'), (b'\xff', 43, b'A')]
        if refusal:
            code, unit, spelling = refusal
            expected = struct.pack('<BII', 0, code, rows[unit][1] + units[unit][1].index(spelling))
        return 'stream-' + name, wire, b'pkg/app\0pkg/system\0pkg/core\0', expected

    yield case('bytes')
    # The entry itself uses no primitive. An indirect call must still
    # require a stream domain on the exact deployment target.
    relay = (b'use {omega}/language/core/authority/process_authority.omg as process;'
             b'use {omega}/language/core/alpha_primitives.omg as p;'
             b'public machine entry_start() reaches |process|::StandardOutput {relay();}'
             b'machine relay() reaches |process|::StandardOutput {|p|::AlphaConsoleWriteBytePrimitive(65u8);}')
    yield case('other-target', body=relay, build=supplier.replace(b'alpha_bootstrap', b'linux_x86_64'),
               refusal=(2, 0, b'public machine entry_start'))
    yield case('wrong-declaration', core=primitives.replace(b'byte: u8', b'byte: i8'),
               refusal=(1, 3, b'AlphaConsoleWriteBytePrimitive'))
    yield case('missing-acknowledgement', body=program.replace(b'blocks? |p|', b'|p|'),
               refusal=(1, 0, b'|p|::AlphaConsoleReadBytePrimitive'))
    yield case('missing-input-reach', body=program.replace(b'|process|::StandardInput + ', b''),
               refusal=(1, 0, b'|p|::AlphaConsoleReadBytePrimitive'))
    yield case('wrong-byte', body=program.replace(b'65u8', b'true'), refusal=(1, 0, b'true'))
