"""Standalone deployments with two independently registered Product packages."""
import struct
from pathlib import Path

from construct import encode

ROOT = Path(__file__).resolve().parents[3]
ROOTS = b'pkg/app\0pkg/left\0pkg/right\0pkg/core\0'
PACKAGES = [('app', 0), ('left', 0), ('right', 0), ('core', 1)]
EDGES = [(0, 1, 'left'), (0, 2, 'right')]


def registration(binding, location):
    return (f'let {binding}: DependencyRegistration = Build::dependency(builder, '
            f'|dependency|::from_source(Source::Path {{ location: "{location}" }}));').encode()


def deployments():
    left = registration('first', '../left')
    right = registration('second', '../right')
    main = (b'use {left}/one.omg; use {right}/two.omg; public machine entry_start()->u8 { '
            b'|two|::two(|one|::one()) }')
    prelude = (b'use main.omg as app_main; use {omega}/build/dependency.omg; '
               b'machine build(builder:@mutable BuildPlan){ '
               b'builder.product=BuildProduct::Application{name:"app"}; '
               b'Build::bind(builder,alpha_bootstrap::ProgramEntry,|app_main|::entry_start); ')
    default = (ROOT / 'source/library/core/defaults/build.omg').read_bytes()

    def case(registrations, *, helper=b'', left_body=b'', roots=ROOTS, edges=EDGES, entry=main):
        units = [(0, entry), (1, b'public machine one()->u8 {42}'), (2, b'public machine two(value:u8)->u8 {value}')]
        files = [(0, 'build.omg', prelude + registrations + b'}' + helper)]
        for owner, name, extra in [(1, b'left', left_body), (2, b'right', b'')]:
            imports = b'use {omega}/build/dependency.omg;' if extra else b''
            files.append((owner, 'build.omg', imports + b'machine build(builder:@mutable BuildPlan){'
                          b'builder.product=BuildProduct::Package{name:"' + name + b'"};' + extra + b'}'))
        files.append((3, 'defaults/build.omg', default))
        wire, _, _, rows = encode(PACKAGES, edges, units, 0, b'entry_start',
                                  paths=['main.omg', 'one.omg', 'two.omg'], build_sources=files,
                                  build_entries=[(i, i) for i in range(len(PACKAGES))])
        arena_size, = struct.unpack_from('<I', wire, 32)
        build_start = wire[-arena_size:].index(prelude)
        return wire, roots, rows[0][1], build_start

    # Codes are the constructor guest's outcome. Successful tapes must run
    # through the Alpha model and the Linux seed in process_domain.py.
    for name, data, status in [
        ('two-paths', case(left + right), 42),
        ('reversed-paths', case(right + left), 42),
        ('missing-path', case(left), None),
        ('duplicate-path', case(left + registration('second', '../left')), None),
        ('unknown-path', case(left + registration('second', '../other')), None),
        ('shadowed-registration', case(left + registration('first', '../right')), None),
        ('unused-helper', case(left, helper=b'machine unused(builder:@mutable BuildPlan){' + right + b'}'), None),
        ('duplicate-roots', case(left + right, roots=ROOTS.replace(b'pkg/right', b'pkg/left')), None),
        ('unregistered-package', case(left, edges=EDGES[:1]), None),
        ('leaf-registration', case(left + right, left_body=left), None),
    ]:
        wire, roots, _, build_start = data
        yield name, wire, roots, status if status is not None else b'\0' + struct.pack('<II', 2, build_start)
    wire, roots, entry_start, _ = case(left + right, entry=b'\x00')
    yield 'invalid-product', wire, roots, b'\0' + struct.pack('<II', 1, entry_start)
