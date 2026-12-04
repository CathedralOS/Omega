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

    def case(registrations, *, helper=b'', left_body=b'', roots=ROOTS, edges=EDGES, entry=main, packages=PACKAGES):
        units = [(0, entry), (1, b'public machine one()->u8 {42}'), (2, b'public machine two(value:u8)->u8 {value}')]
        files = [(0, 'build.omg', prelude + registrations + b'}' + helper)]
        for owner, name, extra in [(1, b'left', left_body), (2, b'right', b'')]:
            imports = b'use {omega}/build/dependency.omg;' if extra else b''
            files.append((owner, 'build.omg', imports + b'machine build(builder:@mutable BuildPlan){'
                          b'builder.product=BuildProduct::Package{name:"' + name + b'"};' + extra + b'}'))
        files.append((3, 'defaults/build.omg', default))
        wire, _, _, rows = encode(packages, edges, units, 0, b'entry_start',
                                  paths=['main.omg', 'one.omg', 'two.omg'], build_sources=files,
                                  build_entries=[(i, i) for i in range(len(PACKAGES))])
        arena_size, = struct.unpack_from('<I', wire, 32)
        build_start = wire[-arena_size:].index(prelude)
        return wire, roots, rows[0][1], build_start

    source = b'let origin: Source = Source::Path {location:"../left"};'
    describe = b'let specification: DependencyDescription = |dependency|::from_source(origin);'
    install = b'_ = Build::dependency(builder, specification);'
    indirect = source + describe + install
    bundled = (b'let specification: DependencyDescription = '
               b'|dependency|::from_source(Source::Bundled {name:"left"});' + install)
    toolchain = [PACKAGES[0], ('left', 2), *PACKAGES[2:]]
    # Codes are the constructor guest's outcome. Successful tapes must run
    # through the Alpha model and the Linux seed in process_domain.py.
    for name, data, status in [
        ('local-source', case(indirect + right), 42),
        ('local-description', case(source + describe +
            b'let alias: DependencyDescription = specification;' + install.replace(b'specification', b'alias') + right), 42),
        ('unregistered-description', case(source + describe + right), None),
        ('forward-local', case(describe + source + install + right), None),
        ('wrong-value-type', case(indirect.replace(b'origin: Source', b'origin: DependencyDescription') + right), None),
        ('wrong-call-operand', case(source + install.replace(b'specification', b'origin') + right), None),
        ('provider-role', case(bundled + right, packages=toolchain), 42),
        ('wrong-provider-role', case(bundled + right), None),
        ('wrong-provider-name', case(bundled.replace(b'"left"', b'"right"') + right, packages=toolchain), None),
        ('helper-local', case(right + b'resolve(builder);', helper=b'machine resolve(builder:@mutable BuildPlan){' + indirect + b'}'), 42),
        ('helper-capture', case(source + describe + right + b'resolve(builder);',
            helper=b'machine resolve(builder:@mutable BuildPlan){' + install + b'}'), None),
        ('reused-registration', case(left + b'_ = first;' + right), 42),
        ('duplicate-descriptor', case(indirect + install), None),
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
