"""Build entry lookup and final checking over many Product bodies."""
import struct

from construct import encode


def deployments():
    main = b'public machine entry_start()->u8{42}'

    def product(parts, package='app'):
        build = ('use main.omg as app; machine build(builder:@mutable BuildPlan){'
                 f'builder.product=BuildProduct::Application{{name:"{package}"}};'
                 'Build::bind(builder,alpha_bootstrap::ProgramEntry,|app|::entry_start);}').encode()
        sources = [(0, main)] + [(0, part) for part in parts]
        paths = ['main.omg'] + [f'part{i}.omg' for i in range(len(parts))]
        wire, _, _, units = encode([(package, 0)], [], sources, 0, b'entry_start',
                                   paths=paths, build_sources=[(0, 'build.omg', build)],
                                   build_entries=[(0, 0)])
        return wire, units

    parts = []
    for i in range(20):
        name = f'noop_{i}'.encode()
        parts.append(b'machine ' + name + b'(){} machine exercise_' + str(i).encode()
                     + b'(){' + (name + b'();') * 850 + b'}')
    wire, _ = product(parts, 'large')
    yield 'many-product-bodies', wire, b'', 42

    # Build lookup can locate the valid entry. The other Product file must
    # still pass ordinary body checking before the compiler publishes a tape.
    broken = b'public machine wrong()->u8{true}'
    wire, units = product([broken])
    yield 'ill-typed-product-body', wire, b'', b'\0' + struct.pack('<II', 1, units[1][1] + broken.index(b'true'))

    # Resolve every formation, including a helper which Build never called.
    requirement = b'public trait Checks { machine exercise(); }'
    registration = b'_ = builder.tests.group::<|checks|::Checks::exercise>();'
    invalid = registration.replace(b'::exercise', b'::missing')
    for label, call, helper_call, failure in [
            ('reached', registration, b'', None),
            ('inactive', b'', registration, None),
            ('missing', invalid, b'', b'|checks|::Checks::missing'),
            ('inactive-missing', b'', invalid, b'|checks|::Checks::missing'),
            ('duplicate', registration * 2, b'', b'builder.tests.group'),
            ('wrong-adapter', registration.replace(b'::exercise>', b'::exercise, |checks|::Checks>'),
             b'', b'|checks|::Checks>')]:
        helper = (b'machine unused(builder:@mutable BuildPlan){' + helper_call + b'}') if helper_call else b''
        build = (b'use main.omg as app; use checks.omg as checks;'
                 b'machine build(builder:@mutable BuildPlan){builder.product=BuildProduct::Application{name:"app"};'
                 + call + b'Build::bind(builder,alpha_bootstrap::ProgramEntry,|app|::entry_start);}' + helper)
        wire, _, _, _ = encode([('app', 0)], [], [(0, main), (0, requirement)], 0, b'entry_start',
                               paths=['main.omg', 'checks.omg'], build_sources=[(0, 'build.omg', build)],
                               build_entries=[(0, 0)])
        arena = wire[-int.from_bytes(wire[32:36], 'little'):]
        if failure is None:
            # The Build joined the group. Ordinary Product trait checking is
            # still outside the scalar compiler, even for an inactive helper.
            expected = b'\0' + struct.pack('<II', 2, arena.index(requirement) + requirement.index(b'trait'))
        else:
            expected = b'\0' + struct.pack('<II', 1, arena.index(build) + build.rindex(failure))
        yield 'test-group-' + label, wire, b'', expected
