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
    imports = b'use main.omg as app; use checks.omg as checks;'
    group = b'builder.tests.group::<|checks|::Checks::exercise>();'
    registration = b'_ = ' + group
    invalid = registration.replace(b'::exercise', b'::missing')
    named = b'let host_tests: TestGroup = ' + group
    tag = b'TestGroup::tag(host_tests, "storage");'
    private = b'host_tests.inputs.private_filesystem = true;'
    missing = (1, b'|checks|::Checks::missing')
    unsupported = (2, imports)
    for label, call, helper_call, failure in [
            ('reached', registration, b'', None),
            ('inactive', b'', registration, None),
            ('missing', invalid, b'', missing),
            ('inactive-missing', b'', invalid, missing),
            ('duplicate', registration * 2, b'', (1, b'builder.tests.group')),
            ('wrong-adapter', registration.replace(b'::exercise>', b'::exercise, |checks|::Checks>'),
             b'', (1, b'|checks|::Checks>')),
            ('named', named, b'', None),
            ('tagged', named + tag, b'', None),
            ('tag-inactive', b'', named + tag, None),
            ('tag-nul', named + tag.replace(b'storage', b'x\\0'), b'', (1, b'"x\\0"')),
            ('tag-invalid-utf8', named + tag.replace(b'storage', b'\\xff'), b'', (1, b'"\\xff"')),
            ('tag-empty', named + tag.replace(b'storage', b''), b'', (1, b'""')),
            ('tag-out-of-scope', named, tag, unsupported),
            ('private-filesystem', named + private, b'', None),
            ('private-filesystem-false', named + private.replace(b'true', b'false'), b'', None),
            ('private-filesystem-inactive', b'', named + private, None),
            ('named-missing', named.replace(b'::exercise', b'::missing') + private, b'', missing),
            ('named-duplicate', registration + named + private, b'', (1, b'builder.tests.group')),
            ('wrong-annotation', named.replace(b'TestGroup', b'bool8'), b'', unsupported),
            ('forged', b'let host_tests: TestGroup = true;' + private, b'', unsupported),
            ('shadowed', (named + private).replace(b'host_tests', b'TestGroup'), b'', unsupported),
            ('alias', named + b'let copy: TestGroup = host_tests;' + private.replace(b'host_tests', b'copy'),
             b'', unsupported),
            ('out-of-scope', named, private, unsupported),
            ('wrong-field', named + private.replace(b'private_filesystem', b'filesystem'), b'', unsupported),
            ('wrong-type', named + private.replace(b'true', b'1'), b'', unsupported),
            ('nonliteral', named + private.replace(b'true', b'true == true'), b'', unsupported)]:
        helper = (b'machine unused(builder:@mutable BuildPlan){' + helper_call + b'}') if helper_call else b''
        build = (imports + b'machine build(builder:@mutable BuildPlan){builder.product=BuildProduct::Application{name:"app"};'
                 + call + b'Build::bind(builder,alpha_bootstrap::ProgramEntry,|app|::entry_start);}' + helper)
        wire, _, _, _ = encode([('app', 0)], [], [(0, main), (0, requirement)], 0, b'entry_start',
                               paths=['main.omg', 'checks.omg'], build_sources=[(0, 'build.omg', build)],
                               build_entries=[(0, 0)])
        arena = wire[-int.from_bytes(wire[32:36], 'little'):]
        if failure is None:
            expected = 42
        else:
            code, at = failure
            expected = b'\0' + struct.pack('<II', code, arena.index(build) + build.rindex(at))
        yield 'test-group-' + label, wire, b'', expected
