"""Ordinary Product conformance, independently of running a registered Test."""
import struct

from construct import encode


def deployments():
    requirement = b'public trait Checks { machine run() crashes? Trap terminates?; }'
    entry = b'public machine entry_start()->u8{42}'
    build = (b'use test.omg as app; use requirements.omg as groups;'
             b'machine build(builder:@mutable BuildPlan){builder.product=BuildProduct::Application{name:"app"};'
             b'_ = builder.tests.group::<|groups|::Checks::run>();'
             b'Build::bind(builder,alpha_bootstrap::ProgramEntry,|app|::entry_start);}')
    declaration = b'machine exercise() satisfies |checks|::Checks::run crashes? Trap terminates? {}'
    changes = [
        ('declared', declaration, None),
        ('stronger', declaration.replace(b' crashes? Trap terminates?', b''), None),
        ('absent-alias', declaration.replace(b'|checks|', b'|missing|'), (1, b'|missing|')),
        ('wrong-member', declaration.replace(b'Checks::run', b'Checks::missing'), (1, b'missing')),
        ('parameter', declaration.replace(b'exercise()', b'exercise(arg:u8)'), (1, b'machine exercise')),
        ('result', declaration.replace(b'exercise()', b'exercise()->u8').replace(b'{}', b'{7}'),
         (1, b'machine exercise')),
        ('wider-crash', declaration.replace(b'crashes? Trap', b'crashes? Abort'), (1, b'Abort')),
        ('ill-typed-body', declaration.replace(b'{}', b'{let bad:u8=true;}'), (1, b'true')),
    ]
    for name, machine, failure in changes:
        author = b'use requirements.omg as checks;' + entry + b'\n' + machine
        wire, _, _, rows = encode(
            [('app', 0)], [], [(0, author), (0, requirement)], 0, b'entry_start',
            paths=['test.omg', 'requirements.omg'],
            build_sources=[(0, 'build.omg', build)], build_entries=[(0, 0)])
        expected = 42
        if failure:
            tag, token = failure
            expected = b'\0' + struct.pack('<II', tag, rows[0][1] + author.index(token))
        yield 'ordinary-test-' + name, wire, b'', expected
