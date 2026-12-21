"""Standalone deployments with two independently registered Product packages."""
import struct
from pathlib import Path

from cases.compiler_cases import numeric_policy_sources
from construct import encode
from cases.file_local_constants import constants

ROOT = Path(__file__).resolve().parents[4]
ROOTS = b'pkg/app\0pkg/left\0pkg/right\0pkg/core\0'
PACKAGES = [('app', 0), ('left', 0), ('right', 0), ('core', 1)]
EDGES = [(0, 1, 'left'), (0, 2, 'right')]


def registration(binding, location):
    return (f'let {binding}: DependencyRegistration = Build::dependency(builder, '
            f'|dependency|::from_source(Source::Path {{ location: "{location}" }}));').encode()


def deployments():
    yield from staged_hosted_inputs()
    yield from deep_packages()
    left = registration('first', '../left')
    right = registration('second', '../right')
    main = (b'use {left}/one.omg; use {right}/two.omg; public machine entry_start()->u8 { '
            b'|two|::two(|one|::one()) }')
    prelude = (b'use main.omg as app_main; use {omega}/build/dependency.omg; '
               b'machine build(builder:@mutable BuildPlan){ '
               b'builder.product=BuildProduct::Application{name:"app"}; '
               b'Build::bind(builder,alpha_bootstrap::ProgramEntry,|app_main|::entry_start); ')
    default = (ROOT / 'source/library/core/defaults/build.omg').read_bytes()

    def case(registrations, *, helper=b'', left_body=b'', roots=ROOTS, edges=EDGES, entry=main, packages=PACKAGES, left_source=b'public machine one()->u8 {42}',
             right_source=b'public machine two(value:u8)->u8 {value}', build_uses=b''):
        units = [(0, entry), (1, left_source), (2, right_source)]
        files = [(0, 'build.omg', build_uses + prelude + registrations + b'}' + helper)]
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

    choice = b'Optimizations::enable(@mutable builder.optimizations,Optimization::ControlFlowCleanup);'
    supplier_choice = choice.replace(b'ControlFlowCleanup', b'StateSpecialization')
    invalid_entry = b'public machine entry_start()->u8 {true}'
    for name, packet, refused in [
        ('supplier-only', case(left + right, left_body=supplier_choice), None),
        ('root-and-supplier', case(choice + left + right, left_body=supplier_choice), (2, choice)),
        ('unmatched-edge', case(choice + left), (2, prelude)),
        ('unknown-supplier-choice', case(left + right, left_body=choice.replace(b'ControlFlowCleanup', b'Unknown')), (2, prelude)),
        ('invalid-product', case(choice + left + right, entry=invalid_entry), (1, b'true')),
    ]:
        wire, roots, _, _ = packet
        arena = wire[-int.from_bytes(wire[32:36], 'little'):]
        expected = 42 if refused is None else b'\0' + struct.pack('<II', refused[0], arena.index(refused[1]))
        yield 'build-root-profile-' + name, wire, roots, expected

    # A Build-only dependency trait can be absent from the entry's Product
    # demand. Its checked selection still carries a conformance obligation.
    checked_trait = b'public trait Checks { machine exercise(); }'
    register_group = b'_ = builder.tests.group::<|checks|::Checks::exercise>();'
    for name, group in [('external-unselected', b''), ('external-reached', register_group)]:
        wire, roots, _, _ = case(left + right + group, left_source=checked_trait,
                                 entry=b'public machine entry_start()->u8 {42}',
                                 build_uses=b'use {left}/one.omg as checks;')
        arena = wire[-int.from_bytes(wire[32:36], 'little'):]
        outcome = 42
        if group:
            at = arena.index(checked_trait) + checked_trait.index(b'trait')
            outcome = b'\0' + struct.pack('<II', 2, at)
        yield 'test-group-' + name, wire, roots, outcome

    # Keep all four selections. Repeating the first Build after other
    # suppliers must fail framing even if no selection names the copy.
    wire, roots, _, _ = case(left + right)
    size, count = struct.unpack_from('<II', wire, 32)
    end = len(wire) - size
    first = end - 20 * count
    duplicate = wire[:36] + struct.pack('<I', count + 1) + wire[40:end] + wire[first:first + 20] + wire[end:]
    yield 'interleaved-duplicate-build-file', duplicate, roots, b'\0\3\0\0\0'

    wire, roots, _, _ = case(registration('interpreter', '../left') + right)
    yield 'build-receipt-named-interpreter', wire, roots, 42

    source = b'let origin: Source = Source::Path {location:"../left"};'
    describe = b'let specification: DependencyDescription = |dependency|::from_source(origin);'
    install = b'_ = Build::dependency(builder, specification);'
    indirect = source + describe + install
    bundled = (b'let specification: DependencyDescription = '
               b'|dependency|::from_source(Source::Bundled {name:"left"});' + install)
    toolchain = [PACKAGES[0], ('left', 2), *PACKAGES[2:]]
    both = bundled + bundled.replace(b'left', b'right').replace(b'specification', b'second')
    installed = [PACKAGES[0], ('left', 2), ('right', 3), PACKAGES[3]]
    # The relative spelling exceeds the old 4096-byte construction buffer.
    deep = 'segment/' * 512 + 'left'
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
        ('system-and-ordinary-bundle', case(both, packages=installed), 42),
        ('two-ordinary-bundles', case(both, packages=[PACKAGES[0], ('left', 3), *installed[2:]]), 42),
        ('missing-ordinary-bundle', case(both, packages=toolchain), None),
        ('wrong-provider-role', case(bundled + right), None),
        ('wrong-provider-name', case(bundled.replace(b'"left"', b'"right"') + right, packages=toolchain), None),
        ('helper-local', case(right + b'resolve(builder);', helper=b'machine resolve(builder:@mutable BuildPlan){' + indirect + b'}'), 42),
        ('helper-capture', case(source + describe + right + b'resolve(builder);',
            helper=b'machine resolve(builder:@mutable BuildPlan){' + install + b'}'), None),
        ('reused-registration', case(left + b'_ = first;' + right), 42),
        ('duplicate-descriptor', case(indirect + install), None),
        ('two-paths', case(left + right), 42),
        ('reversed-paths', case(right + left), 42),
        ('ancestor-and-child', case(registration('first', '..') + registration('second', 'child'),
                                    roots=b'pkg/app\0pkg\0pkg/app/child\0pkg/core\0'), 42),
        ('nested-siblings', case(registration('first', '../../apps/left') + registration('second', '../../right'),
                                 roots=b'pkg/app/sub\0pkg/apps/left\0pkg/right\0pkg/core\0'), 42),
        ('long-relative-path', case(registration('first', '../' + deep) + right,
                                    roots=ROOTS.replace(b'pkg/left', b'pkg/' + deep.encode())), 42),
        ('partial-component', case(registration('first', 's/left') + right,
                                   roots=ROOTS.replace(b'pkg/left', b'pkg/apps/left')), None),
        ('path-extra-slash', case(registration('first', '../left/') + right), None),
        ('path-missing-slash', case(registration('first', '..left') + right), None),
        ('missing-path', case(left), None),
        ('duplicate-path', case(left + registration('second', '../left')), None),
        ('unknown-path', case(left + registration('second', '../other')), None),
        ('shadowed-registration', case(left + registration('first', '../right')), None),
        ('unused-helper', case(left, helper=b'machine unused(builder:@mutable BuildPlan){' + right + b'}'), None),
        # app, left and core share a bucket. The last root must not
        # repeat the first even with a different root between them.
        ('duplicate-first-root', case(left + right, roots=ROOTS.replace(b'pkg/core', b'pkg/app')), None),
        ('duplicate-roots', case(left + right, roots=ROOTS.replace(b'pkg/right', b'pkg/left')), None),
        ('unregistered-package', case(left, edges=EDGES[:1]), None),
        ('leaf-registration', case(left + right, left_body=left), None),
    ]:
        wire, roots, _, build_start = data
        yield name, wire, roots, status if status is not None else b'\0' + struct.pack('<II', 2, build_start)
    audit = b'public boundary trait Audit {} public boundary trait Other {}'
    used = audit + b' public machine one()->u8 reaches Audit {42}'
    unused = audit + b' public machine one()->u8 {42} public machine spare()->u8 reaches Audit {17}'
    app = main.replace(b'machine entry_start()->u8', b'machine entry_start()->u8 reaches |one|::Audit')
    reflection = b'Build::service::<|perms|::Audit>(builder)'
    allowed = b'let allowed: [BoundaryServiceReference; 1] = [' + reflection + b'];'
    add = b'_ = |dependency|::add(builder, specification, @allowed[..]);'
    grant = source + describe + allowed + add
    def scoped(registrations, *, product=used, entry=app, right_product=b'public machine two(value:u8)->u8 {value}', extra_uses=b''):
        return case(registrations, left_source=product, right_source=right_product, entry=entry,
                    build_uses=b'use {left}/one.omg as perms;' + extra_uses)
    inherited = used.replace(b'trait Other {}', b'trait Other: Audit {}')
    right_audit = b'public boundary trait Audit {} public machine two(value:u8)->u8 reaches Audit {value}'
    both_app = app.replace(b'reaches |one|::Audit', b'reaches |one|::Audit, |two|::Audit')
    # Each edge selects an identity from its supplier even when the name agrees.
    right_grant = grant.replace(b'../left', b'../right').replace(b'origin', b'right_origin').replace(
        b'specification', b'right_specification').replace(b'allowed', b'right_allowed').replace(b'|perms|', b'|other|')
    def independent(right_registration):
        return scoped(grant + right_registration, entry=both_app, right_product=right_audit,
                      extra_uses=b'use {right}/two.omg as other;')
    for name, packet, expected in [
        ('granted-edge', scoped(grant + right), 42),
        ('empty-used-edge', scoped(left + right), b'|one|::one()'),
        ('empty-add', scoped(source + describe + b'_ = |dependency|::add(builder, specification);' + right), b'|one|::one()'),
        ('unused-export', scoped(left + right, product=unused, entry=main), 42),
        ('wrong-service', scoped(grant.replace(b'::Audit>', b'::Other>') + right), b'|one|::one()'),
        ('repeated-service', scoped(grant.replace(b'; 1]', b'; 2]').replace(b'[' + reflection + b']',
                                                   b'[' + reflection + b', ' + reflection + b']') + right), 42),
        ('both-edges-granted', independent(right_grant), 42),
        ('second-edge-empty', independent(right), b'|two|::two('),
        ('same-name-different-supplier', independent(right_grant.replace(b'|other|', b'|perms|')), b'|two|::two('),
        ('child-grant-covers-parent', scoped(grant.replace(b'::Audit>', b'::Other>') + right, product=inherited), 42),
        ('parent-grant-excludes-child', scoped(grant + right, product=inherited.replace(b'reaches Audit', b'reaches Other'),
                                                entry=app.replace(b'::Audit', b'::Other')), b'|one|::one()'),
        ('reachable-helper', scoped(grant + right, product=used.replace(b'{42}', b'{inner()} machine inner()->u8 reaches Audit {42}')), 42),
        ('unused-consumer', scoped(left + right, entry=main.replace(b'|one|::one()', b'42')
                                   + b' machine dormant()->u8 reaches |one|::Audit {|one|::one()}'), 42),
        ('wrong-array-length', scoped(grant.replace(b'; 1]', b'; 2]') + right), None),
        ('mutable-ceiling-borrow', scoped(grant.replace(b'@allowed', b'@mutable allowed') + right), None),
        ('missing-service', scoped(grant.replace(b'::Audit>', b'::Missing>') + right), b'|perms|::Missing>'),
        ('private-deferred-service', scoped(grant + right, entry=main, product=b'boundary trait Audit {} public machine one()->u8 {42}'), b'|perms|::Audit>'),
        ('ordinary-machine-as-service', scoped(grant.replace(b'::Audit>', b'::one>') + right), b'|perms|::one>'),
    ]:
        wire, roots, _, build_start = packet
        size, = struct.unpack_from('<I', wire, 32)
        arena = wire[-size:]
        if isinstance(expected, bytes):
            expected = b'\0' + struct.pack('<II', 1, arena.index(expected))
        elif expected is None:
            expected = b'\0' + struct.pack('<II', 2, arena.index(b'use {left}/one.omg as perms;'))
        yield name, wire, roots, expected
    # A Build may describe an unavailable supplier service before registering
    # the dependency. A reached descriptor must rejoin its Product declaration
    # even if unused. An uncalled helper never issues that descriptor.
    missing = allowed.replace(b'::Audit>', b'::Absent>')
    service_use = b'use {left}/one.omg as perms;'
    for name, active, helper, expected in [
        ('unused-deferred-service', allowed, b'', 42),
        ('reached-missing-deferred-service', missing, b'', b'|perms|::Absent>'),
        ('inactive-missing-deferred-service', b'', b'machine unused(builder:@mutable BuildPlan){' + missing + b'}', 42),
    ]:
        wire, roots, _, _ = case(left + right + active, helper=helper, left_source=unused, build_uses=service_use)
        if isinstance(expected, bytes):
            arena = wire[-struct.unpack_from('<I', wire, 32)[0]:]
            expected = b'\0' + struct.pack('<II', 1, arena.index(expected))
        yield name, wire, roots, expected
    wire, roots, entry_start, _ = case(left + right, entry=b'\x00')
    yield 'invalid-product', wire, roots, b'\0' + struct.pack('<II', 1, entry_start)

    # Demand-driven dependency loading under validation_subjects.md:
    # unreferenced dependency files (including full-Omega syntax outside the
    # Epsilon subset) stay out of both Build and Product checking, while unused
    # subject files and demanded dependency files are still checked in full.
    def with_extra(extra_units, extra_paths, *, left_source=b'public machine one()->u8 {42}',
                   build_uses=b'', registrations=left + right, app_helper=b'',
                   left_build_uses=b'', left_build_body=b''):
        units = [(0, main), (1, left_source), (2, b'public machine two(value:u8)->u8 {value}'), *extra_units]
        paths = ['main.omg', 'one.omg', 'two.omg', *extra_paths]
        files = [(0, 'build.omg', build_uses + prelude + registrations + b'}' + app_helper),
                 (1, 'build.omg', left_build_uses + b'machine build(builder:@mutable BuildPlan){'
                  b'builder.product=BuildProduct::Package{name:"left"};' + left_build_body + b'}'),
                 (2, 'build.omg', b'machine build(builder:@mutable BuildPlan){builder.product=BuildProduct::Package{name:"right"};}'),
                 (3, 'defaults/build.omg', default)]
        wire, _, _, rows = encode(PACKAGES, EDGES, units, 0, b'entry_start',
                                  paths=paths, build_sources=files,
                                  build_entries=[(i, i) for i in range(len(PACKAGES))])
        return wire, ROOTS, rows

    # The application runs before its suppliers. A later Build with no
    # selections must preserve both earlier choices and the emitted target.
    clock = (b'public boundary trait Clock {machine now()->u8 reaches none;} '
             b'public LocalClock satisfies Clock {machine now()->u8 reaches none{42}} '
             b'public Alternate satisfies Clock {machine now()->u8 reaches none{43}}')
    use_clock = b'use {left}/clock.omg;'
    select_clock = b'Build::select_provider::<|clock|::Clock,|clock|::LocalClock>(builder,alpha_bootstrap);'
    alternate_clock = select_clock.replace(b'LocalClock', b'Alternate')
    hosted_clock = alternate_clock.replace(b'alpha_bootstrap', b'linux_arm64')
    for name, root_choice, child_choice, expected in [
        ('root', select_clock, b'', 42),
        ('supplier', b'', alternate_clock, 43),
        ('distinct-targets', hosted_clock, select_clock, 42),
        ('duplicate', select_clock, alternate_clock, None),
    ]:
        imports = use_clock if root_choice else b''
        wire, roots, _ = with_extra(
            [(1, clock)], ['clock.omg'],
            left_source=b'use clock.omg;public machine one()->u8 reaches none{ |clock|::Clock::now() }',
            build_uses=imports, registrations=left + right + root_choice,
            left_build_uses=b'use clock.omg;' if child_choice else b'', left_build_body=child_choice)
        if expected is None:
            arena = wire[-int.from_bytes(wire[32:36], 'little'):]
            expected = b'\0' + struct.pack('<II', 2, arena.index(imports + prelude))
        yield 'deployment-provider-' + name, wire, roots, expected

    # A supplier may register a test from its own Product even if the
    # consumer never imports that file. Check the entire selected trait.
    for name, declaration, operation, failure in [
        ('plain', checked_trait, register_group, None),
        ('trap', checked_trait.replace(b'();', b'() crashes? Trap;'), register_group, None),
        ('additional-member', checked_trait.replace(b'}', b'machine other(); }'), register_group, b'trait'),
        ('parameter', checked_trait.replace(b'()', b'(value:u8)'), register_group, b'trait'),
        ('result', checked_trait.replace(b'()', b'()->u8'), register_group, b'trait'),
        ('empty-reach', checked_trait.replace(b'();', b'() reaches none;'), register_group, None),
        ('trap-empty-reach', checked_trait.replace(b'();', b'() crashes? Trap reaches none;'), register_group, None),
        ('repeated-reach', checked_trait.replace(b'();', b'() reaches none reaches none;'), register_group, b'trait'),
        ('mixed-reach', checked_trait.replace(b'();', b'() reaches none + Clock;'), register_group, b'trait'),
        ('unsupported-effect', checked_trait.replace(b'();', b'() reaches Clock;'), register_group, b'trait'),
        ('missing', checked_trait, register_group.replace(b'exercise', b'missing'), b'|checks|'),
        ('duplicate', checked_trait, register_group * 2, b'builder.tests.group'),
        ('adapter', checked_trait + b' public machine setup(){}',
         register_group.replace(b'exercise>', b'exercise, |checks|::setup>'), b'trait'),
    ]:
        wire, roots, _ = with_extra([(1, declaration)], ['checks.omg'],
                                    left_build_uses=b'use checks.omg;', left_build_body=operation)
        arena = wire[-int.from_bytes(wire[32:36], 'little'):]
        expected = 42
        if failure is not None:
            expected = b'\0' + struct.pack('<II', 2 if failure == b'trait' else 1, arena.rindex(failure))
        yield 'test-group-supplier-' + name, wire, roots, expected

    # A test-only adapter stays inert. Resolve its static callback and
    # compare the actual declaration identities, argument modes and effects.
    contract = (b'public data Buffer { value:u8; } public data Other { value:u8; } '
                b'public trait Checks { machine exercise(buf:@mutable Buffer) crashes? Trap; } ')
    callback = b'public data Action = machine(buf:@mutable Buffer) crashes? Trap; '
    adapter = (b'public machine setup<const Test: Action>() crashes? Trap { '
               b'mutable buf:Buffer; Test(@mutable buf); }')
    operation = register_group.replace(b'exercise>', b'exercise, |checks|::setup>')
    for name, alias, setup, supported in [
        ('local', callback, adapter, True),
        ('type', callback.replace(b'Buffer', b'Other'), adapter, False),
        ('mode', callback.replace(b'@mutable ', b'@'), adapter, False),
        ('effect', callback.replace(b' crashes? Trap', b''), adapter, False),
        ('ceiling', callback, adapter.replace(b' crashes? Trap', b''), False),
        ('unbound', callback, adapter.replace(b'<const Test: Action>', b''), False),
        ('noncallable', b'public data Action = u8; ', adapter, False),
        ('ordinary-argument', callback, adapter.replace(b'>()', b'>(extra:u8)'), False),
    ]:
        declaration = contract + alias + setup
        wire, roots, _ = with_extra([(1, declaration)], ['checks.omg'],
                                    left_build_uses=b'use checks.omg;', left_build_body=operation)
        arena = wire[-int.from_bytes(wire[32:36], 'little'):]
        expected = 42 if supported else b'\0' + struct.pack('<II', 2, arena.rindex(b'trait'))
        yield 'test-group-supplier-fixture-' + name, wire, roots, expected

    # Importing a supplier file does not demand every declaration. Calling
    # its satisfying machine does, and must still check the reach ceiling.
    limited = checked_trait.replace(b'();', b'() reaches none;')
    implementation = (b'use checks.omg; machine test() satisfies |checks|::Checks::exercise {} '
                      b'public machine one()->u8 {test(); 42}')
    service = b' public boundary trait Audit {} machine record() reaches Audit {}'
    for name, declaration, caller, failure in [
        ('unused', limited, b'use checks.omg; public machine one()->u8 {42}', None),
        ('plain', checked_trait, implementation, None),
        ('ceiling', limited, implementation, None),
        ('explicit-empty', limited, implementation.replace(b'exercise {}', b'exercise reaches none {}'), None),
        ('authored-service', limited, implementation.replace(b'exercise {}', b'exercise reaches Audit {}') + service, b'test()'),
        ('inferred-service', limited, implementation.replace(b'exercise {}', b'exercise {record();}') + service, b'record();'),
    ]:
        wire, roots, rows = with_extra([(1, declaration)], ['checks.omg'], left_source=caller,
                                      left_build_uses=b'use checks.omg;', left_build_body=register_group)
        expected = 42 if failure is None else b'\0' + struct.pack('<II', 1, rows[1][1] + caller.index(failure))
        yield 'test-group-supplier-product-' + name, wire, roots, expected

    unsupported_dep = b'public proposition unused_fact(port: u16, byte: u8);'
    broken_unit = b'public machine wrong()->u8{true}'
    wire, roots, _ = with_extra([(1, unsupported_dep)], ['extra.omg'])
    yield 'unreferenced-dependency-skipped', wire, roots, 42
    wire, roots, _ = with_extra([(3, unsupported_dep)], ['extra.omg'])
    yield 'unreferenced-core-skipped', wire, roots, 42
    wire, roots, rows = with_extra([(1, broken_unit)], ['extra.omg'],
                                   left_source=b'use extra.omg; public machine one()->u8 {|extra|::wrong()}')
    yield 'demanded-dependency-checked', wire, roots, b'\0' + struct.pack('<II', 1, rows[3][1] + broken_unit.index(b'true'))
    # Keep the original capture order and a full body for every dependency
    # file. The imported leaf and its unused, ill-typed neighbor both follow
    # ordinal 511. The same leaf path in another supplier has different bytes.
    capture = [(3, f'public const filler_{i}: u8 = {i % 256};'.encode()) for i in range(509)]
    paths = [f'filler_{i}.omg' for i in range(509)]
    capture += [(2, b'public machine value()->u8 {17}'), (1, b'public machine value()->u8 {42}'), (1, broken_unit)]
    paths += ['late.omg', 'late.omg', 'broken.omg']
    for name, imported, expected in [
        ('wide-capture-import', b'public machine one()->u8 {|late|::value()}', 42),
        ('wide-capture-invalid-import', b'use broken.omg; public machine one()->u8 {|broken|::wrong()}', None),
    ]:
        wire, roots, rows = with_extra(capture, paths, left_source=b'use late.omg; ' + imported)
        if expected is None:
            expected = b'\0' + struct.pack('<II', 1, rows[-1][1] + broken_unit.index(b'true'))
        yield name, wire, roots, expected

    # Four Build files leave room for 16,380 Product files. Resolve the
    # final Product descriptor and keep the original diagnostic coordinate.
    filler = [(3, f'public const unused_{i}: u8 = 7;'.encode()) for i in range(16376)]
    names = [f'unused_{i}.omg' for i in range(len(filler))]
    for name, value in [('full-source-table', b'42'), ('full-source-table-invalid', b'true')]:
        leaf = b'public machine value()->u8 {' + value + b'}'
        wire, roots, rows = with_extra(filler + [(1, leaf)], names + ['late.omg'],
                                       left_source=b'use late.omg; public machine one()->u8 {|late|::value()}')
        expected = 42 if value == b'42' else b'\0' + struct.pack('<II', 1, rows[-1][1] + leaf.index(value))
        yield name, wire, roots, expected

    # Force the ordinary per-file directory path. Neither extra subject file is
    # a Build import; Product checking still admits all its declarations.
    bulk = [(0, constants(0).encode()), (0, constants(250).encode())]
    wire, roots, _ = with_extra(capture + bulk, paths + ['constants_a.omg', 'constants_b.omg'],
                                left_source=b'use late.omg; public machine one()->u8 {|late|::value()}')
    yield 'wide-capture-retained-import', wire, roots, 42

    # Demand all 604 files. The two constant files exhaust the pooled
    # expression table. The last supplier must still load by its original
    # ordinal after every intervening subject file has retained its syntax.
    subject = [(0, f'const local_{i}: u8 = 7;'.encode()) for i in range(598)]
    subject_paths = [f'local_{i}.omg' for i in range(len(subject))]
    for name, value in [('retained-product-files', b'42'), ('retained-product-files-invalid', b'true')]:
        leaf = b'public machine value()->u8 {' + value + b'}'
        wire, roots, rows = with_extra(bulk + subject + [(1, leaf)],
                                       ['constants_a.omg', 'constants_b.omg', *subject_paths, 'late.omg'],
                                       left_source=b'use late.omg; public machine one()->u8 {|late|::value()}')
        expected = 42 if value == b'42' else b'\0' + struct.pack('<II', 1, rows[-1][1] + leaf.index(value))
        yield name, wire, roots, expected

    wire, roots, _ = with_extra(capture, paths, registrations=left,
                                left_source=b'use late.omg; public machine one()->u8 {|late|::value()}')
    arena_size, = struct.unpack_from('<I', wire, 32)
    build_start = wire[-arena_size:].index(prelude)
    yield 'wide-capture-unregistered-edge', wire, roots, b'\0' + struct.pack('<II', 2, build_start)

    mixed_dep = (
        b'public domain<T> T::CustomPolicy; '
        b'trait HelperTrait { machine tag() -> u8; } '
        b'public data Scoped<\'a> { ptr: @\'a u8; } '
        b'public machine generic_helper<T>(x: T) -> T { x } '
        b'public machine unused_broken()->u8 { true } '
        b'public machine one()->u8 { 42 }'
    )
    wire, roots, _ = with_extra([], [], left_source=mixed_dep)
    yield 'unreferenced-dependency-declarations-deferred', wire, roots, 42
    wire, roots, rows = with_extra([(1, b'public machine unsupported_dep()->u8 stack 64 bytes { 1 }')], ['extra.omg'],
                                   left_source=b'use extra.omg; public machine one()->u8 {|extra|::unsupported_dep()}')
    yield 'demanded-unsupported-dependency-refused', wire, roots, b'\0' + struct.pack('<II', 2, rows[3][1] + b'public machine unsupported_dep()->u8 '.index(b'public') + len(b'public machine unsupported_dep()->u8 '))
    subject_trait = b'trait SubjectTrait { machine tag() -> u8; }'
    wire, roots, _ = with_extra([(0, subject_trait)], ['unused.omg'])
    yield 'unused-subject-trait', wire, roots, 42
    # A concrete requirement is supported. A generic one still needs checking even if unused.
    generic_trait = subject_trait.replace(b'SubjectTrait', b'SubjectTrait<T>')
    wire, roots, rows = with_extra([(0, generic_trait)], ['unused.omg'])
    yield 'unused-subject-trait-refused', wire, roots, b'\0' + struct.pack('<II', 2, rows[3][1])
    wire, roots, rows = with_extra([(0, broken_unit)], ['unused.omg'])
    yield 'unused-subject-checked', wire, roots, b'\0' + struct.pack('<II', 1, rows[3][1] + broken_unit.index(b'true'))
    wire, roots, rows = with_extra([(1, b'\x00')], ['extra.omg'], build_uses=b'use {left}/extra.omg;')
    yield 'build-imported-dependency-checked', wire, roots, b'\0' + struct.pack('<II', 1, rows[3][1])
    non_host_dep = (b'public boundary trait GenericService<T> { machine op(x: T) -> T; } '
                    b'public boundary machine extra_op(x: u8) -> u8; '
                    b'trait Marker { machine tag() -> u8; } '
                    b'public Impl satisfies Marker { machine tag() -> u8 { 1 } }')
    wire, roots, _ = with_extra([(1, non_host_dep)], ['extra.omg'], build_uses=b'use {left}/extra.omg;')
    yield 'build-defers-non-host-dependency-surfaces', wire, roots, 42
    dup_service = b'public boundary trait Dup<T> {} public boundary trait Dup<U> {}'
    wire, roots, rows = with_extra([(1, dup_service)], ['extra.omg'], build_uses=b'use {left}/extra.omg;')
    arena_size, = struct.unpack_from('<I', wire, 32)
    dup_build_start = wire[-arena_size:].index(b'use {left}/extra.omg;')
    yield 'build-rejects-duplicate-non-host-service', wire, roots, b'\0' + struct.pack('<II', 2, dup_build_start)

    # Package Build operations used by bundled system/build.omg:
    # Build::enable_unsafe, hosted Build::bind_native (UEFI tables are in service_reach),
    # non-terminal Build::select_provider, and same-package deferred helpers.
    pkg_surfaces = (
        b'public boundary trait Unsafe {} '
        b'public boundary trait ForeignCodeExecution: Unsafe {} '
        b'public boundary trait ThreadEntry { machine run() -> u8 reaches ForeignCodeExecution; } '
        b'public WorkerEntry satisfies ThreadEntry { machine run() -> u8 reaches ForeignCodeExecution { 1 } } '
        b'public boundary trait NativeIo { '
        b'machine ping() -> u8 reaches ForeignCodeExecution; '
        b'machine spawn<const Entry: ThreadEntry::run>() -> u8 reaches ForeignCodeExecution; } '
        b'public boundary trait Clock { machine now() -> u8 reaches Clock; } '
        b'public boundary trait Other { machine id() -> u8 reaches Other; } '
        b'public LocalClock satisfies Clock { machine now() -> u8 reaches Clock { 1 } } '
        b'public OtherImpl satisfies Other { machine id() -> u8 reaches Other { 2 } }'
    )
    # Use the actual core locator types so a malformed binding cannot mask
    # a failure to check the requirement, target, or helper owner.
    binding_path = 'process/external_binding.omg'
    declarations = (ROOT / 'source/library/core' / binding_path).read_bytes()
    declarations = declarations[declarations.index(b'public data DllImport<'):
                                declarations.index(b'public data ForeignExport<')]
    native_units = [(1, pkg_surfaces), (3, declarations)]
    native_paths = ['extra.omg', binding_path]
    native_uses = b'use extra.omg; use {omega}/language/core/process/external_binding.omg as link; '
    ping = b'Build::bind_native::<|extra|::NativeIo::ping>(builder, linux_x86_64, |link|::ForeignBinding::Syscall{number:0});'
    spawn = ping.replace(b'::ping>', b'::spawn<|extra|::WorkerEntry::run>>')
    hosted_helper = (native_uses + b'machine configure_hosted(builder: @mutable BuildPlan) { '
                     + ping.replace(b'linux_x86_64', b'linux_arm64') + b'}')
    alpha_helper = hosted_helper.replace(b'linux_arm64', b'alpha_bootstrap')
    def pkg_build_case(left_body, *, extra_units=None, extra_paths=None,
                       left_uses=b'use extra.omg;', app_uses=b'', app_extra=b'', app_helper=b''):
        eu = [(1, pkg_surfaces)] if extra_units is None else extra_units
        ep = ['extra.omg'] if extra_paths is None else extra_paths
        wire, roots, _ = with_extra(eu, ep, build_uses=app_uses,
                                    registrations=left + right + app_extra, app_helper=app_helper,
                                    left_build_uses=left_uses, left_build_body=left_body)
        size, = struct.unpack_from('<I', wire, 32)
        return wire, roots, wire[-size:].index(app_uses + prelude)

    wire, roots, _ = pkg_build_case(
        b'Build::enable_unsafe::<|extra|::ForeignCodeExecution>(builder); '
        + ping + spawn
        + b'Build::bind_native::<|extra|::NativeIo::ping>(builder, windows_x86_64, '
        b'|link|::ForeignBinding::DllImport{import:|link|::DllImport::PeByName{library:"io.dll",export:"ping"}}); '
        b'Build::select_provider::<|extra|::Clock, |extra|::LocalClock>(builder, alpha_bootstrap); '
        b'Build::select_provider::<|extra|::Clock, |extra|::LocalClock>(builder, linux_x86_64); '
        b'|bindings|::configure_hosted(builder);',
        extra_units=[*native_units, (1, hosted_helper)],
        extra_paths=[*native_paths, 'bindings.omg'],
        left_uses=native_uses + b'use bindings.omg;',
    )
    yield 'build-package-system-operations', wire, roots, 42

    # Keep both requirements in the subject package. Only the provider
    # declarations come from the supplier, through a Build-only import.
    checks = checked_trait + b' public trait PeerChecks { machine exercise(); }'
    clocks = pkg_surfaces + b' public SecondClock satisfies Clock { machine now() -> u8 reaches Clock { 2 } }'
    group = b'let host_tests: TestGroup = builder.tests.group::<|checks|::Checks::exercise>();'
    peer = b'let peer_tests: TestGroup = builder.tests.group::<|checks|::PeerChecks::exercise>();'
    select = b'Build::select_provider::<|extra|::Clock, |extra|::LocalClock>(builder, linux_x86_64, host_tests);'
    alternate = select.replace(b'LocalClock', b'SecondClock')
    mismatch = select.replace(b'LocalClock', b'OtherImpl')
    for name, body, inactive, accepted in [
        ('isolated', select.replace(b', host_tests', b'') + group + alternate
         + peer + select.replace(b'host_tests', b'peer_tests'), b'', True),
        ('distinct-target', group + select + select.replace(b'linux_x86_64', b'linux_arm64'), b'', True),
        ('distinct-service', group + select + mismatch.replace(b'::Clock,', b'::Other,'), b'', True),
        ('inactive', group + select, group + select, True),
        ('missing-handle', select, b'', False),
        ('forward-handle', select + group, b'', False),
        ('wrong-handle', select.replace(b'host_tests', b'first'), b'', False),
        ('mismatch', group + mismatch, b'', False),
        ('inactive-mismatch', group + select, group + mismatch, False),
        ('duplicate', group + select + alternate, b'', False),
        ('hidden-target', group + b'let linux_x86_64: Source = Source::Bundled {name:"system"};'
         + select, b'', False),
    ]:
        helper = b'machine unused(builder:@mutable BuildPlan){' + inactive + b'}' if inactive else b''
        wire, roots, bstart = pkg_build_case(
            b'', extra_units=[(1, clocks), (0, checks)], extra_paths=['extra.omg', 'checks.omg'],
            left_uses=b'', app_uses=b'use {left}/extra.omg; use checks.omg;', app_extra=body, app_helper=helper)
        expected = 42 if accepted else b'\0' + struct.pack('<II', 2, bstart)
        yield 'build-group-provider-' + name, wire, roots, expected

    for name, body, eu, ep, lu, au, ae in [
        ('build-rejects-enable-unsafe-root',
         b'Build::enable_unsafe::<|extra|::Unsafe>(builder);',
         None, None, b'use extra.omg;', b'', b''),
        ('build-rejects-bind-native-alpha',
         ping.replace(b'linux_x86_64', b'alpha_bootstrap'),
         native_units, native_paths, native_uses, b'', b''),
        ('build-rejects-unchecked-wasm-native-locator',
         b'Build::bind_native::<|extra|::NativeIo::ping>(builder, wasm32_wasi, 0);',
         None, None, b'use extra.omg;', b'', b''),
        ('build-rejects-bind-native-missing-method',
         ping.replace(b'::ping>', b'::missing>'),
         native_units, native_paths, native_uses, b'', b''),
        ('build-rejects-bind-native-generic-non-generic',
         spawn.replace(b'::spawn<', b'::ping<'),
         native_units, native_paths, native_uses, b'', b''),
        ('build-rejects-bind-native-generic-alpha',
         spawn.replace(b'linux_x86_64', b'alpha_bootstrap'),
         native_units, native_paths, native_uses, b'', b''),
        ('build-native-target-hidden-by-local',
         b'let linux_x86_64: Source = Source::Bundled {name:"system"};' + ping,
         native_units, native_paths, native_uses, b'', b''),
        ('build-rejects-duplicate-other-provider',
         b'Build::select_provider::<|extra|::Clock, |extra|::LocalClock>(builder, linux_x86_64);'
         b'Build::select_provider::<|extra|::Clock, |extra|::LocalClock>(builder, linux_x86_64);',
         None, None, b'use extra.omg;', b'', b''),
        ('build-rejects-mismatched-other-provider',
         b'Build::select_provider::<|extra|::Clock, |extra|::OtherImpl>(builder, linux_x86_64);',
         None, None, b'use extra.omg;', b'', b''),
        ('build-rejects-alpha-in-deferred-helper',
         b'|bindings|::configure_hosted(builder);',
         [*native_units, (1, alpha_helper)], [*native_paths, 'bindings.omg'],
         b'use extra.omg; use bindings.omg;', b'', b''),
        ('build-rejects-cross-package-helper',
         b'',
         [*native_units, (1, hosted_helper)], [*native_paths, 'bindings.omg'],
         b'use extra.omg;', b'use {left}/bindings.omg;', b'|bindings|::configure_hosted(builder);'),
    ]:
        wire, roots, bstart = pkg_build_case(body, extra_units=eu, extra_paths=ep,
                                             left_uses=lu, app_uses=au, app_extra=ae)
        yield name, wire, roots, b'\0' + struct.pack('<II', 2, bstart)

    # File-selected core numeric_policy domains (|numeric_policy|::Wrapping and
    # |numeric_policy|::Trapping) resolve only to core/numeric/numeric_policy.omg.
    policy_core, integer = numeric_policy_sources()
    policy_entry = (
        b'use {left}/one.omg; use {right}/two.omg; '
        b'use {omega}/language/core/numeric/numeric_policy.omg; '
        b'public machine entry_start()->u8 { '
        b'let a: u64 in |numeric_policy|::Wrapping = (|one|::one() as u64) as + |numeric_policy|::Wrapping; '
        b'let b: u64 = ((a + 1) - 1) as - |numeric_policy|::Wrapping; '
        b'transition b == 42 { true -> |two|::two(42), _ -> |two|::two(0) } }'
    )
    units_ok = [(0, policy_entry), (1, b'public machine one()->u8 {42}'),
                (2, b'public machine two(value:u8)->u8 {value}'), (3, policy_core), (3, integer)]
    files_ok = [(0, 'build.omg', prelude + left + right + b'}'),
                (1, 'build.omg', b'machine build(builder:@mutable BuildPlan){builder.product=BuildProduct::Package{name:"left"};}'),
                (2, 'build.omg', b'machine build(builder:@mutable BuildPlan){builder.product=BuildProduct::Package{name:"right"};}'),
                (3, 'defaults/build.omg', default)]
    wire, _, _, _ = encode(PACKAGES, EDGES, units_ok, 0, b'entry_start',
                           paths=['main.omg', 'one.omg', 'two.omg', 'numeric/numeric_policy.omg', 'numeric/integer.omg'],
                           build_sources=files_ok, build_entries=[(i, i) for i in range(len(PACKAGES))])
    yield 'file-selected-numeric-policy-wrapping', wire, ROOTS, 42

    bad_policy_entry = (
        b'use {left}/one.omg; use {right}/two.omg; '
        b'public machine entry_start()->u8 { '
        b'let b: u64 = (((|one|::one() as u64) as + |one|::Wrapping) as - |one|::Wrapping); '
        b'transition b == 42 { true -> |two|::two(42), _ -> |two|::two(0) } }'
    )
    units_bad = [(0, bad_policy_entry), (1, b'public machine one()->u8 {42}'),
                 (2, b'public machine two(value:u8)->u8 {value}')]
    wire, _, _, rows = encode(PACKAGES, EDGES, units_bad, 0, b'entry_start',
                              paths=['main.omg', 'one.omg', 'two.omg'],
                              build_sources=files_ok, build_entries=[(i, i) for i in range(len(PACKAGES))])
    yield 'non-core-numeric-policy-refused', wire, ROOTS, b'\0' + struct.pack('<II', 2, rows[0][1] + bad_policy_entry.rindex(b'|one|::Wrapping'))

    # Unsigned division/modulo (including bit-63-set u64 operands and nonzero
    # divisor obligations) and proved i32/u8 narrowing casts.
    arith_entry = (
        b'use {left}/one.omg; use {right}/two.omg; '
        b'machine narrow_i32(v: i32)->u8 requires v >= 0 && v <= 255 { v as u8 } '
        b'machine narrow_u64(code: u64)->i32 requires code <= 255 { code as i32 } '
        b'machine div_var(x: u64, d: u64)->u64 requires d >= 1 { x / d } '
        b'machine mod_var(x: u64, d: u64)->u64 requires d >= 1 { x % d } '
        b'public machine entry_start()->u8 { '
        b'let big: u64 = 18446744073709551615; '
        b'let q_big: u64 = big / 256; '
        b'let r_big: u8 = (big % 256) as u8; '
        b'let q_hi: u64 = big / 9223372036854775808; '
        b'let r_hi: u64 = big % 9223372036854775808; '
        b'let q_var: u64 = div_var(1000042, 1000000); '
        b'let r_var: u64 = mod_var(1000042, 1000000); '
        b'let s: i32 = narrow_u64(r_var % 256); '
        b'let b: u8 = narrow_i32(42); '
        b'let ok: bool8 = (q_big == 72057594037927935) && (r_big == 255) && '
        b'(q_hi == 1) && (r_hi == 9223372036854775807) && (q_var == 1) && (r_var == 42) && (s == 42) && (b == 42); '
        b'transition ok { true -> |two|::two(|one|::one()), _ -> |two|::two(0) } }'
    )
    wire, roots, _, _ = case(left + right, entry=arith_entry)
    yield 'unsigned-div-mod-and-narrow-casts', wire, roots, 42

    for cname, body, code, marker in [
        ('unsigned-div-zero-rejected',
         b'use {left}/one.omg; use {right}/two.omg; '
         b'public machine entry_start()->u8 { let x: u64 = 10 / 0; |two|::two(|one|::one()) }',
         1, b'/ 0'),
        ('unsigned-mod-unproved-divisor-refused',
         b'use {left}/one.omg; use {right}/two.omg; '
         b'machine f(x: u64, d: u64)->u64 { x % d } '
         b'public machine entry_start()->u8 { |two|::two(|one|::one()) }',
         2, b'%'),
        ('unsigned-to-i32-unproved-refused',
         b'use {left}/one.omg; use {right}/two.omg; '
         b'machine f(x: u64)->i32 { x as i32 } '
         b'public machine entry_start()->u8 { |two|::two(|one|::one()) }',
         2, b'x as i32'),
        ('i32-to-u8-unproved-refused',
         b'use {left}/one.omg; use {right}/two.omg; '
         b'machine f(v: i32)->u8 requires v >= 0 && v <= 256 { v as u8 } '
         b'public machine entry_start()->u8 { |two|::two(|one|::one()) }',
         2, b'v as u8'),
    ]:
        wire, roots, entry_start, _ = case(left + right, entry=body)
        yield cname, wire, roots, b'\0' + struct.pack('<II', code, entry_start + body.index(marker))

    # ProcessExit::exit_process called as a non-terminal statement inside a
    # statement match arm (positive execution + negative unreached rejection).
    never_src = (ROOT / 'source/library/core/types/never.omg').read_bytes()
    exit_trait_src = (ROOT / 'source/library/core/process/process_exit.omg').read_bytes()
    exit_prim_src = (ROOT / 'source/library/core/process/process_exit_native.omg').read_bytes()
    exit_provider_src = (ROOT / 'source/library/system/process_exit/process_exit.omg').read_bytes()
    exit_pkgs = [('app', 0), ('system', 2), ('core', 1)]
    exit_edges = [(0, 1, 'system')]
    exit_roots = b'pkg/app\0pkg/system\0pkg/core\0'
    exit_app_build = (
        b'use main.omg as program; use {omega}/build/dependency.omg; '
        b'use {omega}/language/core/process/process_exit.omg; '
        b'machine build(builder: @mutable BuildPlan) { '
        b'builder.product = BuildProduct::Application { name: "app" }; '
        b'Build::bind(builder, alpha_bootstrap::ProgramEntry, |program|::entry_start); '
        b'let sys: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" }); '
        b'let grants: [BoundaryServiceReference; 1] = [Build::service::<|process_exit|::ProcessExit>(builder)]; '
        b'_ = |dependency|::add(builder, sys, @grants[..]); }'
    )
    exit_sys_build = (
        b'use process_exit.omg; use {omega}/language/core/process/process_exit.omg as core_exit; '
        b'machine build(builder: @mutable BuildPlan) { '
        b'builder.product = BuildProduct::Package { name: "system" }; '
        b'Build::select_provider::<|core_exit|::ProcessExit, |process_exit|::NativeProcessExit>(builder, alpha_bootstrap); }'
    )
    exit_build_files = [
        (0, 'build.omg', exit_app_build),
        (1, 'build.omg', exit_sys_build),
        (2, 'defaults/build.omg', default),
    ]
    exit_entry_ok = (
        b'use {omega}/language/core/process/process_exit.omg; '
        b'machine finish(flag: bool8) reaches |process_exit|::ProcessExit { '
        b'match flag { true -> { |process_exit|::ProcessExit::exit_process(42); }, _ -> {} }; '
        b'|process_exit|::ProcessExit::exit_process(7); } '
        b'public machine entry_start() reaches |process_exit|::ProcessExit { finish(true); }'
    )
    exit_units_ok = [
        (0, exit_entry_ok),
        (1, exit_provider_src),
        (2, never_src),
        (2, exit_trait_src),
        (2, exit_prim_src),
    ]
    exit_paths = ['main.omg', 'process_exit.omg', 'types/never.omg',
                  'process/process_exit.omg', 'process/process_exit_native.omg']
    wire, _, _, _ = encode(exit_pkgs, exit_edges, exit_units_ok, 0, b'entry_start',
                           paths=exit_paths, build_sources=exit_build_files,
                           build_entries=[(0, 0), (1, 1), (2, 2)])
    yield 'match-arm-process-exit', wire, exit_roots, 42

    exit_entry_bad = (
        b'use {omega}/language/core/process/process_exit.omg; '
        b'machine finish(flag: bool8) reaches none { '
        b'match flag { true -> { |process_exit|::ProcessExit::exit_process(42); }, _ -> {} }; } '
        b'public machine entry_start() reaches |process_exit|::ProcessExit { finish(true); }'
    )
    exit_units_bad = [(0, exit_entry_bad), *exit_units_ok[1:]]
    wire, _, _, rows = encode(exit_pkgs, exit_edges, exit_units_bad, 0, b'entry_start',
                              paths=exit_paths, build_sources=exit_build_files,
                              build_entries=[(0, 0), (1, 1), (2, 2)])
    yield 'match-arm-process-exit-unreached-rejected', wire, exit_roots, (
        b'\0' + struct.pack('<II', 1, rows[0][1] + exit_entry_bad.index(b'|process_exit|::ProcessExit::exit_process(42)'))
    )

    # Preserved entry field bounds propagated through unsigned widening casts
    # and linear combinations (e.g. input_reader.omg build_layout -> layout).
    field_comb_ok = (
        b'use {left}/one.omg; use {right}/two.omg; '
        b'data Box { a: u32; b: u32; } '
        b'machine layout(x: @mutable Box, extra: u64) -> u8 requires extra <= 2688 { '
        b'transition extra == 2688 { true -> |two|::two(|one|::one()), _ -> 0 } } '
        b'machine build_layout(x: @mutable Box) -> u8 requires x.a <= 64, x.b <= 512 { '
        b'let extra: u64 = x.a as u64 * 2 + x.b as u64 * 5; '
        b'transition { _ -> layout(x, extra) } } '
        b'public machine entry_start() -> u8 { '
        b'mutable box: Box; box.a = 64; box.b = 512; '
        b'transition box.a <= 64 && box.b <= 512 { true -> build_layout(@mutable box), _ -> 0 } }'
    )
    wire, roots, _, _ = case(left + right, entry=field_comb_ok)
    yield 'field-bound-linear-combination', wire, roots, 42

    for cname, body, marker in [
        ('field-bound-linear-combination-too-tight-refused',
         field_comb_ok.replace(b'extra <= 2688', b'extra <= 2687'),
         b'layout(x, extra)'),
        ('field-bound-linear-combination-mutated-refused',
         field_comb_ok.replace(b'let extra: u64 =', b'x.a = 100; let extra: u64 ='),
         b'layout(x, extra)'),
    ]:
        wire, roots, entry_start, _ = case(left + right, entry=body)
        yield cname, wire, roots, b'\0' + struct.pack('<II', 2, entry_start + body.index(marker))

    # Guarded field-to-field unsigned subtraction (e.g. input_reader.omg:126).
    field_sub_ok = (
        b'use {left}/one.omg; use {right}/two.omg; '
        b'data Span { start: u32; end: u32; } '
        b'machine check_span(x: @mutable Span) -> u8 { '
        b'transition x.start < x.end && x.end - x.start <= 256 { '
        b'true -> |two|::two(|one|::one()), _ -> 0 } } '
        b'public machine entry_start() -> u8 { '
        b'mutable s: Span; s.start = 10; s.end = 52; check_span(@mutable s) }'
    )
    wire, roots, _, _ = case(left + right, entry=field_sub_ok)
    yield 'field-order-subtraction', wire, roots, 42

    field_sub_mutated = (
        b'use {left}/one.omg; use {right}/two.omg; '
        b'data Span { start: u32; end: u32; } '
        b'machine check_span(x: @mutable Span) -> u8 { '
        b'transition x.start < x.end { '
        b'true -> { x.start = 99; let d: u32 = x.end - x.start; 0 }, _ -> 0 } } '
        b'public machine entry_start() -> u8 { '
        b'mutable s: Span; s.start = 10; s.end = 52; check_span(@mutable s) }'
    )
    for cname, body, marker in [
        ('field-order-subtraction-unguarded-refused',
         field_sub_ok.replace(b'x.start < x.end && ', b''),
         b'- x.start'),
        ('field-order-subtraction-reversed-refused',
         field_sub_ok.replace(b'x.start < x.end', b'x.end < x.start'),
         b'- x.start'),
        ('field-order-subtraction-mutated-refused',
         field_sub_mutated,
         b'- x.start'),
    ]:
        wire, roots, entry_start, _ = case(left + right, entry=body)
        yield cname, wire, roots, b'\0' + struct.pack('<II', 2, entry_start + body.index(marker))

    # Disjoint-bit u32 sums propagated through WidthBoundArithmetic (wire/codec.omg:7).
    le_u32_ok = (
        b'use {left}/one.omg; use {right}/two.omg; '
        b'machine u32_from_le(b0: u8, b1: u8, b2: u8, b3: u8) -> u32 { '
        b'let w0: u32 = b0 as u32; let w1: u32 = b1 as u32; '
        b'let w2: u32 = b2 as u32; let w3: u32 = b3 as u32; '
        b'w0 + w1 * 256 + w2 * 65536 + w3 * 16777216 } '
        b'public machine entry_start() -> u8 { '
        b'let a: u32 = u32_from_le(120, 86, 52, 18); '
        b'let b: u32 = u32_from_le(255, 255, 255, 255); '
        b'transition a == 305419896 && b == 4294967295 { '
        b'true -> |two|::two(|one|::one()), _ -> 0 } }'
    )
    wire, roots, _, _ = case(left + right, entry=le_u32_ok)
    yield 'u32-le-bytes-disjoint-sum', wire, roots, 42

    for cname, body, marker in [
        ('u32-le-bytes-overflow-refused',
         le_u32_ok.replace(b'b2: u8', b'b2: u16'),
         b'+ w3 * 16777216'),
        ('u32-le-bytes-plus-one-refused',
         le_u32_ok.replace(b'w3 * 16777216 }', b'w3 * 16777216 + 1 }'),
         b'+ 1'),
    ]:
        wire, roots, entry_start, _ = case(left + right, entry=body)
        yield cname, wire, roots, b'\0' + struct.pack('<II', 2, entry_start + body.index(marker))

    # Transitive dependency Build replay: chains, diamonds, per-edge service
    # ceilings across multiple hops, cycles, back-edges, and disconnected subgraphs.
    def pkg_build(name, body=b'', uses=b''):
        dep_use = b'use {omega}/build/dependency.omg; ' if (body and b'|dependency|' in body) else b''
        return (uses + dep_use + b'machine build(builder:@mutable BuildPlan){'
                b'builder.product=BuildProduct::Package{name:"' + name + b'"};' + body + b'}')

    def app_build(body, uses=b''):
        return uses + prelude + body + b'}'

    chain_pkgs = [('app', 0), ('mid', 0), ('leaf', 0), ('core', 1)]
    chain_roots = b'pkg/app\0pkg/mid\0pkg/leaf\0pkg/core\0'
    chain_edges = [(0, 1, 'mid'), (1, 2, 'leaf')]
    chain_units = [
        (0, b'use {mid}/mid.omg; public machine entry_start()->u8 { |mid|::step() }'),
        (1, b'use {leaf}/leaf.omg; public machine step()->u8 { |leaf|::one() }'),
        (2, b'public machine one()->u8 { 42 }'),
    ]
    chain_paths = ['main.omg', 'mid.omg', 'leaf.omg']
    reg_mid = registration('mid_dep', '../mid')
    reg_leaf = registration('leaf_dep', '../leaf')

    def chain_case(mid_body, *, edges=chain_edges, pkgs=chain_pkgs, roots=chain_roots,
                   units=chain_units, paths=chain_paths, extra_builds=None,
                   app_uses=b'', app_body=reg_mid, mid_uses=b'', leaf_body=b''):
        files = [
            (0, 'build.omg', app_build(app_body, uses=app_uses)),
            (1, 'build.omg', pkg_build(b'mid', mid_body, uses=mid_uses)),
            (2, 'build.omg', pkg_build(b'leaf', leaf_body)),
            (3, 'defaults/build.omg', default),
        ]
        if extra_builds:
            files = extra_builds
        wire, _, _, rows = encode(pkgs, edges, units, 0, b'entry_start',
                                  paths=paths, build_sources=files,
                                  build_entries=[(i, i) for i in range(len(pkgs))])
        size, = struct.unpack_from('<I', wire, 32)
        arena = wire[-size:]
        return wire, roots, rows, arena, arena.index(app_uses + prelude)

    wire, roots, _, _, _ = chain_case(reg_leaf)
    yield 'transitive-chain', wire, roots, 42

    wire, roots, _, _, bstart = chain_case(b'')
    yield 'transitive-missing-registration-refused', wire, roots, b'\0' + struct.pack('<II', 2, bstart)

    wire, roots, _, _, bstart = chain_case(registration('wrong_dep', '../other'))
    yield 'transitive-wrong-path-refused', wire, roots, b'\0' + struct.pack('<II', 2, bstart)

    # Diamond graph: app -> left -> shared, app -> right -> shared.
    # shared selects ProcessExit on alpha_bootstrap so double activation would conflict.
    diamond_pkgs = [('app', 0), ('left', 0), ('right', 0), ('shared', 2), ('core', 1)]
    diamond_roots = b'pkg/app\0pkg/left\0pkg/right\0pkg/shared\0pkg/core\0'
    diamond_edges = [(0, 1, 'left'), (0, 2, 'right'), (1, 3, 'shared'), (2, 3, 'shared')]
    diamond_units = [
        (0, b'use {left}/left.omg; use {right}/right.omg; '
            b'public machine entry_start()->u8 { let a: u8 = |left|::from_left(); let b: u8 = |right|::from_right(); '
            b'transition a == 20 && b == 20 { true -> 42, _ -> 0 } }'),
        (1, b'use {shared}/shared.omg; public machine from_left()->u8 { |shared|::base() }'),
        (2, b'use {shared}/shared.omg; public machine from_right()->u8 { |shared|::base() }'),
        (3, b'public machine base()->u8 { 20 }'),
        (3, exit_provider_src),
        (4, never_src),
        (4, exit_trait_src),
        (4, exit_prim_src),
    ]
    diamond_paths = ['main.omg', 'left.omg', 'right.omg', 'shared.omg',
                     'process_exit.omg', 'types/never.omg',
                     'process/process_exit.omg', 'process/process_exit_native.omg']
    bundled_shared = (b'let spec: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "shared" }); '
                      b'_ = Build::dependency(builder, spec);')
    diamond_builds = [
        (0, 'build.omg', app_build(left + right)),
        (1, 'build.omg', pkg_build(b'left', bundled_shared)),
        (2, 'build.omg', pkg_build(b'right', bundled_shared)),
        (3, 'build.omg',
         b'use process_exit.omg; use {omega}/language/core/process/process_exit.omg as core_exit; '
         b'machine build(builder:@mutable BuildPlan){'
         b'builder.product=BuildProduct::Package{name:"shared"};'
         b'Build::select_provider::<|core_exit|::ProcessExit,|process_exit|::NativeProcessExit>(builder,alpha_bootstrap);}'),
        (4, 'defaults/build.omg', default),
    ]
    wire, _, _, _ = encode(diamond_pkgs, diamond_edges, diamond_units, 0, b'entry_start',
                           paths=diamond_paths, build_sources=diamond_builds,
                           build_entries=[(i, i) for i in range(len(diamond_pkgs))])
    yield 'transitive-diamond-single-activation', wire, diamond_roots, 42

    # Transitive per-edge service ceilings: app -> mid -> leaf and app -> leaf (to name Audit).
    # Both (app, mid) and (mid, leaf) must grant Audit for app -> mid::step() -> leaf::one().
    t_ceil_edges = [(0, 1, 'mid'), (0, 2, 'leaf'), (1, 2, 'leaf')]
    t_ceil_units = [
        (0, b'use {mid}/mid.omg; use {leaf}/leaf.omg; '
            b'public machine entry_start()->u8 reaches |leaf|::Audit { |mid|::step() }'),
        (1, b'use {leaf}/leaf.omg; public machine step()->u8 reaches |leaf|::Audit { |leaf|::one() }'),
        (2, b'public boundary trait Audit {} public machine one()->u8 reaches Audit { 42 }'),
    ]
    grant_mid = (b'let mid_src: Source = Source::Path { location: "../mid" }; '
                 b'let mid_desc: DependencyDescription = |dependency|::from_source(mid_src); '
                 b'let mid_allow: [BoundaryServiceReference; 1] = [Build::service::<|perms|::Audit>(builder)]; '
                 b'_ = |dependency|::add(builder, mid_desc, @mid_allow[..]);')
    grant_leaf = (b'let leaf_src: Source = Source::Path { location: "../leaf" }; '
                  b'let leaf_desc: DependencyDescription = |dependency|::from_source(leaf_src); '
                  b'let leaf_allow: [BoundaryServiceReference; 1] = [Build::service::<|perms|::Audit>(builder)]; '
                  b'_ = |dependency|::add(builder, leaf_desc, @leaf_allow[..]);')
    wire, roots, _, _, _ = chain_case(
        grant_leaf, edges=t_ceil_edges, units=t_ceil_units,
        app_uses=b'use {leaf}/leaf.omg as perms;', app_body=grant_mid + reg_leaf,
        mid_uses=b'use {leaf}/leaf.omg as perms;',
    )
    yield 'transitive-service-ceilings-granted', wire, roots, 42

    wire, roots, _, arena, _ = chain_case(
        reg_leaf, edges=t_ceil_edges, units=t_ceil_units,
        app_uses=b'use {leaf}/leaf.omg as perms;', app_body=grant_mid + reg_leaf,
    )
    yield 'transitive-service-ceiling-missing-inner', wire, roots, b'\0' + struct.pack('<II', 1, arena.index(b'|leaf|::one()'))

    wire, roots, _, arena, _ = chain_case(
        grant_leaf, edges=t_ceil_edges, units=t_ceil_units,
        app_body=reg_mid + reg_leaf, mid_uses=b'use {leaf}/leaf.omg as perms;',
    )
    yield 'transitive-service-ceiling-missing-outer', wire, roots, b'\0' + struct.pack('<II', 1, arena.index(b'|mid|::step()'))

    # Keep the two root edges apart, with the direct, unprivileged leaf
    # edge first. The grant to mid must still belong to its own packet row.
    interleaved = [(0, 2, 'leaf'), (1, 2, 'leaf'), (0, 1, 'mid')]
    for name, outer in [('granted', grant_mid), ('missing', reg_mid)]:
        wire, roots, _, arena, _ = chain_case(
            grant_leaf, edges=interleaved, units=t_ceil_units,
            app_uses=b'use {leaf}/leaf.omg as perms;', app_body=outer + reg_leaf,
            mid_uses=b'use {leaf}/leaf.omg as perms;',
        )
        expected = 42 if name == 'granted' else b'\0' + struct.pack('<II', 1, arena.index(b'|mid|::step()'))
        yield 'interleaved-service-ceiling-' + name, wire, roots, expected

    wire, roots, _, arena, _ = chain_case(
        reg_leaf, edges=interleaved, units=t_ceil_units,
        app_uses=b'use {leaf}/leaf.omg as perms;', app_body=grant_mid + reg_leaf,
    )
    yield 'interleaved-missing-inner-grant', wire, roots, b'\0' + struct.pack('<II', 1, arena.index(b'|leaf|::one()'))

    # Both Builds use the same local name. Each view must keep its own
    # reflected service and only the edge receiving that view gets the grant.
    def named_view(body, prefix, annotation=b'@[BoundaryServiceReference]'):
        view = b'@' + prefix + b'_allow[..]'
        return body.replace(b'_ = |dependency|::add', b'let grants: ' + annotation + b' = ' + view +
                            b'; _ = |dependency|::add').replace(b', ' + view + b');', b', grants);')

    for name, annotation in [('shared', b'@[BoundaryServiceReference]'),
                             ('mutable', b'@mutable [BoundaryServiceReference]'), ('wrong-element', b'@[Source]')]:
        wire, roots, _, _, start = chain_case(
            named_view(grant_leaf, b'leaf', annotation), edges=interleaved, units=t_ceil_units,
            app_uses=b'use {leaf}/leaf.omg as perms;', app_body=named_view(grant_mid, b'mid') + reg_leaf,
            mid_uses=b'use {leaf}/leaf.omg as perms;',
        )
        expected = 42 if name == 'shared' else b'\0' + struct.pack('<II', 2, start)
        yield 'transitive-grant-view-' + name, wire, roots, expected

    # Unlike the diamond, each branch has its own physical supplier.
    # The deployment requires an alias to equal its supplier's name.
    # A different name on the right must leave that import unresolved.
    branch_roots = b'pkg/app\0pkg/left\0pkg/right\0pkg/first\0pkg/second\0pkg/core\0'
    branch_paths = diamond_paths[:4] + ['shared.omg']
    branch_units = [
        (0, diamond_units[0][1].replace(b'b == 20', b'b == 22')),
        *diamond_units[1:4],
        (4, b'public machine base()->u8 { 22 }'),
    ]
    for name in ('shared', 'unrelated'):
        packages = PACKAGES[:3] + [('shared', 0), (name, 0), ('core', 1)]
        edges = [(0, 1, 'left'), (1, 3, 'shared'), (0, 2, 'right'), (2, 4, name)]
        builds = [
            (0, 'build.omg', app_build(left + right)),
            (1, 'build.omg', pkg_build(b'left', registration('first', '../first'))),
            (2, 'build.omg', pkg_build(b'right', registration('second', '../second'))),
            (3, 'build.omg', pkg_build(b'shared')),
            (4, 'build.omg', pkg_build(name.encode())),
            (5, 'defaults/build.omg', default),
        ]
        wire, _, _, _ = encode(packages, edges, branch_units, 0, b'entry_start',
                               paths=branch_paths, build_sources=builds,
                               build_entries=[(i, i) for i in range(len(packages))])
        # The application Build imports main.omg. Its import validation
        # reaches the right branch before Product checking. Failed Build
        # replay reports the selected Build's start and publishes no tape.
        size, = struct.unpack_from('<I', wire, 32)
        expected = 42 if name == 'shared' else b'\0' + struct.pack('<II', 2, wire[-size:].index(prelude))
        yield 'interleaved-same-path-' + name, wire, branch_roots, expected

    # The second requester may reuse "leaf" above. A repeated alias in
    # the same requester, even across another package's row, fails before Build.
    refused = b'\0' + struct.pack('<I', 3)
    duplicate = [(0, 2, 'leaf'), (1, 2, 'leaf'), (0, 1, 'leaf')]
    wire, roots, _, _, _ = chain_case(reg_leaf, edges=duplicate)
    yield 'interleaved-duplicate-alias', wire, roots, refused
    # Encode the valid Build entries before corrupting only the role words.
    wire, roots, _, _, _ = chain_case(reg_leaf)
    for name, role, packages in [('duplicate-core', 1, (1,)), ('duplicate-system', 2, (1, 2))]:
        invalid = bytearray(wire)
        for package in packages:
            struct.pack_into('<I', invalid, 40 + 12 * package + 8, role)
        yield 'transitive-' + name, bytes(invalid), roots, refused

    # Cycle controls: 2-cycle between dependencies, back-edge to root, and disconnected cycle.
    wire, roots, _, _, bstart = chain_case(
        reg_leaf, edges=[(0, 1, 'mid'), (1, 2, 'leaf'), (2, 1, 'mid')],
        leaf_body=registration('back_dep', '../mid'),
    )
    yield 'transitive-cycle-refused', wire, roots, b'\0' + struct.pack('<II', 2, bstart)

    wire, roots, _, _, bstart = chain_case(
        registration('root_dep', '../app'), edges=[(0, 1, 'mid'), (1, 0, 'app')],
        pkgs=[('app', 0), ('mid', 0), ('core', 1)], roots=b'pkg/app\0pkg/mid\0pkg/core\0',
        units=chain_units[:2], paths=['main.omg', 'mid.omg'],
        extra_builds=[
            (0, 'build.omg', app_build(reg_mid)),
            (1, 'build.omg', pkg_build(b'mid', registration('root_dep', '../app'))),
            (2, 'defaults/build.omg', default),
        ],
    )
    yield 'transitive-back-to-root-refused', wire, roots, b'\0' + struct.pack('<II', 2, bstart)

    disc_pkgs = [('app', 0), ('mid', 0), ('cyc_a', 0), ('cyc_b', 0), ('core', 1)]
    disc_roots = b'pkg/app\0pkg/mid\0pkg/cyc_a\0pkg/cyc_b\0pkg/core\0'
    disc_edges = [(0, 1, 'mid'), (2, 3, 'cyc_b'), (3, 2, 'cyc_a')]
    disc_units = [
        (0, b'use {mid}/mid.omg; public machine entry_start()->u8 { |mid|::step() }'),
        (1, b'public machine step()->u8 { 42 }'),
        (2, b'public machine a()->u8 { 1 }'),
        (3, b'public machine b()->u8 { 2 }'),
    ]
    disc_builds = [
        (0, 'build.omg', app_build(reg_mid)),
        (1, 'build.omg', pkg_build(b'mid')),
        (2, 'build.omg', pkg_build(b'cyc_a', registration('to_b', '../cyc_b'))),
        (3, 'build.omg', pkg_build(b'cyc_b', registration('to_a', '../cyc_a'))),
        (4, 'defaults/build.omg', default),
    ]
    wire, _, _, _ = encode(disc_pkgs, disc_edges, disc_units, 0, b'entry_start',
                           paths=['main.omg', 'mid.omg', 'a.omg', 'b.omg'],
                           build_sources=disc_builds,
                           build_entries=[(i, i) for i in range(len(disc_pkgs))])
    size, = struct.unpack_from('<I', wire, 32)
    yield 'transitive-disconnected-cycle-refused', wire, disc_roots, b'\0' + struct.pack('<II', 2, wire[-size:].index(prelude))


def deep_packages():
    yield from package_chain('deep-packages', 128)
    yield from package_chain('full-dependency-graph', 2048)


def package_chain(case, count):
    # Traverse the chain before following the application's direct edge to
    # its last supplier. The full graph also fills all 2,048 Build file slots.
    packages = [('app', 0)] + [(f'p{i}', 0) for i in range(1, count - 1)] + [('system', 2)]
    last = len(packages) - 1
    roots = b''.join(f'pkg/{name}\0'.encode() for name, _ in packages)
    edges = [(i - 1, i, packages[i][0]) for i in range(1, len(packages))]
    edges.append((0, last, 'system'))
    staged = count < 2048
    imports = b'use {omega}/build/dependency.omg; use main.omg as app; '
    if staged:
        imports += b'use {system}/clock.omg; '
    product = (imports +
               b'machine build(builder:@mutable BuildPlan){builder.product=BuildProduct::Application{name:"app"};'
               + registration('first', '../p1') + registration('clock_source', '../system') +
               b'Build::bind(builder,alpha_bootstrap::ProgramEntry,|app|::entry_start);}')
    root = (ROOT / 'source/application/build.omg').read_bytes() if staged else product
    files = [(0, 'build.omg', root)]
    for i, (name, _) in enumerate(packages[1:], 1):
        dependency = registration('child', '../' + packages[i + 1][0]) if i < last else b''
        if not staged:
            # The chain and direct edge use 2,048 slots. Add 2,045 two-hop
            # shortcuts and three more from the first three suppliers.
            for distance, binding in [(2, 'second'), (3, 'third')]:
                if i + distance <= last and (distance == 2 or i <= 3):
                    target = packages[i + distance][0]
                    edges.append((i, i + distance, target))
                    dependency += registration(binding, '../' + target)
        files.append((i, 'build.omg', b'use {omega}/build/dependency.omg; machine build(builder:@mutable BuildPlan){'
                      b'builder.product=BuildProduct::Package{name:"' + name.encode() + b'"};' + dependency + b'}'))
    if staged:
        files.append((0, 'product.omg', product))
    main = b'use {system}/clock.omg; public machine entry_start()->u8 { |clock|::value() }'
    for name, value in [(case, b'42'), (case + '-invalid', b'true')]:
        leaf = b'public machine value()->u8 {' + value + b'}'
        wire, _, _, rows = encode(packages, edges, [(0, main), (last, leaf)], 0, b'entry_start',
                                  paths=['main.omg', 'clock.omg'], build_sources=files,
                                  build_entries=[(i, i) for i in range(len(packages))])
        expected = 42 if value == b'42' else b'\0' + struct.pack('<II', 1, rows[1][1] + leaf.index(value))
        yield name, wire, roots, expected


def staged_hosted_inputs():
    root = (ROOT / 'source/application/build.omg').read_bytes()
    install = b'    _ = |dependency|::add(builder, system);\n'
    if root.count(install) != 1:
        raise ValueError('revisit the hosted stage-registration controls')
    register = (b'_ = |dependency|::add(builder, |dependency|::from_source('
                b'Source::Bundled { name: "system" }));')
    final = (b'use {omega}/build/dependency.omg; use main.omg as app; use {system}/clock.omg; '
             b'machine build(builder: @mutable BuildPlan) { '
             b'builder.product = BuildProduct::Application { name: "app" }; ' + register +
             b'Build::bind(builder, alpha_bootstrap::ProgramEntry, |app|::entry_start); }')
    product = [(0, b'use {system}/clock.omg; public machine entry_start()->u8 { |clock|::value() }'),
               (1, b'public machine value()->u8 { 42 }')]
    supplier = b'machine build(plan:@mutable BuildPlan){plan.product=BuildProduct::Package{name:"system"};}'
    default = (ROOT / 'source/library/core/defaults/build.omg').read_bytes()
    roots = b'pkg/app\0pkg/system\0pkg/core\0'
    for name, preparing, terminal, role, expected in [
        ('stage-hosted-registration', root, final, 2, 42),
        ('stage-missing-imported-file', root, final.replace(b'{system}/clock.omg', b'{system}/missing.omg'), 2, None),
        ('stage-description-only', root.replace(install, b''), final, 2, 42),
        ('stage-does-not-register-product', root, final.replace(register, b''), 2, None),
        ('stage-rejects-lookalike-bundle', root, final, 0, None),
        ('stage-unknown-preparing-supplier', root.replace(b'"system"', b'"absent"'), final, 2, None),
        ('stage-duplicate-preparing-supplier', root.replace(install, install + install), final, 2, None),
        ('stage-path-registration', root.replace(b'Source::Bundled', b'Source::Path').replace(b'name: "system"', b'location: "../system"'), final, 2, 42),
    ]:
        files = [(0, 'build.omg', preparing), (1, 'build.omg', supplier), (2, 'defaults/build.omg', default),
                 (0, 'product.omg', terminal)]
        wire = encode([('app', 0), ('system', role), ('core', 1)], [(0, 1, 'system')], product, 0, b'entry_start',
                      paths=['main.omg', 'clock.omg'], build_sources=files, build_entries=[(0, 0), (1, 1), (2, 2)])[0]
        size, = struct.unpack_from('<I', wire, 32)
        refusal = b'\0' + struct.pack('<II', 2, wire[-size:].index(preparing))
        yield name, wire, roots, expected if expected is not None else refusal
