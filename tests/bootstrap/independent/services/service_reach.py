#!/usr/bin/env python3
"""Check service identity and call ceilings against actual bundled core declarations."""
import argparse
from pathlib import Path
import signal
import struct
import sys

ROOT = Path(__file__).resolve().parents[4]
sys.path.insert(0, str(ROOT / 'tests/bootstrap'))
from independent.construct import encode
from compiled import add_invocation_budget, execute, pack, stamp
from conformance.vectors import epsilon_request
from independent.services.byte_input_cases import byte_input_cases
from independent.cases.compiler_cases import fixture_rows


def authored_cases(suite):
    directory = ROOT / 'tests/fixtures/bootstrap/compiler_cases' / suite
    for name, packet, outcome, result in fixture_rows(directory):
        if outcome == 'exit':
            # The service runner uses None for its standard exit of 42.
            yield name, packet, None if result == 42 else result
        elif isinstance(result, tuple):
            yield name, packet, struct.pack('<BII', 0, *result)
        else:
            raise ValueError(f'{directory}: {name} needs an exact refusal coordinate')


def terminal_cases():
    core = ROOT / 'source/library/core'
    terminal = (core / 'process/process_exit.omg').read_bytes()
    bottom = (core / 'types/never.omg').read_bytes()
    names = [('app', 0), ('omega_language_core', 1)]

    def trial(name, app, outcome, *, service=terminal, result=bottom, standalone=False):
        units = [(0, app)] if standalone else [(0, app), (1, service), (1, result)]
        paths = ['main.omg'] if standalone else ['main.omg', 'process/process_exit.omg', 'types/never.omg']
        packet, _, _, rows = encode(names[:1] if standalone else names, [], units, 0, b'main', paths=paths)
        if isinstance(outcome, tuple):
            code, unit, spelling = outcome
            source_coordinate = rows[unit][1] + units[unit][1].rindex(spelling)
            outcome = b'\0' + struct.pack('<II', code, source_coordinate)
        return name, packet, outcome

    import_exit = b'use {omega}/language/core/process/process_exit.omg;\n'
    import_never = b'use {omega}/language/core/types/never.omg;\n'
    marker = b'machine main()->u8 reaches |process_exit|::ProcessExit {42}'
    # Empty-brace arms complete a Unit result. Calling both choices makes
    # an accidental write on the early-return path observable.
    empty_arm = (b'data Cell [copy] {n:u8;} '
                 b'machine choose(c:@mutable Cell,skip:bool8){transition skip {true->{},_->put(c)} '
                 b'machine put(c:@mutable Cell){c.n=42;}} '
                 b'machine main()->u8 {mutable early:Cell;early.n=7;mutable late:Cell;'
                 b'choose(@mutable early,true);choose(@mutable late,false);'
                 b'transition early.n==7 {true->late.n,_->1}}')
    yield trial('empty-arm-choice', empty_arm, 42, standalone=True)
    nested = (b'machine choose(outer:bool8, matched:bool8, inner:bool8)->u8 {'
              b'transition outer {true -> match matched {true -> 3u8, false -> {'
              b'transition inner {true -> hit(), false -> miss()}}}, false -> 1u8} '
              b'machine hit()->u8{42} machine miss()->u8{7}} ')
    yield trial('transition-in-match-arm', nested +
                b'machine main()->u8 {transition choose(true,false,true)==42 && '
                b'choose(true,false,false)==7 && choose(true,true,false)==3 && '
                b'choose(false,false,false)==1 {true -> 42, false -> 0}}', 42, standalone=True)
    reversed_guards = nested.replace(b'true -> hit(), false -> miss()', b'false -> miss(), _ -> hit()')
    yield trial('transition-in-match-arm-fallback', reversed_guards +
                b'machine main()->u8 {transition choose(true,false,false)==7 {'
                b'true -> choose(true,false,true), false -> 0}}', 42, standalone=True)
    yield trial('transition-in-match-arm-wrong-result',
                nested.replace(b'false -> miss()', b'false -> false') + b'machine main()->u8 {choose(true,false,true)}',
                (1, 0, b'false}}}'), standalone=True)
    yield trial('empty-arm-entry', b'machine main(){transition {_-> { /* explicit Unit */ }}}',
                0, standalone=True)
    yield trial('empty-arm-value', b'machine f(flag:bool8)->u8 {transition flag {true->42,_-> {}}} '
                b'machine main()->u8{42}', (1, 0, b'{}'), standalone=True)
    yield trial('nonempty-terminal-braces', b'machine main(){transition {_-> {42}}}',
                (1, 0, b'42'), standalone=True)
    yield trial('incomplete-terminal-braces', b'machine main(){transition {_-> {',
                (1, 0, b''), standalone=True)
    yield trial('missing-arm-target', b'machine main(){transition {_-> }}',
                (1, 0, b'}}'), standalone=True)
    yield trial('terminal-declaration', import_exit + marker, None)
    yield trial('inhabited-lookalike-result', import_exit + marker,
                (2, 1, b'boundary trait ProcessExit'), result=b'public data Never {}')
    yield trial('wrong-requirement-parameter', import_exit + marker,
                (2, 1, b'boundary trait ProcessExit'), service=terminal.replace(b'return_code: i32', b'return_code: u32'))
    yield trial('missing-requirement-reach', import_exit + marker, (2, 1, b'boundary trait ProcessExit'),
                service=terminal.replace(b'reaches\n        ProcessExit', b'reaches none'))
    stop = b'machine stop()->|never|::Never crashes? Trap {crash Trap;}\n'
    relay = b'machine relay()->|never|::Never crashes? Trap {stop();}\n'
    dispatch = (b'machine choose(stop_now:bool8)->u8 crashes? Trap {'
                b'transition stop_now {true -> stopped(), _ -> ordinary()} '
                b'machine stopped()->u8 crashes? Trap {relay();} machine ordinary()->u8{42}}\n')
    body = import_never + stop + relay + dispatch
    yield trial('uninhabited-untaken', body + b'machine main()->u8 crashes? Trap {choose(false)}', None)
    yield trial('uninhabited-taken', body + b'machine main()->u8 crashes? Trap {choose(true)}', 'trap')
    yield trial('uninhabited-value-context', import_never + stop + b'machine main()->u8 crashes? Trap {stop()}', 'trap')
    yield trial('uninhabited-unrelated-name', b'data Void requires false {}\nmachine fail()->Void crashes? Trap '
                b'{crash Trap;} machine main()->u8 crashes? Trap {fail();}', 'trap')
    yield trial('zero-uninhabited', import_never + b'machine main()->u8 {mutable value:|never|::Never;42}', (1, 0, b'mutable'))
    yield trial('construct-uninhabited', import_never + b'machine wrong()->|never|::Never {|never|::Never {}} machine main()->u8{42}',
                (1, 0, b'|never|::Never {}'))
    yield trial('normal-result-lookalike', b'data Never [copy] {} machine fake()->Never {Never {}} '
                b'machine main()->u8 {fake()}', (1, 0, b'fake()'))


    yield from authored_cases('terminal_call_arguments')

    yield trial('pure-unit-entry', b'machine main(){}', 0, standalone=True)
    yield trial('unit-entry-calls-helper', b'machine helper(){} machine main(){helper();}', 0)
    yield trial('unit-entry-trap', b'machine main() crashes? Trap {crash Trap;}', 'trap')
    yield trial('unit-entry-uninstalled', import_exit + b'machine main() reaches |process_exit|::ProcessExit {|process_exit|::ProcessExit::exit_process(16);}',
                (2, 1, b'boundary trait ProcessExit'))
    yield trial('entry-requires-parameter', b'machine main(value:u8){}', (2, 0, b'machine main'))
    yield trial('entry-unsupported-result', b'machine main()->i32{42}', (2, 0, b'machine main'))


def provider_cases():
    core = ROOT / 'source/library/core'
    service = (core / 'process/process_exit.omg').read_bytes()
    bottom = (core / 'types/never.omg').read_bytes()
    primitive = (core / 'process/process_exit_native.omg').read_bytes()
    provider = (ROOT / 'source/library/system/process_exit/process_exit.omg').read_bytes()
    packages = [('app', 0), ('omega_language_core', 1), ('system', 2)]
    paths = ['main.omg', 'process/process_exit.omg', 'types/never.omg', 'process/process_exit_native.omg', 'process_exit.omg']
    marker = b'use {omega}/language/core/process/process_exit.omg; machine main()->u8 reaches |process_exit|::ProcessExit {42}'

    def trial(name, app=marker, outcome=None, *, boundary=primitive, wrapper=provider, result=bottom, subject='app'):
        if subject == 'system':
            units = [(0, app), (1, service), (1, result), (1, boundary), (0, wrapper)]
            packet, _, _, rows = encode([('system', 2), ('omega_language_core', 1)], [], units, 0, b'main', paths=paths)
        elif subject == 'core':
            units = [(0, app), (0, service), (0, result), (0, boundary), (1, wrapper)]
            packet, _, _, rows = encode([('omega_language_core', 1), ('system', 2)], [], units, 0, b'main', paths=paths)
        else:
            units = [(0, app), (1, service), (1, result), (1, boundary), (2, wrapper)]
            packet, _, _, rows = encode(packages, [(0, 2, 'stdlib')], units, 0, b'main', paths=paths)
        if outcome:
            code, unit, spelling = outcome
            coordinate = rows[unit][1] + units[unit][1].rindex(spelling)
            outcome = b'\0' + struct.pack('<II', code, coordinate)
        return name, packet, outcome

    # A selection binds the already-checked declaration. The app still needs
    # the terminal authority to call it through either the map or its trait.
    header = provider[:provider.index(b'\n    machine exit_process(')]
    slot = b'|process_exit|::ProcessExit::exit_process'
    target = b'|exit_primitive|::ProcessExitPrimitive'
    binding = slot + b' = ' + target + b';'
    selected_map = header + b'\n' + binding + b'\n}'
    yield trial('named-provider', wrapper=selected_map, subject='system')
    yield trial('public-inline-member', wrapper=provider.replace(b'    machine exit_process(', b'    public machine exit_process('),
                subject='system')
    # A generic implementation needs an explicit specialization even if its body
    # never refers to the binder and its target service is concrete.
    yield trial('unapplied-provider-family',
                wrapper=selected_map.replace(
                    b'NativeProcessExit satisfies', b'NativeProcessExit<T> satisfies'),
                outcome=(2, 4, b'NativeProcessExit<T>'), subject='system')
    # A large file can still fit in the pooled syntax tables. The selected
    # provider and a syntax error after it must keep their usual behavior.
    padded = selected_map + b' ' * 262144
    yield trial('large-file-named-provider', wrapper=padded, subject='system')
    yield trial('large-file-late-error', wrapper=padded + b'machine (', outcome=(1, 4, b'('), subject='system')
    yield trial('named-provider-caller', app=b'use {stdlib}/process_exit.omg; machine main()->u8 {'
                b'|process_exit|::NativeProcessExit::exit_process(253);}',
                wrapper=selected_map, outcome=(2, 4, b'NativeProcessExit satisfies'))
    yield trial('named-wrong-slot', wrapper=selected_map.replace(b'::exit_process =', b'::other ='),
                outcome=(1, 4, b'other ='), subject='system')
    yield trial('named-wrong-owner', wrapper=selected_map.replace(binding, binding.replace(
                b'|process_exit|::ProcessExit::', b'|exit_primitive|::ProcessExit::')),
                outcome=(1, 4, b'|exit_primitive|::ProcessExit::'), subject='system')
    yield trial('named-unknown-target', wrapper=selected_map.replace(target, b'absent'),
                outcome=(1, 4, b'absent'), subject='system')
    yield trial('named-lookalike-target', wrapper=b'machine lookalike(x:u8)->u8{x}\n' +
                selected_map.replace(target, b'lookalike'), outcome=(1, 4, b'lookalike;'), subject='system')
    forwarding = provider[provider.index(b'    machine exit_process'):provider.rindex(b'}')]
    free_forwarder = forwarding.replace(b'machine exit_process', b'machine terminate')
    yield trial('named-forwarding-target', wrapper=selected_map.replace(target, b'terminate') + free_forwarder,
                outcome=(2, 3, b'public boundary machine'), subject='system')
    yield trial('named-invalid-forwarding', wrapper=selected_map.replace(target, b'terminate') +
                free_forwarder.replace(b'Primitive(return_code)', b'Primitive(17)'),
                outcome=(2, 4, b'terminate;'), subject='system')
    yield trial('named-duplicate-binding', wrapper=selected_map.replace(binding, binding + binding),
                outcome=(1, 4, b'NativeProcessExit satisfies'), subject='system')
    yield trial('mixed-duplicate-binding', wrapper=provider.replace(b'    machine exit_process',
                binding + b'\n    machine exit_process'), outcome=(1, 4, b'NativeProcessExit satisfies'), subject='system')
    yield trial('unselected-provider', subject='system')
    yield trial('generic-inline-provider', wrapper=provider.replace(
        b'machine exit_process(', b'machine exit_process<const Count: u64>('),
        outcome=(2, 4, b'Count'), subject='system')
    yield trial('duplicate-inline-binder', wrapper=provider.replace(
        b'machine exit_process(', b'machine exit_process<const Count: u64, const Count: u64>('),
        outcome=(1, 4, b'Count'), subject='system')
    yield trial('forwarded-name', wrapper=provider.replace(b'return_code', b'status'), subject='system')
    body = b'{|process_exit|::ProcessExit::exit_process(253);}'
    yield trial('provider-does-not-install', marker.replace(b'{42}', body), (2, 1, b'boundary trait ProcessExit'))
    direct = b'use {omega}/language/core/process/process_exit_native.omg; machine main()->u8 {|process_exit_native|::ProcessExitPrimitive(253);}'
    yield trial('primitive-does-not-install', direct, (2, 3, b'public boundary machine'))
    selected = b'use {stdlib}/process_exit.omg; machine main()->u8 {|process_exit|::NativeProcessExit::exit_process(253);}'
    yield trial('implementation-does-not-install', selected, (2, 4, b'NativeProcessExit satisfies'))
    yield trial('member-is-owned', b'machine main()->u8 {exit_process(253);}', (1, 0, b'exit_process'))
    yield trial('wrong-forwarded-value', outcome=(2, 4, b'exit_process('),
                wrapper=provider.replace(b'ProcessExitPrimitive(return_code)', b'ProcessExitPrimitive(7)'), subject='system')
    yield trial('shadowed-forwarding-call', outcome=(2, 4, b'exit_process('),
                wrapper=provider.replace(b'public NativeProcessExit satisfies', b'machine ProcessExitPrimitive(x:i32)->i32{x}\npublic NativeProcessExit satisfies')
                .replace(b'|exit_primitive|::ProcessExitPrimitive(return_code)', b'ProcessExitPrimitive(return_code)'),
                subject='system')
    yield trial('wrong-forwarded-place', outcome=(2, 4, b'exit_process('),
                wrapper=provider.replace(b'ProcessExitPrimitive(return_code)', b'ProcessExitPrimitive(other)'), subject='system')
    yield trial('generic-primitive-needs-specialization', outcome=(2, 3, b'public boundary machine'),
                boundary=primitive.replace(b'ProcessExitPrimitive(', b'ProcessExitPrimitive<Unused>('), subject='core')
    yield trial('wrong-primitive-requirement', outcome=(1, 3, b'ProcessExitPrimitive('),
                boundary=primitive.replace(b'satisfies |process_exit|::ProcessExit::exit_process', b'satisfies |process_exit|::ProcessExit::other'),
                subject='core')
    yield trial('wrong-provider-result', outcome=(1, 4, b'exit_process('),
                wrapper=provider.replace(b') -> |never|::Never', b') -> u8'), subject='system')
    # The provider's head names ProcessExit, but its type application differs.
    yield trial('applied-provider-is-distinct', outcome=(2, 4, b'NativeProcessExit satisfies'),
                wrapper=provider.replace(b'satisfies |process_exit|::ProcessExit {',
                                         b'satisfies |process_exit|::ProcessExit<u8> {'), subject='system')
    yield trial('wrong-provider-owner', outcome=(2, 4, b'NativeProcessExit satisfies'),
                wrapper=provider.replace(b'public NativeProcessExit satisfies |process_exit|::ProcessExit',
                                         b'boundary trait Other {} public NativeProcessExit satisfies Other'), subject='system')
    # An ordinary local machine with the primitive's spelling has no physical identity.
    yield trial('ordinary-primitive-spelling',
                b'machine ProcessExitPrimitive(x:u8)->u8{x} machine main()->u8{ProcessExitPrimitive(42)}')


    relay = b'machine status(code:i32)->i32 {code}\n'
    compare = (relay + b'machine main()->u8 {let lo:i32=status(-2147483648i32); '
               b'let hi:i32=status(2147483647i32); let neg:i32=status(-1); '
               b'let zero:u32=0; transition lo < neg && neg < zero && zero < hi && '
               b'status(-0) == 0 && hi < 4294967295u32 && -1i32 != 255u8 '
               b'{true -> good(), _ -> bad()} machine good()->u8{42} machine bad()->u8{9}}')
    yield trial('signed-exit-status', compare)
    for name, value, spelling in [
        ('positive-status-overflow', b'2147483648i32', b'2147483648i32'),
        ('negative-status-overflow', b'-2147483649i32', b'-2147483649i32'),
        ('unsigned-status-suffix', b'-1u32', b'1u32'),
    ]:
        yield trial(name, relay + b'machine main()->u8{let bad:i32=status(' + value + b');42}',
                    (1, 0, spelling))

    # The construction writer passes its output byte to Console::write_byte as i32.
    yield trial('widen-output-byte', b'machine status(byte:u8)->i32 {byte as i32} '
                b'machine id(code:i32)->i32{code as i32} machine main()->u8 {'
                b'transition id(status(255)) == 255i32 && id(-1) < status(0) '
                b'{true -> yes(), _ -> no()} machine yes()->u8{42} machine no()->u8{9}}')
    yield trial('unsigned-to-signed-unproved', b'machine status(x:u32)->i32{x as i32} machine main()->u8{42}',
                (2, 0, b'x as i32'))


def atomic_borrow_cases():
    library = ROOT / 'source/library'
    contract = (library / 'system/wait_wake/wait_wake.omg').read_bytes()
    service = (library / 'core/concurrency/wait_wake.omg').read_bytes()
    packages = [('app', 0), ('core', 1)]
    paths = ['wait_wake/wait_wake.omg', 'concurrency/wait_wake.omg']
    app = b'\nmachine main()->u8 {42}\n'

    def trial(name, reference, ok):
        source = contract.replace(b'@AtomicU64', reference)
        packet, _, _, rows = encode(packages, [], [(0, source + app), (1, service)],
                                     0, b'main', paths=paths)
        coordinate = rows[0][1] + source.index(b'word:')
        return 'atomic-borrow-' + name, packet, 42 if ok else struct.pack('<BII', 0, 2, coordinate)

    yield trial('installed', b'@AtomicU64', True)
    yield trial('parameterized', b'@Atomic<u64>', True)
    yield trial('bool', b'@AtomicBool', True)
    yield trial('signed', b'@Atomic<i16>', True)
    yield trial('wide', b'@AtomicU128', True)
    yield trial('signed-wide', b'@Atomic<i128>', False)
    yield trial('nested', b'@Atomic<AtomicU32>', False)
    yield trial('invalid-width', b'@Atomic<u23>', False)
    yield trial('by-value', b'AtomicU64', False)


def console_stream_cases():
    core = ROOT / 'source/library/core'
    syslib = ROOT / 'source/library/system'
    proc_auth = (core / 'authority/process_authority.omg').read_bytes()
    fs_src = (syslib / 'filesystem/filesystem.omg').read_bytes()
    fs_slice = fs_src[fs_src.index(b'public data ErrorKind'):fs_src.index(b'public data DirStats')]
    console_src = (
        b'use {omega}/language/core/authority/process_authority.omg as process;\n'
        b'use filesystem/filesystem.omg;\n'
        b'public data ByteRead\n'
        b'    requires (self in ByteRead::Eof) || (self in ByteRead::Error) || ((self in ByteRead::Byte) && (self.value >= 0 && self.value <= 255))\n'
        b'{\n    case Eof;\n    case Byte(value: i32);\n    case Error;\n}\n'
        b'public boundary trait Console {\n'
        b'    machine read_byte() -> ByteRead reaches |process|::StandardInput blocks?;\n'
        b'    machine write_byte(value: i32) reaches |process|::StandardOutput;\n'
        b'    machine read_stdin_bytes(buf: @mutable [u8]) -> |filesystem|::IoResult reaches |process|::StandardInput blocks?;\n'
        b'    machine write_stdout_bytes(buf: @[u8]) -> |filesystem|::IoResult reaches |process|::StandardOutput;\n'
        b'}\n'
    )

    def trial(name, app, outcome, *, fs_override=None, console_override=None, console_path='console/console.omg', role=2):
        units = [(0, app), (1, console_override or console_src), (1, fs_override or fs_slice), (2, proc_auth)]
        paths = ['main.omg', console_path, 'filesystem/filesystem.omg', 'authority/process_authority.omg']
        packet, _, _, rows = encode([('app', 0), ('system', role), ('core', 1)], [(0, 1, 'system')],
                                    units, 0, b'main', paths=paths)
        if isinstance(outcome, tuple):
            code, unit, spelling = outcome
            coordinate = rows[unit][1] + units[unit][1].index(spelling)
            outcome = b'\0' + struct.pack('<II', code, coordinate)
        return name, packet, outcome

    header = (b'use {omega}/language/core/authority/process_authority.omg as process;\n'
              b'use {system}/console/console.omg;\nuse {system}/filesystem/filesystem.omg as fs;\n')
    yield trial('console-stream-declaration', b'use {system}/console/console.omg;\nmachine main() -> u8 { 42u8 }\n', 42)
    yield trial('console-stream-read-uninstalled',
                header + b'machine main() -> u8 blocks? reaches |process|::StandardInput {\n'
                b'    mutable buf: [u8; 4];\n'
                b'    let r: |fs|::IoResult = blocks? |console|::Console::read_stdin_bytes(@mutable buf[..]);\n'
                b'    _ = r; 42u8\n}\n',
                (2, 1, b'boundary trait Console'))
    yield trial('console-stream-write-uninstalled',
                header + b'machine main() -> u8 reaches |process|::StandardOutput {\n'
                b'    let buf: [u8; 4] = [65u8, 66u8, 67u8, 68u8];\n'
                b'    _ = |console|::Console::write_stdout_bytes(@buf[..]); 42u8\n}\n',
                (2, 1, b'boundary trait Console'))
    yield trial('console-stream-read-missing-blocks',
                header + b'machine main() -> u8 blocks? reaches |process|::StandardInput {\n'
                b'    mutable buf: [u8; 4];\n'
                b'    _ = |console|::Console::read_stdin_bytes(@mutable buf[..]); 42u8\n}\n',
                (1, 0, b'|console|::Console::read_stdin_bytes'))
    yield trial('console-stream-bad-ioresult',
                b'use {system}/console/console.omg;\nmachine main() -> u8 { 42u8 }\n',
                (2, 1, b'boundary trait Console'),
                fs_override=fs_slice.replace(b'case Ok(count: u64);', b'case Ok(count: u32);'))
    # An unrelated declaration can have this spelling and a different
    # signature. Only the installed Console must match the physical contract.
    changed = console_src.replace(b'buf: @mutable [u8]', b'buf: @[u8]')
    entry = b'use {system}/console/console.omg;\nmachine main() -> u8 { 42u8 }\n'
    yield trial('console-stream-bad-read-param', entry, (2, 1, b'boundary trait Console'), console_override=changed)
    yield trial('console-unrelated-root', entry.replace(b'console/console.omg', b'console.omg'), 42,
                console_override=changed, console_path='console.omg')
    yield trial('console-untrusted-package', entry, 42, console_override=changed, role=0)


def byte_output_cases():
    core = (ROOT / 'source/library/core/numeric/numeric_conversion.omg').read_bytes()
    signature = b'public machine narrow_i32_to_u8_wrapping('
    start = core.index(signature)
    function = core[start:core.index(b'\n}', start) + 2]

    def trial(name, source, outcome):
        packet, _, _, rows = encode([('app', 0)], [], [(0, source)], 0, b'main', paths=['main.omg'])
        if isinstance(outcome, tuple):
            code, spelling = outcome
            outcome = b'\0' + struct.pack('<II', code, rows[0][1] + source.index(spelling))
        return name, packet, outcome

    # The standalone driver supplies the actual core routine, then runs each
    # result on Alpha. Byte conversion itself has no Console or process reach.
    values = [-2147483648, -2147483647, -257, -256, -255, -1, 0, 1,
              127, 128, 255, 256, 257, 65535, 2147483647]
    comparisons = ' && '.join(f'narrow_i32_to_u8_wrapping({n}) == {n % 256}' for n in values)
    yield trial('core-write-byte-conversion', function + b'\nmachine main()->u8 {transition ' +
                comparisons.encode() + b' {true -> yes(), _ -> no()} '
                b'machine yes()->u8{42} machine no()->u8{9}}', 42)
    yield trial('radix-mask', b'machine f(x:i32)->u8{(0B1111_1111 & x) as u8} machine main()->u8 {'
                b'let wide:u64=0xFFFF_FFFF_FFFF_FFFFu64; transition f(-0O401) == 255 && '
                b'wide > 0xFFFF_FFFFu32 && 0o52u8 == 0b10_1010u8 '
                b'{true -> yes(), _ -> no()} machine yes()->u8{42} machine no()->u8{9}}', 42)
    yield trial('full-positive-mask', b'machine f(x:i32)->i32{x & 0x7FFF_FFFF} '
                b'machine main()->u8 {transition f(-1)==2147483647i32 && f(-2147483648)==0 '
                b'{true -> yes(), _ -> no()} machine yes()->u8{42} machine no()->u8{9}}', 42)
    yield trial('zero-mask-still-evaluates', b'machine fail()->i32 crashes? Trap {crash Trap;} '
                b'machine main()->u8 crashes? Trap {(0i32 & fail()) as u8}', 'trap')
    yield from authored_cases('byte_conversion_refusals')


def build_scope_cases():
    packages = [('application', 0), ('library', 0), ('toolchain', 1)]
    product = [(0, b'machine main()->u8{42}'), (1, b'public machine value()->u8{9}')]
    paths = ['main.omg', 'nested/value.omg']
    default = (ROOT / 'source/library/core/defaults/build.omg').read_bytes()
    authored = b'machine build(builder:@mutable BuildPlan){builder.product=BuildProduct::Application{name:"application"};}'
    builds = [(2, 'defaults/build.omg', default), (0, 'build.omg', authored), (0, 'm/extra.omg', b'')]
    selected = [(0, 1), (1, 0), (2, 0)]
    wire, _, _, _ = encode(packages, [], product, 0, b'main', paths=paths,
                          build_sources=builds, build_entries=selected)
    buffer_length, = struct.unpack_from('<I', wire, 32)
    arena = wire[-buffer_length:]
    entries = 10 + 3 * len(packages) + 5 * len(product)
    units = entries + 2 * len(packages)
    malformed = b'\0' + struct.pack('<I', 3)

    def word(index, new):
        changed = bytearray(wire)
        struct.pack_into('<I', changed, 4 * index, new)
        return bytes(changed)

    def pending(start):
        return b'\0' + struct.pack('<II', 2, start)

    yield 'scoped-authored-build', wire, pending(arena.index(authored))
    for name, index, value in [
        ('scoped-foreign-requester', entries, 1), ('scoped-dangling-entry', entries + 1, len(builds)),
        ('scoped-foreign-build', units + 5, 1), ('scoped-shadowed-default', entries + 1, 0),
        ('scoped-untrusted-default', 10 + 2 * 3 + 2, 0),
        ('scoped-source-outside', units + 1, buffer_length + 1),
        ('scoped-path-outside', units + 4, buffer_length + 1),
    ]:
        yield name, word(index, value), malformed
    for name, replacement in [('scoped-traversal', b'./extra.omg'), ('scoped-nul', b'm/extra.om\0'),
                              ('scoped-backslash', b'm\\extra.omg')]:
        yield name, wire.replace(b'm/extra.omg', replacement), malformed
    changed = bytearray(wire)
    changed[4 * (units + 13):4 * (units + 15)] = wire[4 * (units + 8):4 * (units + 10)]
    yield 'scoped-duplicate-path', bytes(changed), malformed
    yield 'scoped-truncated', wire[:-1], malformed
    yield 'scoped-trailing', wire + b'\0', malformed
    fallback, _, _, _ = encode(packages, [], product, 0, b'main', paths=paths,
                               build_sources=builds[:1], build_entries=[(requester, 0) for requester in range(3)])
    size, = struct.unpack_from('<I', fallback, 32)
    yield 'scoped-selected-default', fallback, pending(fallback[-size:].index(default))


def rooted_application_cases():
    core = ROOT / 'source/library/core'
    service = (core / 'process/process_exit.omg').read_bytes()
    wrapper = (ROOT / 'source/library/system/process_exit/process_exit.omg').read_bytes()
    default = (core / 'defaults/build.omg').read_bytes()
    packages = [('app', 0), ('core', 1)]
    product_core = [(1, service), (1, (core / 'types/never.omg').read_bytes()),
                    (1, (core / 'process/process_exit_native.omg').read_bytes())]
    paths = ['main.omg', 'process/process_exit.omg', 'types/never.omg', 'process/process_exit_native.omg']
    bind = b'Build::bind(builder, alpha_bootstrap::ProgramEntry, |main_file|::entry_start);'
    selection = b'Build::select_provider::<|process_exit|::ProcessExit,|main_file|::NativeProcessExit>(builder,alpha_bootstrap);'
    config = (b'use main.omg as main_file;use {omega}/language/core/process/process_exit.omg; machine build(builder:@mutable BuildPlan){'
              b'builder.product=BuildProduct::Application{name:"app"};' + bind + selection + b'}')
    pure = b'public machine entry_start()->u8 {42}'
    effect = b'public machine entry_start() reaches |process_exit|::ProcessExit {|process_exit|::ProcessExit::exit_process(-257i32);}'

    def trial(name, build=config, entry=pure, outcome='root', *, fallback=default, extra=(), entry_unit=0, application_files=(), core_files=(), entry_prefix=wrapper):
        product = [(0, entry_prefix + b'\n' + entry), *product_core]
        product_paths = list(paths)
        for path, source in core_files:
            product.append((1, source))
            product_paths.append(path)
        for path, source in application_files:
            product.append((0, source))
            product_paths.append(path)
        builds = [(0, 'build.omg', build), (1, 'defaults/build.omg', fallback), *extra]
        wire, _, _, units = encode(packages, [], product, entry_unit, b'entry_start', paths=product_paths,
                                  build_sources=builds, build_entries=[(0, 0), (1, 1)])
        if outcome == 42:
            return name, wire, 42
        if outcome == 'service':
            position = units[1][1] + service.index(b'boundary trait ProcessExit')
        else:
            length, = struct.unpack_from('<I', wire, 32)
            position = wire[-length:].index(fallback if entry_unit else build)
            if isinstance(outcome, bytes):
                position += build.index(outcome)
        return name, wire, b'\0' + struct.pack('<II', 2, position)

    # Wasm locators are inert on Alpha, but even a non-activated helper must
    # resolve the two core constructors and validate the decoded coordinates.
    # Keep the actual import and syscall declarations, without pulling in
    # the unrelated export and reflection interfaces from the same file.
    declarations = (core / 'process/external_binding.omg').read_bytes()
    declarations = declarations[declarations.index(b'public data DllImport<'):
                                declarations.index(b'public data ForeignExport<')]
    native = b'use {omega}/language/core/process/external_binding.omg as link; '
    slot = b'Build::bind_native::<|files|::Files::path_open>(builder,wasm32_wasi,'
    locator = (b'|link|::ForeignBinding::DllImport{import:|link|::DllImport::WasmImport{'
               b'module:"wasi_snapshot_preview1",name:"path_open"}}'
               b');')
    operation = slot + locator
    files = [('files.omg', b'public boundary trait Files { machine path_open() -> u8 reaches Files; }')]
    def binding(name, call, outcome='root', *, imports=native, extra=()):
        build = imports + b'use files.omg; ' + config[:-1] + call + b'}'
        return trial('build-wasm-' + name, build, outcome=outcome, application_files=[*files, *extra],
                     core_files=[('process/external_binding.omg', declarations)])

    for target in ('wasm32_wasi', 'wasm32_freestanding', 'wasm32_wasi_p2', 'wasm64_wasi', 'wasm64_freestanding'):
        yield binding(target, operation.replace(b'wasm32_wasi', target.encode()), 42)
    yield binding('reordered', operation.replace(b'module:"wasi_snapshot_preview1",name:"path_open"',
                                                b'name:"\\xc3\\xa9",module:"wasi:cli/exit@0.2.0"'), 42)
    yield binding('spoofed-core', operation, imports=b'use substitute.omg as link;', extra=[('substitute.omg', declarations)])
    yield binding('wrong-member', operation.replace(b'Files::path_open', b'Files::missing'))
    yield binding('shadowed-target', b'let wasm32_wasi: Source = Source::Bundled{name:"system"};' + operation)
    yield binding('wrong-binding', operation.replace(b'::ForeignBinding', b'::DllImport'))
    yield binding('wrong-locator', operation.replace(b'::DllImport::WasmImport', b'::ForeignBinding::WasmImport'))
    yield binding('foreign-tag', operation.replace(b'::WasmImport', b'::PeByName'))
    yield binding('missing-module', operation.replace(b'module:"wasi_snapshot_preview1",', b''))
    yield binding('duplicate-name', operation.replace(b'module:', b'name:'))
    yield binding('wrong-payload', operation.replace(b'import:', b'export:'))
    yield binding('untagged', slot + b'0);')
    yield binding('desktop', operation.replace(b'wasm32_wasi', b'linux_x86_64'))
    yield binding('alpha', operation.replace(b'wasm32_wasi', b'alpha_bootstrap'))
    yield binding('empty-module', operation.replace(b'wasi_snapshot_preview1', b''))
    yield binding('empty-name', operation.replace(b'"path_open"', b'""'))
    yield binding('nul', operation.replace(b'"path_open"', b'"path\\0open"'))
    yield binding('hex-nul', operation.replace(b'wasi_snapshot_preview1', b'wasi\\x00'))
    yield binding('malformed-utf8', operation.replace(b'"path_open"', b'"\\xc0\\x80"'))
    yield binding('non-string', operation.replace(b'"path_open"', b'42'))
    yield binding('inactive-invalid', b'} machine unused(builder:@mutable BuildPlan){' + slot + b'0);')

    def literal(name, target, value, outcome='root', *, inactive=False, schema=declarations):
        imports, extra = native, []
        if b'|other|' in value:
            imports += b'use substitute.omg as other; '
            extra.append(('substitute.omg', declarations))
        call = slot.replace(b'wasm32_wasi', target) + value + b');'
        if inactive:
            call = b'} machine unused(builder:@mutable BuildPlan){' + call
        build = imports + b'use files.omg; ' + config[:-1] + call + b'}'
        return trial('build-native-literal-' + name, build, outcome=outcome, application_files=[*files, *extra],
                     core_files=[('process/external_binding.omg', schema)])

    def dll(import_value):
        return b'|link|::ForeignBinding::DllImport{import:|link|::DllImport::' + import_value + b'}'

    pe = dll(b'PeByName{library:"files.dll",export:"path_open"}')
    ordinal = dll(b'PeByOrdinal{ordinal:1,library:"files.dll"}')
    elf = dll(b'ElfVersioned{version:"LIB_1",symbol:"path_open",object:"libfiles.so"}')
    macho = dll(b'MachODylibSymbol{symbol:"_path_open",install_name:"/usr/lib/libfiles.dylib"}')
    syscall = b'|link|::ForeignBinding::Syscall{number:0}'
    windows, linux, macos = b'windows_x86_64', b'linux_x86_64', b'macos_arm64'
    yield literal('pe-name', windows, pe, 42)
    yield literal('pe-ordinal-min', b'windows_arm64', ordinal, 42)
    yield literal('pe-ordinal-max', windows, ordinal.replace(b'ordinal:1', b'ordinal:65535'), 42)
    yield literal('elf', linux, elf, 42)
    yield literal('elf-arm', b'linux_arm64', elf, 42)
    yield literal('macho', macos, macho, 42)
    # Unlike Wasm, object-format coordinates can contain non-UTF-8 bytes.
    yield literal('macho-bytes', b'macos_x86_64', macho.replace(b'_path_open', b'\\xff'), 42)
    yield literal('syscall-zero', linux, syscall, 42)
    yield literal('syscall-max', b'linux_arm64', syscall.replace(b':0', b':4294967295'), 42)
    yield literal('ordinal-typed', windows, ordinal.replace(b'ordinal:1', b'ordinal:0xffffu16'), 42)
    yield literal('syscall-typed', linux, syscall.replace(b':0', b':0xffff_ffffu64'), 42)
    yield literal('ordinal-carrier', windows, ordinal.replace(b'ordinal:1', b'ordinal:1u64'))
    yield literal('syscall-carrier', linux, syscall.replace(b':0', b':0u16'))
    yield literal('untagged-zero', linux, b'0')
    yield literal('untagged-integer', windows, b'65536')
    yield literal('untagged-uefi', b'uefi_x86_64', b'0')
    yield literal('undeclared-case', linux, syscall, schema=declarations.replace(b'case Syscall(number: u64);', b''))
    yield literal('wrong-number-type', linux, syscall, schema=declarations.replace(b'number: u64', b'number: u32'))
    yield literal('wrong-width', linux, elf, schema=declarations.replace(b'object: [u8; ObjectLength]', b'object: [u8; SymbolLength]'))
    yield literal('wrong-ordinal-type', windows, ordinal, schema=declarations.replace(b'ordinal: u16', b'ordinal: u32'))
    yield literal('wrong-application', windows, pe, schema=declarations.replace(
        b'DllImport<ObjectLength, SymbolLength, VersionLength>', b'DllImport<ObjectLength, ObjectLength, VersionLength>'))
    yield literal('outer-owner', windows, pe.replace(b'|link|', b'|other|', 1))
    yield literal('inner-owner', linux, elf.replace(b'|link|::DllImport', b'|other|::DllImport'))
    yield literal('unknown-binding', linux, syscall.replace(b'Syscall', b'Other'))
    yield literal('unknown-import', macos, macho.replace(b'MachODylibSymbol', b'Other'))
    yield literal('pe-on-uefi', b'uefi_x86_64', pe)
    yield literal('elf-on-macos', macos, elf)
    yield literal('macho-on-linux', linux, macho)
    yield literal('syscall-on-windows', windows, syscall)
    yield literal('pe-nul', windows, pe.replace(b'files.dll', b'files\\0.dll'))
    yield literal('ordinal-zero', windows, ordinal.replace(b'ordinal:1', b'ordinal:0'))
    yield literal('ordinal-overflow', windows, ordinal.replace(b'ordinal:1', b'ordinal:65536'))
    yield literal('ordinal-string', windows, ordinal.replace(b'ordinal:1', b'ordinal:"1"'))
    yield literal('elf-missing', linux, elf.replace(b'symbol:"path_open",', b''))
    yield literal('elf-duplicate', linux, elf.replace(b'version:', b'object:'))
    yield literal('elf-empty', linux, elf.replace(b'LIB_1', b''))
    yield literal('macho-hex-nul', macos, macho.replace(b'_path_open', b'_path\\x00open'))
    yield literal('macho-non-string', macos, macho.replace(b'"_path_open"', b'42'))
    yield literal('syscall-overflow', linux, syscall.replace(b':0', b':4294967296'))
    yield literal('syscall-string', linux, syscall.replace(b':0', b':"0"'))
    yield literal('syscall-field', linux, syscall.replace(b'number:', b'ordinal:'))
    yield literal('inactive-invalid', windows, pe.replace(b'export:', b'library:'), inactive=True)

    # A function table selector is checked even when the target is inert.
    layout_data = b'public boundary data LayoutStorage<T, const Policy: Layout<T>>; public trait Layout<T> { machine plan()->u64; }'
    layout_family = (b'use memory/layout.omg; public data CLayout<T> = |layout|::LayoutStorage<T, Policy<T>>; '
                     b'public Policy<T> satisfies |layout|::Layout<T> { machine plan()->u64{0} }')
    table_files = [
        ('process/external_binding.omg',
         b"use types/reflect.omg as reflection; public data FunctionFieldBinding<'text> {"
         b"table:|reflection|::ParameterInfo<'text>; field:|reflection|::FieldInfo<'text>; }"),
        ('types/reflect.omg',
         b"public data ParameterInfo<'text>{ bytes:@'text [u8]; } public data FieldInfo<'text>{ bytes:@'text [u8]; } "
         b'public machine parameter(declaration: ())->ParameterInfo crashes Trap { crash Trap; } '
         b'public machine field(declaration: ())->FieldInfo crashes Trap { crash Trap; }'),
        ('memory/layout.omg', layout_data),
        ('memory/c_layout.omg', layout_family),
        ('tables.omg', b'use memory/c_layout.omg; public data Fields { read:address; status:u64; } '
                       b'public data Other { read:address; } public data Table = |c_layout|::CLayout<Fields>;'),
    ]
    firmware = (b'use tables.omg; public boundary trait Firmware { '
                b'machine read(this:@|tables|::Fields,value:u64)->u64 reaches Firmware; '
                b'machine next(value:u64,this:@|tables|::Table)->u64 reaches Firmware; '
                b'machine consume(this:|tables|::Fields)->u64 reaches Firmware; }')
    imports = (b'use {omega}/language/core/firmware.omg; use {omega}/language/core/tables.omg; '
               b'use {omega}/language/core/process/external_binding.omg as native; '
               b'use {omega}/language/core/types/reflect.omg as reflect; ')
    formal = b'table:|reflect|::parameter(|firmware|::Firmware::read::this)'
    address = b'field:|reflect|::field(|tables|::Fields::read)'
    local = (b"let slot:|native|::FunctionFieldBinding<'selection> = |native|::FunctionFieldBinding {"
             + formal + b',' + address + b'};')
    issue = b'Build::bind_native::<|firmware|::Firmware::read>(builder,uefi_x86_64,slot);'
    def table_case(name, body, outcome='root', *, helper=b'', prefix=imports, others=(), interface=firmware,
                   family=layout_family, family_name=b'CLayout'):
        build = prefix + config[:-1].replace(b'build(', b"build<'selection>(") + body + b'}' + helper
        files = [(path, family if path == 'memory/c_layout.omg' else content.replace(b'CLayout', family_name))
                 for path, content in table_files]
        files.append(('firmware.omg', interface))
        return trial('build-table-' + name, build, outcome=outcome, core_files=files, application_files=others)

    yield table_case('direct', local + issue, 42)
    yield table_case('reordered', local.replace(formal + b',' + address, address + b',' + formal) + issue, 42)
    layout_slot = (local + issue).replace(b'Firmware::read', b'Firmware::next')
    yield table_case('layout', layout_slot, 42)
    applied = b'use memory/c_layout.omg; ' + firmware.replace(b'|tables|::Table', b'|c_layout|::CLayout<|tables|::Fields>')
    yield table_case('layout-applied', layout_slot, 42, interface=applied)
    yield table_case('layout-by-value', layout_slot, interface=applied.replace(b'this:@', b'this:'))
    yield table_case('layout-other-owner', layout_slot, interface=applied.replace(b'::Fields>', b'::Other>'))
    custom = layout_family.replace(b'CLayout', b'Envelope').replace(
        b'Policy<T> satisfies |layout|::Layout<T>', b'Policy<U> satisfies |layout|::Layout<U>')
    yield table_case('layout-renamed', layout_slot, 42, family=custom, family_name=b'Envelope')
    yield table_case('layout-wrong-value', layout_slot, family=layout_family.replace(b'LayoutStorage<T,', b'LayoutStorage<u64,'))
    yield table_case('layout-wrong-policy', layout_slot, family=layout_family.replace(b'Policy<T>>', b'Policy<u64>>'))
    yield table_case('layout-wrong-contract', layout_slot, family=layout_family.replace(b'Layout<T> {', b'Layout<u64> {'))
    yield table_case('layout-lookalike', layout_slot, family=b'public data Storage<T>{ value:T; } public data CLayout<T> = Storage<T>;')
    yield table_case('mutable', local + issue, 42, interface=firmware.replace(b'this:@', b'this:@mutable '))
    yield table_case('write-only', local + issue, interface=firmware.replace(b'this:@', b'this:@write '))
    yield table_case('private-service', local + issue, interface=firmware.replace(b'public boundary', b'boundary'))
    yield table_case('unbound', issue)
    yield table_case('too-late', issue + local)
    yield table_case('wrong-local', b'let slot: Source = Source::Bundled{name:"system"};' + issue)
    yield table_case('wrong-parameter', local.replace(b'::this', b'::value') + issue)
    yield table_case('unknown-parameter', local.replace(b'::this', b'::unknown') + issue)
    yield table_case('different-slot', local + issue.replace(b'Firmware::read', b'Firmware::next'))
    yield table_case('unborrowed', (local + issue).replace(b'Firmware::read', b'Firmware::consume'))
    yield table_case('wrong-owner', local.replace(b'Fields::read', b'Other::read') + issue)
    yield table_case('wrong-field', local.replace(b'Fields::read', b'Fields::status') + issue)
    yield table_case('missing-field', local.replace(b'Fields::read', b'Fields::absent') + issue)
    yield table_case('wrong-reflection', local.replace(b'::parameter(', b'::field(') + issue)
    yield table_case('spoofed-binding', local + issue,
                     prefix=imports.replace(b'{omega}/language/core/process/external_binding.omg', b'impostor.omg'),
                     others=[('impostor.omg', table_files[0][1].replace(b'types/reflect.omg',
                                                                       b'{omega}/language/core/types/reflect.omg'))])
    yield table_case('spoofed-reflection', local + issue,
                     prefix=imports.replace(b'{omega}/language/core/types/reflect.omg', b'impostor.omg'),
                     others=[('impostor.omg', table_files[1][1])])
    yield table_case('duplicate-field', local.replace(b'field:', b'table:') + issue)
    yield table_case('unknown-lifetime', local.replace(b"'selection", b"'missing") + issue)
    yield table_case('alpha', local + issue.replace(b'uefi_x86_64', b'alpha_bootstrap'))
    yield table_case('wasm', local + issue.replace(b'uefi_x86_64', b'wasm32_wasi'))
    helper = b"machine other<'selection>(builder:@mutable BuildPlan){"
    second = (local + issue).replace(b'Firmware::read', b'Firmware::next').replace(b'slot', b'another')
    called = helper + local + issue + second + b'}'
    yield table_case('called-helper', b'other(builder);', 42, helper=called)
    yield table_case('earlier-slot', b'other(builder);', helper=called.replace(b',another);', b',slot);'))
    yield table_case('unreached-invalid', b'', helper=helper + local.replace(b'Fields::read', b'Other::read') + issue + b'}')
    yield table_case('other-scope', issue, helper=helper + local + b'}')

    yield trial('literal-in-service-position', config.replace(b'|process_exit|::ProcessExit,', b'4096,'))
    yield trial('literal-in-provider-position', config.replace(b'|main_file|::NativeProcessExit>', b'true>'))
    yield trial('build-bound-entry', outcome=42)
    shadow = b'let alpha_bootstrap: Source = Source::Bundled {name:"system"};'
    yield trial('build-target-used-before-local', config.replace(selection, selection + shadow), outcome=42)
    yield trial('build-target-hidden-by-local', config.replace(selection, shadow + selection))
    yield trial('build-target-slot-with-local', config.replace(bind, shadow + bind).replace(selection, b''), outcome=42)

    enable = b'Optimizations::enable(@mutable builder.optimizations,Optimization::ControlFlowCleanup);'
    helper = b'machine profile(builder:@mutable BuildPlan){' + enable + b'}'
    yield trial('build-inactive-optimization', config + helper, outcome=42)
    yield trial('build-selected-optimization-awaits-backend', config[:-1] + b'profile(builder);}' + helper,
                outcome=enable)

    wasm_targets = (b'wasm32_wasi', b'wasm32_freestanding', b'wasm32_wasi_p2', b'wasm64_wasi', b'wasm64_freestanding')
    wasm_bindings = b''.join(b'Build::bind(builder,' + target + b'::ProgramEntry,|main_file|::entry_start);'
                             for target in wasm_targets)
    yield trial('build-concrete-wasm-entries', config[:-1] + wasm_bindings + b'}', outcome=42)
    yield trial('build-duplicate-wasm-entry', config[:-1] + wasm_bindings + wasm_bindings + b'}')
    yield trial('build-absent-wasm-entry', config[:-1] + wasm_bindings.replace(b'|main_file|::entry_start', b'|main_file|::absent') + b'}')
    yield trial('build-interpreter-entry-without-slot',
                config[:-1] + b'Build::bind(builder,interpreter::ProgramEntry,|main_file|::entry_start);}')
    profiles = (b'cross_platform_cli', b'local_unchecked', b'interpreter')
    selections = b''.join(selection.replace(b'alpha_bootstrap', target) for target in (*wasm_targets, *profiles))
    yield trial('build-wasm-and-profile-selections', config[:-1] + selections + b'}', outcome=42)
    yield trial('build-duplicate-wasm-selection', config[:-1] + selections + selection.replace(b'alpha_bootstrap', wasm_targets[0]) + b'}')
    yield trial('build-entry-without-selection', config.replace(selection, b''), outcome=42)
    yield trial('build-selection-grants-no-domain', entry=effect, outcome='service')
    # Fixed inputs from e3055ccf0319 preserve the packet and table checks after compiler retirement.
    fixtures = ROOT / 'tests/bootstrap/independent/fixtures/construction'
    input_driver = (fixtures / 'last_row.omg').read_bytes()
    packet_storage = (fixtures / 'input.omg').read_bytes()
    input_build = b'use native_exit.omg;' + config.replace(b'|main_file|::NativeProcessExit', b'|native_exit|::NativeProcessExit')
    yield trial('construction-input-reader', input_build, input_driver, 'service', entry_prefix=b'',
                application_files=[('input.omg', packet_storage), ('native_exit.omg', wrapper)])
    table_driver = (fixtures / 'source_tables.omg').read_bytes()
    table_checker = (fixtures / 'build_sources.omg').read_bytes()
    yield trial('construction-source-tables', input_build, table_driver, 'service', entry_prefix=b'',
                application_files=[('input.omg', packet_storage), ('build_sources.omg', table_checker),
                                   ('native_exit.omg', wrapper)])
    yield trial('build-missing-provider-no-domain', config.replace(selection, b''), effect, 'service')
    yield trial('build-unknown-provider', config.replace(b'NativeProcessExit>', b'NoSuchProvider>'))
    yield trial('build-handle-shadows-file-alias', config.replace(b'builder', b'main_file'))
    yield trial('build-handle-shadows-target', config.replace(b'builder', b'alpha_bootstrap'))
    yield trial('build-other-receiver', config.replace(b'builder.product', b'other.product'))
    yield trial('build-bare-operation', config.replace(b'builder.product', b'product'))
    yield trial('build-wrong-entry-file', entry_unit=1)
    yield trial('build-wrong-role-name', config.replace(b'"app"', b'"other"'))
    yield trial('build-other-target', config.replace(b'alpha_bootstrap::ProgramEntry', b'other::ProgramEntry'))
    yield trial('build-unresolved-entry', config.replace(b'|main_file|::entry_start)', b'|main_file|::absent)'))
    yield trial('build-unresolved-import', config.replace(b'use {omega}/language/core/process/process_exit.omg;', b''))
    yield trial('build-unfinished', config[:-1] + b'Build::unknown(builder);}')
    # The same local helper and declaration can appear in three deployments.
    # Only execution of its Alpha selection supplies this target's provider.
    helper = b'machine configure(handle: @mutable BuildPlan){' + selection.replace(b'builder', b'handle') + b'}'
    hosted = selection.replace(b'alpha_bootstrap', b'linux_x86_64').replace(b'builder', b'handle')
    called = config.replace(selection, b'configure(builder);') + helper[:-1] + hosted + b'}'
    yield trial('build-called-helper', called, effect, 'service')
    yield trial('build-hosted-helper', called.replace(selection.replace(b'builder', b'handle'), b''), effect, 'service')
    yield trial('build-unreached-helper', called.replace(b'configure(builder);', b''), effect, 'service')
    yield trial('build-pure-through-helper', called, outcome=42)

    # A deferred Product machine is parsed in its own file when Build calls it.
    # Preserve the parser's disposition and byte offset through scope restoration.
    imported = b'use helpers.omg; ' + config[:-1] + b'|helpers|::configure(builder);}'
    for name, body, code, token in [
        ('missing-name', b'let : u8 = 3;', 1, b': u8'),
        ('missing-expression', b'let value: u8 = ;', 2, b';'),
        # Whole-file lexical errors take priority over the earlier missing name.
        ('invalid-utf8', b'let : u8 = 3; // \xff\n', 1, b'\xff'),
        ('unterminated-comment', b'let : u8 = 3; /*', 1, b'/*'),
    ]:
        helper_source = b'machine configure(builder:@mutable BuildPlan){' + body + b'}'
        label, packet, _ = trial('build-imported-' + name, imported,
                                 application_files=[('helpers.omg', helper_source)])
        size, = struct.unpack_from('<I', packet, 32)
        position = packet[-size:].index(helper_source) + helper_source.index(token)
        yield label, packet, b'\0' + struct.pack('<II', code, position)

    yield trial('build-recursive-helper', called[:-1] + b'configure(handle);}')
    yield trial('build-wrong-helper-argument', called.replace(b'configure(builder);', b'configure(other);'))
    yield trial('build-duplicate-target', called[:-1] + hosted + b'}')
    yield trial('build-unknown-target', called.replace(b'linux_x86_64', b'unknown_target'))
    yield trial('build-unresolved-hosted-provider', called.replace(hosted, hosted.replace(b'NativeProcessExit', b'Missing')))
    yield trial('build-unissued-provider-designator', called.replace(b'configure(builder);', b'').replace(
        hosted, hosted.replace(b'NativeProcessExit', b'Missing')), outcome=42)

    def successor(path):
        return (b'machine build(builder: @mutable BuildPlan) { builder.product = '
                b'BuildProduct::InterpretedBuild { entry: "' + path + b'" }; }\n')

    first = successor(b'product.omg')
    final = (0, 'product.omg', config)
    yield trial('build-current-package-successor', first, effect, 'service', extra=[final])
    yield trial('build-nested-successor-chain', successor(b'config/prepare.omg'), outcome=42,
                extra=[final, (0, 'config/prepare.omg', first)])
    yield trial('build-successor-missing', successor(b'absent.omg'), extra=[final])
    yield trial('build-successor-traversal', successor(b'../product.omg'), extra=[final])
    yield trial('build-successor-foreign', first, extra=[(1, 'product.omg', config)])
    yield trial('build-successor-unused-file', first, extra=[final, (0, 'unused.omg', config)])
    yield trial('build-successor-cycle', successor(b'loop.omg'),
                extra=[(0, 'loop.omg', successor(b'build.omg')), final])
    yield trial('build-successor-wrong-receiver', first.replace(b'builder.product', b'other.product'), extra=[final])
    yield trial('build-successor-extra-operation', first.replace(b'builder.product', b'Build::unknown(builder); builder.product'),
                extra=[final])

    yield trial('build-nonempty-default', fallback=b'machine build(builder:@mutable BuildPlan){Build::unknown(builder);}')
    yield trial('build-additional-unit', extra=[(0, 'helper.omg', b'machine helper(){}')])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path, help='new directory for input, results and Alpha tapes')
    parser.add_argument("--case", action="append", help="run the named case (repeatable; default: all)")
    route = parser.add_mutually_exclusive_group()
    route.add_argument('--constructor', type=Path, help='compiled Epsilon construction executable')
    route.add_argument('--evaluator', type=Path, help='source-built Epsilon evaluator')
    add_invocation_budget(parser)
    args = parser.parse_args()
    work = args.output.resolve()
    work.mkdir(parents=True)
    if args.evaluator:
        evaluator = pack('bootstrap/epsilon/interpreter/epsilon_compiler.delta.sources', work / 'evaluator.delta')
        compiler = pack('bootstrap/omega/compiler/omega_compiler.epsilon.sources', work / 'omega.epsilon')
        compiler += (ROOT / 'bootstrap/omega/construct_omega.epsilon').read_bytes()
    subjects = [*authored_cases('service_identity'), *terminal_cases(), *provider_cases(),
                *atomic_borrow_cases(), *console_stream_cases(), *byte_output_cases(), *byte_input_cases(ROOT), *build_scope_cases(),
                *rooted_application_cases()]
    unknown = set(args.case or ()) - {name for name, _, _ in subjects}
    if unknown:
        parser.error(f"unknown cases {sorted(unknown)}")
    for name, packet, expected in subjects:
        if args.case and name not in args.case:
            continue
        (work / f'{name}.input').write_bytes(packet)
        if args.evaluator:
            request = epsilon_request(evaluator, compiler, packet)
            (work / f'{name}.eereq').write_bytes(request)
            runner = args.evaluator
        elif args.constructor:
            runner, request = args.constructor, packet
        else:
            continue
        code, observed = execute(runner.resolve(), request, args.seconds)
        (work / f'{name}.output').write_bytes(observed)
        if code:
            raise SystemExit(f'{name}: host exit {code}')
        if expected is None or isinstance(expected, int) or expected == 'trap':
            if not observed.startswith(bytes(5)) or len(observed) <= 5:
                raise SystemExit(f'{name}: expected compiled tape, got {observed[:32].hex()}')
            tape = work / f'{name}.tape'
            tape.write_bytes(observed[5:])
            program = work / name
            stamp(tape, program)
            code, output = execute(program, timeout=args.seconds)
            if expected == 'trap':
                if output or (code != -signal.SIGILL and code & 0xffffffff != 0xc000001d):
                    raise SystemExit(f'{name}: expected Alpha Trap, got {code} with {output!r}')
                print(f'{name}: Alpha Trap', flush=True)
            else:
                expected_status = 42 if expected is None else expected
                if (code, output) != (expected_status, b''):
                    raise SystemExit(f'{name}: expected Alpha exit {expected_status} and empty stdout, got {code} and {output!r}')
                print(f'{name}: Alpha exit {code}', flush=True)
        elif observed != expected:
            raise SystemExit(f'{name}: expected {expected.hex()}, got {observed[:32].hex()}')
        else:
            if len(observed) == 5:
                print(f'{name}: malformed framing', flush=True)
            else:
                print(f'{name}: refusal at byte {int.from_bytes(observed[5:], "little")}', flush=True)


if __name__ == '__main__':
    main()
