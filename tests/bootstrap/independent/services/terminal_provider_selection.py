"""Exercise the checked ProcessExit declaration and the target that selects its body."""
import struct
from pathlib import Path

from construct import encode


LIBRARY = Path(__file__).resolve().parents[4] / 'source/library'
WASI = 'process_exit/platforms/wasm/wasm32_wasi/process_exit_impl.omg'
WASI_P2 = 'process_exit/platforms/wasm/wasm32_wasi_p2/process_exit_impl.omg'


def deployments():
    packages = [('app', 0), ('system', 2), ('core', 1)]
    paths = [(1, 'process_exit/process_exit.omg'), (1, WASI), (1, WASI_P2), (1, 'calling/calling.omg'),
             (1, 'calling/platforms/wasm/wasm32_wasi/calling.omg'), (1, 'calling/platforms/wasm/wasm32_wasi_p2/calling.omg'),
             (2, 'process/process_exit.omg'), (2, 'types/never.omg'),
             (2, 'process/process_exit_native.omg'), (2, 'collections/byte_observation.omg')]
    source = [(owner, (LIBRARY / ('system' if owner == 1 else 'core') / path).read_bytes())
              for owner, path in paths]
    app = (b'use main.omg as program; use {omega}/build/dependency.omg;'
           b'machine build(builder:@mutable BuildPlan){'
           b'builder.product=BuildProduct::Application{name:"app"};'
           b'let system: DependencyRegistration = Build::dependency(builder,'
           b'|dependency|::from_source(Source::Bundled{name:"system"}));'
           b'Build::bind(builder,alpha_bootstrap::ProgramEntry,|program|::entry_start);}')
    imports = (b'use {omega}/language/core/process/process_exit.omg as slot; use process_exit/process_exit.omg as native;'
               + f'use {WASI} as preview1; use {WASI_P2} as preview2;'.encode())
    native = b'|native|::NativeProcessExit'
    wasi = b'|preview1|::Wasm32WasiProcessExit'
    preview2 = b'|preview2|::Wasm32WasiP2ProcessExit'

    def select(provider, target):
        return b'Build::select_provider::<|slot|::ProcessExit,' + provider + b'>(builder,' + target + b');'

    for name, alpha, mutation in [('wasi-exit-other-target', native, None),
                                  ('wasi-exit-selected-on-alpha', wasi, None),
                                  ('wasi-exit-wrong-signature', native, b'wrong-signature'),
                                  ('wasi-exit-wrong-slot', native, b'wrong-slot')]:
        supplier = (imports + b'machine build(builder:@mutable BuildPlan){'
                    b'builder.product=BuildProduct::Package{name:"system"};'
                    + select(alpha, b'alpha_bootstrap') + select(wasi, b'wasm32_wasi')
                    + select(preview2, b'wasm32_wasi_p2') + b'}'
                    + b'machine inactive(builder:@mutable BuildPlan){' + select(wasi, b'alpha_bootstrap') + b'}')
        product = [(0, b'public machine entry_start()->u8{42}'), *source]
        wasm_unit = 2
        original = product[wasm_unit][1]
        member = b'machine exit_process('
        assert original.count(member) == 1
        if mutation == b'wrong-signature':
            assert original.count(b'return_code: i32') == 1
            product[wasm_unit] = (1, original.replace(b'return_code: i32', b'return_code: bool8'))
        elif mutation == b'wrong-slot':
            replacement = b'machine other_exit('
            product[wasm_unit] = (1, original.replace(member, replacement))
            member = replacement
        files = [(0, 'build.omg', app), (1, 'build.omg', supplier),
                 (2, 'defaults/build.omg', (LIBRARY / 'core/defaults/build.omg').read_bytes())]
        packet, _, _, units = encode(packages, [(0, 1, 'system')], product, 0, b'entry_start',
                                     paths=['main.omg', *(path for _, path in paths)],
                                     build_sources=files, build_entries=[(0, 0), (1, 1), (2, 2)])
        expected = 42
        if mutation or alpha == wasi:
            coordinate = units[wasm_unit][1] + product[wasm_unit][1].index(member) + len(b'machine ')
            expected = b'\0' + struct.pack('<II', 1 if mutation else 2, coordinate)
        yield name, packet, b'pkg/app\0pkg/system\0pkg/core\0', expected


    # The imported helper has its own receiver and import aliases. A dormant
    # local Build helper validates the imported body without issuing its call.
    helper_imports = (b'use {omega}/language/core/process/process_exit.omg as exit_slot;'
                      b'use process_exit/process_exit.omg as local_exit;')
    request = (b'Build::select_provider::<|exit_slot|::ProcessExit,|local_exit|::NativeProcessExit>'
               b'(plan,alpha_bootstrap);')
    invoke = b'|helpers|::configure(builder);'
    imported_files = [(owner, path, body) for (owner, path), (_, body) in zip(paths, source, strict=True)
                      if path in ('process_exit/process_exit.omg', 'process/process_exit.omg', 'types/never.omg',
                                  'process/process_exit_native.omg')]
    # Each outcome identifies the consumer that can accept or refuse the Build.
    for name, active, dormant, helper_request, shadow, outcome in [
            ('imported-provider-reached', invoke, b'', request, b'', 42),
            ('imported-provider-exits', invoke, b'', request, b'', -257),
            ('imported-provider-unissued-exit', b'', invoke, request, b'', 'missing-exit-provider'),
            ('imported-provider-inactive', select(native, b'alpha_bootstrap'), invoke, request, b'', 42),
            ('imported-provider-duplicate', invoke + invoke, b'', request, b'', 'invalid-build'),
            ('imported-provider-missing-inactive', b'', invoke, request.replace(b'::NativeProcessExit', b'::Missing'), b'', 42),
            ('imported-provider-missing-reached', invoke, b'', request.replace(b'::NativeProcessExit', b'::Missing'), b'', 'invalid-build'),
            ('imported-provider-malformed-inactive', b'', invoke, request.replace(b'|local_exit|::NativeProcessExit', b'42u8'), b'', 'invalid-build'),
            ('imported-provider-shadowed-plan', invoke, b'', request, b'data BuildPlan {}', 'invalid-build')]:
        supplier = (b'use {omega}/language/core/process/process_exit.omg as slot; use process_exit/process_exit.omg as native;'
                    b'use helpers.omg as helpers; machine build(builder:@mutable BuildPlan){'
                    b'builder.product=BuildProduct::Package{name:"system"};' + active + b'}'
                    + b'machine dormant(builder:@mutable BuildPlan){' + dormant + b'}')
        helper = helper_imports + shadow + b'machine configure(plan:@mutable BuildPlan){' + helper_request + b'}'
        observes_exit = outcome in (-257, 'missing-exit-provider')
        entry = (b'use {omega}/language/core/process/process_exit.omg as slot;'
                 b'public machine entry_start() reaches |slot|::ProcessExit {'
                 b'|slot|::ProcessExit::exit_process(-257i32);}'
                 if observes_exit else b'public machine entry_start()->u8{42}')
        product = [(0, entry), *((owner, body) for owner, _, body in imported_files), (1, helper)]
        files = [(0, 'build.omg', app), (1, 'build.omg', supplier),
                 (2, 'defaults/build.omg', (LIBRARY / 'core/defaults/build.omg').read_bytes())]
        packet, _, _, units = encode(packages, [(0, 1, 'system')], product, 0, b'entry_start',
                                 paths=['main.omg', *(path for _, path, _ in imported_files), 'helpers.omg'],
                                 build_sources=files, build_entries=[(0, 0), (1, 1), (2, 2)])
        expected = outcome
        if outcome == 'invalid-build':
            size, = struct.unpack_from('<I', packet, 32)
            expected = b'\0' + struct.pack('<II', 2, packet[-size:].index(app))
        elif outcome == 'missing-exit-provider':
            service = 'process/process_exit.omg'
            index = next(i for i, (_, path, _) in enumerate(imported_files, start=1) if path == service)
            coordinate = units[index][1] + product[index][1].index(b'boundary trait ProcessExit')
            expected = b'\0' + struct.pack('<II', 2, coordinate)
        yield name, packet, b'pkg/app\0pkg/system\0pkg/core\0', expected
