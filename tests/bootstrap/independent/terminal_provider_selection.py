"""Exercise the checked ProcessExit declaration and the target that selects its body."""
import struct
from pathlib import Path

from construct import encode


LIBRARY = Path(__file__).resolve().parents[3] / 'source/library'
WASI = 'targets/wasm32_wasi/process_exit_impl.omg'
WASI_P2 = 'targets/wasm32_wasi_p2/process_exit_impl.omg'


def deployments():
    packages = [('app', 0), ('system', 2), ('core', 1)]
    paths = [(1, 'process_exit.omg'), (1, WASI), (1, WASI_P2), (1, 'calling.omg'),
             (1, 'targets/wasm32_wasi/calling.omg'), (1, 'targets/wasm32_wasi_p2/calling.omg'),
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
    imports = (b'use {omega}/language/core/process/process_exit.omg as slot; use process_exit.omg as native;'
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
        member = b'machine exit_process(return_code: i32)'
        if mutation:
            replacement = (b'machine exit_process(return_code: bool)' if mutation == b'wrong-signature'
                           else b'machine other_exit(return_code: i32)')
            assert original.count(member) == 1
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
