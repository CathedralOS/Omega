"""Product obligations for target-sealed core implementations."""
from pathlib import Path
import struct

from construct import encode


LIBRARY = Path(__file__).resolve().parents[4] / 'source/library'


def deployments():
    app = (b'use main.omg as program; use {omega}/build/dependency.omg;'
           b'machine build(builder:@mutable BuildPlan){builder.product=BuildProduct::Application{name:"app"};'
           b'_ = Build::dependency(builder,|dependency|::from_source(Source::Bundled{name:"system"}));'
           b'Build::bind(builder,alpha_bootstrap::ProgramEntry,|program|::entry_start);}')
    program = b'public machine entry_start() -> u8 reaches none {42}'
    primitives = (LIBRARY / 'core/wasm_primitives.omg').read_bytes()
    wait = (LIBRARY / 'core/concurrency/wait_wake.omg').read_bytes()
    default = (LIBRARY / 'core/defaults/build.omg').read_bytes()
    supplier = (LIBRARY / 'system/virtual_memory/platforms/wasm/primitives_bindings.omg').read_bytes()
    build = (b'use virtual_memory/platforms/wasm/primitives_bindings.omg as wasm;'
             b'machine build(builder:@mutable BuildPlan){builder.product=BuildProduct::Package{name:"system"};'
             b'|wasm|::configure(builder);}')

    def case(name, bindings=supplier, core=primitives, wait_wake=wait, refusal=None):
        units = [(0, program), (2, core), (2, wait_wake), (1, bindings)]
        files = [(0, 'build.omg', app), (1, 'build.omg', build), (2, 'defaults/build.omg', default)]
        wire, _, _, rows = encode(
            [('app', 0), ('system', 2), ('core', 1)], [(0, 1, 'system')], units, 0, b'entry_start',
            paths=['main.omg', 'wasm_primitives.omg', 'concurrency/wait_wake.omg',
                   'virtual_memory/platforms/wasm/primitives_bindings.omg'],
            build_sources=files, build_entries=[(0, 0), (1, 1), (2, 2)])
        expected = 42
        if refusal:
            expected = struct.pack('<BII', 0, 2, rows[1][1] + core.index(refusal))
        return 'sealed-' + name, wire, b'pkg/app\0pkg/system\0pkg/core\0', expected

    memory = b'WasmMemoryNativeProvider'
    threads = b'WasmThreadsNativeProvider'
    yield case('wasm')
    yield case('indexed', bindings=supplier + b' ' * 32768)
    yield case('wrong-target', bindings=supplier.replace(b'wasm64_wasi', b'alpha_bootstrap', 1), refusal=memory)
    yield case('foreign-target', bindings=supplier.replace(b'wasm32_wasi_p2', b'linux_x86_64'), refusal=memory)
    yield case('wrong-signature', core=primitives.replace(b'delta_pages: u64', b'delta_pages: i64'), refusal=memory)
    yield case('wrong-reach', wait_wake=wait.replace(b'blocks?', b'blocks false'), refusal=threads)
