#!/usr/bin/env python3
"""Exercise indexed and dynamic receivers in the Epsilon-to-Delta compiler.

Compares compiled native execution against the seed-built Epsilon evaluator
on indexed array elements, nested fields, 2D arrays, local array copies,
grouped receivers, binder arrays, indexed boundary receivers, evaluation order,
IndexRange/ByteRange traps, and negative refusal twins.
"""
import argparse
import hashlib
import importlib.util
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[4]
FIXTURES = Path(__file__).resolve().parent
SPEC = importlib.util.spec_from_file_location('epsilon_composition', FIXTURES / 'composition.py')
composition = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(composition)


def load_support():
    support_dir = ROOT / 'bootstrap/delta/compiler/support'
    chunks = []
    for line in (support_dir / 'support.gamma.sources').read_text().splitlines():
        parts = line.split()
        if parts and parts[0] == 'member':
            chunks.append((support_dir / parts[4]).read_bytes())
    return b''.join(chunks)


def load_evaluator_closure():
    base = ROOT / 'bootstrap/epsilon/interpreter'
    chunks = []
    for row in (base / 'epsilon_compiler.delta.sources').read_text().splitlines()[1:]:
        _, _, size, digest, name = row.split()
        data = (base / name).read_bytes()
        assert len(data) == int(size) and hashlib.sha256(data).hexdigest() == digest, name
        chunks.append(data)
    return b''.join(chunks)


def build_delta(delta_compiler, gamma_compiler, support, delta_source, output_path):
    header = b'DCREQ\x01\x00\x00' + struct.pack('<II', 1, len(delta_source))
    gamma_proc = subprocess.run(
        [str(delta_compiler)], input=header + delta_source + support, capture_output=True
    )
    assert gamma_proc.returncode == 0 and gamma_proc.stderr == b'', (
        output_path.name, gamma_proc.returncode, gamma_proc.stderr[:200], gamma_proc.stdout[:200]
    )
    elf_proc = subprocess.run(
        [str(gamma_compiler)], input=gamma_proc.stdout, capture_output=True
    )
    assert elf_proc.returncode == 0 and elf_proc.stderr == b'', (
        output_path.name, elf_proc.returncode, elf_proc.stderr[:200]
    )
    output_path.write_bytes(elf_proc.stdout)
    output_path.chmod(0o755)
    return output_path


def observe(executable, stdin_bytes=b''):
    proc = subprocess.run([str(executable)], input=stdin_bytes, capture_output=True)
    assert proc.returncode == 0 and proc.stderr == b'', (
        executable.name, proc.returncode, proc.stderr[:200]
    )
    return proc.stdout


def eereq(closure_digest, source, stdin_bytes):
    return (
        b'EEREQ\x01\x00\x00'
        + struct.pack('<III', 1, len(source), len(stdin_bytes))
        + closure_digest
        + source
        + stdin_bytes
    )


def run_suite(host_dir, work_dir):
    delta_compiler = host_dir / 'program'
    gamma_compiler = host_dir / 'gamma-compiler'
    support = load_support()
    closure = load_evaluator_closure()
    closure_digest = hashlib.sha256(closure).digest()

    epsilon_compiler = build_delta(
        delta_compiler, gamma_compiler, support,
        composition.compiler_source(closure), work_dir / 'epsilon-compiler'
    )
    evaluator = build_delta(
        delta_compiler, gamma_compiler, support,
        closure + (ROOT / 'bootstrap/epsilon/interpreter.delta').read_bytes(),
        work_dir / 'epsilon-evaluator'
    )

    def eval_ref(source, stdin_bytes=b''):
        return observe(evaluator, eereq(closure_digest, source, stdin_bytes))

    console = (FIXTURES / 'console.epsilon').read_bytes()
    source = console + (FIXTURES / 'storage/indexed_receivers_main.epsilon').read_bytes()

    observation = observe(epsilon_compiler, source)
    assert observation.startswith(b'compiled-storage\n'), observation[:120]
    linked = composition.linked_program(observation)
    program = build_delta(delta_compiler, gamma_compiler, support, linked, work_dir / 'indexed-receivers')

    expected_cases = [
        ('positive-all', b'\x00', b'\x00' + struct.pack('<i', 42) + b'ABO'),
        ('trap-oob-high-data', b'\x01', b'\x01\x06X'),
        ('trap-oob-neg-data', b'\x02', b'\x01\x06X'),
        ('trap-oob-before-arg-trap', b'\x03', b'\x01\x06X'),
        ('trap-in-bounds-arg-trap', b'\x04', b'\x01\x05XY'),
    ]
    for label, stdin_bytes, expected in expected_cases:
        compiled_out = observe(program, stdin_bytes)
        eval_out = eval_ref(source, stdin_bytes)
        assert compiled_out == expected, (label, 'compiled', compiled_out, expected)
        assert eval_out == expected, (label, 'evaluator', eval_out, expected)
        print(f'PASS {label}: {compiled_out.hex()}', flush=True)

    # Negative twin 1: calling a @mutable self machine on an immutable view element must reject.
    view_receiver = console + (
        b'data Slot { value: i32; }\n'
        b'machine Slot::bump(@mutable self, delta: i32) -> i32 { self.value = self.value + delta; return self.value; }\n'
        b'machine bad(view: @[Slot]) -> i32 { return view[0].bump(1); }\n'
        b'data Main { console: Console; }\n'
        b'machine Main::main(@mutable self) { self.console.exit_process(0); }\n'
    )
    comp_ref = observe(epsilon_compiler, view_receiver)
    eval_rej = eval_ref(view_receiver)
    assert comp_ref.startswith(b'rejected '), comp_ref
    _, comp_code, comp_off = comp_ref.decode().split()
    assert eval_rej == bytes([2, int(comp_code)]) + struct.pack('<I', int(comp_off)), (comp_ref, eval_rej)
    print(f'PASS negative-view-receiver: {comp_ref.decode()}', flush=True)

    # Negative twin 2: calling a @mutable self machine on a non-place temporary must reject.
    temp_receiver = console + (
        b'data Slot { value: i32; }\n'
        b'machine Slot::bump(@mutable self, delta: i32) -> i32 { self.value = self.value + delta; return self.value; }\n'
        b'machine copy_slot(s: Slot) -> Slot { return s; }\n'
        b'data Main { console: Console; slot: Slot; }\n'
        b'machine Main::main(@mutable self) { let r: i32 = copy_slot(self.slot).bump(1); self.console.exit_process(r); }\n'
    )
    comp_ref2 = observe(epsilon_compiler, temp_receiver)
    eval_rej2 = eval_ref(temp_receiver)
    assert comp_ref2.startswith(b'rejected '), comp_ref2
    _, comp_code2, comp_off2 = comp_ref2.decode().split()
    assert eval_rej2 == bytes([2, int(comp_code2)]) + struct.pack('<I', int(comp_off2)), (comp_ref2, eval_rej2)
    print(f'PASS negative-temp-receiver: {comp_ref2.decode()}', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--host', type=Path, help='Existing directory containing program and gamma-compiler')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix='epsilon-indexed-receivers-') as tmp:
        work_dir = Path(tmp)
        if args.host is not None:
            host_dir = args.host
        else:
            host_dir = work_dir / 'host'
            subprocess.run(
                [str(ROOT / 'tests/bootstrap/linux_x86_64/bootstrap'), '--delta', str(ROOT), str(host_dir)],
                check=True,
            )
        run_suite(host_dir, work_dir)


if __name__ == '__main__':
    main()
