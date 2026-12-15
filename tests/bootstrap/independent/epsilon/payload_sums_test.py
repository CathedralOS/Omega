#!/usr/bin/env python3
"""Exercise payload-carrying sum types in the Epsilon-to-Delta compiler.

Compares compiled native execution against the seed-built Epsilon evaluator
on multi-payload construction, matching, sparse-zero defaults, binder views,
left-to-right ByteRange traps, and negative refusal twins.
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
    source = console + (FIXTURES / 'values/payload_sums_main.epsilon').read_bytes()

    observation = observe(epsilon_compiler, source)
    assert observation.startswith(b'compiled-storage\n'), observation[:120]
    linked = composition.linked_program(observation)
    program = build_delta(delta_compiler, gamma_compiler, support, linked, work_dir / 'payload-sums')

    expected_cases = [
        ('positive-all', b'\x00', b'\x00' + struct.pack('<i', 42) + b'O'),
        ('trap-second-arg', b'\x01', b'\x01\x05AB'),
        ('trap-middle-arg', b'\x02', b'\x01\x05AB'),
    ]
    for label, stdin_bytes, expected in expected_cases:
        compiled_out = observe(program, stdin_bytes)
        eval_out = eval_ref(source, stdin_bytes)
        assert compiled_out == expected, (label, 'compiled', compiled_out, expected)
        assert eval_out == expected, (label, 'evaluator', eval_out, expected)
        print(f'PASS {label}: {compiled_out.hex()}', flush=True)

    # Negative twin 1: wrong argument type in payload constructor.
    bad_arg_src = source.replace(b'Entry::Pair(12, 7)', b'Entry::Pair(self.default_entry, 7)', 1)
    bad_arg_off = bad_arg_src.index(b'Entry::Pair(self.default_entry, 7)')
    comp_refusal = observe(epsilon_compiler, bad_arg_src)
    eval_refusal = eval_ref(bad_arg_src)
    assert comp_refusal == f'rejected 18 {bad_arg_off}'.encode(), (comp_refusal, bad_arg_off)
    assert eval_refusal == b'\x02\x12' + struct.pack('<I', bad_arg_off), (eval_refusal, bad_arg_off)
    print(f'PASS negative-wrong-arg-type: {comp_refusal.decode()}', flush=True)

    # Negative twin 2: wrong binder count in payload pattern.
    bad_pat_src = source.replace(b'Entry::Pair{x, tag} -> return x * 10 + tag', b'Entry::Pair{x} -> return x', 1)
    comp_pat = observe(epsilon_compiler, bad_pat_src)
    eval_pat = eval_ref(bad_pat_src)
    assert comp_pat.startswith(b'rejected '), comp_pat
    _, code_s, off_s = comp_pat.decode().split()
    assert eval_pat == b'\x02' + bytes([int(code_s)]) + struct.pack('<I', int(off_s)), (comp_pat, eval_pat)
    print(f'PASS negative-wrong-binder-count: {comp_pat.decode()}', flush=True)

    # Pure-mode control: payload sum parameter in a pure module still refuses cleanly.
    pure_src = (
        console
        + b'data Main { console: Console; }\n'
        + b'machine Main::main(@mutable self) {}\n'
        + b'data Color { case Red(value: i32); case Blue; }\n'
        + b'machine nominal(value: Color) -> i32 { return 0; }\n'
    )
    pure_refusal = observe(epsilon_compiler, pure_src)
    assert pure_refusal.startswith(b'unsupported ') and b'(def' not in pure_refusal, pure_refusal[:80]
    print(f'PASS pure-mode-unsupported-control: {pure_refusal.decode()}', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--host', type=Path, help='Existing bootstrap --delta host directory')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix='eps-payload-sums-') as tmp:
        work = Path(tmp)
        if args.host is not None:
            host = args.host
        else:
            host = work / 'host'
            subprocess.run([str(ROOT / 'tests/bootstrap/linux_x86_64/bootstrap'), '--delta', str(ROOT), str(host)], check=True)
        run_suite(host, work)


if __name__ == '__main__':
    main()
