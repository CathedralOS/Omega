"""Build a Linux Gamma compiler that can publish a 256 MiB ELF image."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryFile

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / 'tests/bootstrap'))
from compiled import gamma_backend_source


def selected_source(source, original, member):
    if source.count(original) != 1:
        raise ValueError(f'expected one default definition for {member}')
    replacement = ROOT / 'bootstrap/gamma/compiler/linux_x86_64/image-size' / member
    return source.replace(original, replacement.read_bytes().strip())


def build(directory, compiler, source, name):
    (directory / (name + '.gamma')).write_bytes(source)
    result = subprocess.run([compiler], input=source, capture_output=True, check=True)
    if result.stderr or not result.stdout.startswith(b'\x7fELF'):
        raise ValueError(f'{name} did not produce a Linux executable')
    executable = directory / name
    executable.write_bytes(result.stdout)
    executable.chmod(0o700)
    return executable


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def output_boundaries(directory, stock, maker, compiler):
    cases = []
    for role, producer, capacity in [('ordinary', compiler, 134217728), ('publisher', maker, 268435456)]:
        source = f"""(def $application () Int 1)
(def loop ((remaining Int)) Int
  (if (eq remaining 0) (pair 0 1)
    (let emitted Int (write 0) (loop (- remaining 1)))))
(def main () Int (loop (+ {capacity} (read 0))))
""".encode()
        runner = build(directory, producer, source, role + '-output-control')
        if role == 'ordinary':
            default = build(directory, stock, source, 'stock-output-control')
            if runner.read_bytes() != default.read_bytes():
                raise ValueError('ordinary output control differs from the stock executable')
        for extra, status, length in [(0, 0, capacity), (1, 254, 0)]:
            with TemporaryFile() as output:
                result = subprocess.run([runner], input=bytes([extra]), stdout=output, stderr=subprocess.PIPE)
                size = output.tell()
            if (result.returncode, size, result.stderr) != (status, length, b''):
                raise ValueError(f'{role} output boundary failed at {capacity + extra} bytes')
            cases.append({'role': role, 'requested_bytes': capacity + extra, 'status': status, 'stdout_bytes': size})
    return cases


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('stages', type=Path, help='Linux bootstrap directory containing the seed-built Gamma compiler')
    parser.add_argument('output', type=Path, help='new directory for the source variants and executables')
    parser.add_argument('--check-output-bounds', action='store_true',
                        help='also exercise the exact and first overflowing 128 MiB and 256 MiB outputs')
    args = parser.parse_args()
    source = (args.stages / 'compiler.gamma').read_bytes()
    if source not in (gamma_backend_source('linux'), gamma_backend_source('linux-live')):
        raise ValueError('expected complete Linux Gamma compiler source from this checkout')
    stock = args.stages / 'gamma-compiler'
    if any(digest(stock) != digest(args.stages / name) for name in ('gamma0', 'gamma1')):
        raise ValueError('seed-built Gamma generations disagree')
    # The enlarged output buffer fills the mapped interval up to the pair heap.
    # This profile does not move the heap, the sealed input, or the value stack.
    for definition in (b'(def e_output_base () Int 536870912)', b'(def e_pair_heap_base () Int 805306368)'):
        if source.count(definition) != 1:
            raise ValueError('review the publication buffer against the Gamma memory layout')
    directory = args.output.resolve()
    directory.mkdir(parents=True)
    reproduced = build(directory, stock, source, 'stock-rebuild')
    if reproduced.read_bytes() != stock.read_bytes():
        raise ValueError('the supplied compiler did not reproduce itself from the selected Linux source')
    maker_source = selected_source(source, b'(def e_output_capacity () Int 134217728)', 'publisher-buffer.gamma')
    maker = build(directory, stock, maker_source, 'publisher-builder')
    image_source = selected_source(source, b'(def i_limit () Int 134217513)', 'publication-limit.gamma')
    compiler = build(directory, maker, image_source, 'gamma-image-compiler')
    repeat = build(directory, maker, image_source, 'gamma-image-compiler-repeat')
    if compiler.read_bytes() != repeat.read_bytes():
        raise ValueError('independent compilations of the image publisher differed')
    # The new compiler has more room to publish. The programs it produces
    # still use the normal application output budget and original instruction encoding.
    scalar = b'(def main () Int 42)'
    original = build(directory, stock, scalar, 'ordinary-control')
    candidate = build(directory, compiler, scalar, 'image-control')
    if original.read_bytes() != candidate.read_bytes():
        raise ValueError('ordinary native code changed under the image publication profile')
    observation = subprocess.run([candidate], capture_output=True, check=True)
    if observation.stdout != b'*' or observation.stderr:
        raise ValueError('the generated native scalar failed its observable control')
    report = {'stock': digest(stock), 'stock_source': hashlib.sha256(source).hexdigest(),
              'publisher_builder': digest(maker), 'image_compiler': digest(compiler), 'scalar': digest(candidate)}
    if args.check_output_bounds:
        report['output_controls'] = output_boundaries(directory, stock, maker, compiler)
    (directory / 'profile.json').write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps(report))


if __name__ == '__main__':
    main()
