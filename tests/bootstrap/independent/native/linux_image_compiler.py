"""Build a Linux Gamma compiler that can publish a 256 MiB ELF image."""
import argparse
import hashlib
import json
import struct
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory, TemporaryFile

ROOT = Path(__file__).resolve().parents[4]
sys.path.insert(0, str(ROOT / 'tests/bootstrap'))
from compiled import gamma_backend_source


# The sealed input starts at 256 MiB. Leave the overflow byte below the
# output at 512 MiB. The deployment compiler and its applications both need this space.
DEPLOYMENT_INPUT_LIMIT = 192 << 20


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


def publisher_source(source):
    # The enlarged output buffer fills the mapped interval up to the pair heap.
    # This profile does not move the heap, the sealed input, or the value stack.
    for definition in (b'(def e_output_base () Int 536870912)', b'(def e_pair_heap_base () Int 805306368)'):
        if source.count(definition) != 1:
            raise ValueError('review the publication buffer against the Gamma memory layout')
    return selected_source(source, b'(def e_output_capacity () Int 134217728)', 'publisher-buffer.gamma')


def image_compiler_source(source):
    return selected_source(source, b'(def i_limit () Int 134217513)', 'publication-limit.gamma')


def deployment_source(source):
    default = b'(def i_input_capacity () Int 137363456)'
    if source.count(default) != 1 or DEPLOYMENT_INPUT_LIMIT + 1 > (256 << 20):
        raise ValueError('review the deployment input against the Gamma memory layout')
    selected = f'(def i_input_capacity () Int {DEPLOYMENT_INPUT_LIMIT})'.encode()
    return source.replace(default, selected)


def input_boundaries(directory, ordinary, deployment):
    source = b'(def main () Int (read (- (input) 1)))'
    cases = []
    for role, compiler, limit in [('ordinary', ordinary, 137363456),
                                  ('deployment', deployment, DEPLOYMENT_INPUT_LIMIT)]:
        runner = build(directory, compiler, source, role + '-input-control')
        for extra, status, output in [(0, 0, b'*'), (1, 3, b'')]:
            with TemporaryFile() as packet:
                packet.seek(limit + extra - 1)
                packet.write(b'*')
                packet.seek(0)
                result = subprocess.run([runner], stdin=packet, capture_output=True, timeout=30)
            if (result.returncode, result.stdout, result.stderr) != (status, output, b''):
                raise ValueError(f'{role} input boundary failed at {limit + extra} bytes')
            cases.append({'role': role, 'input_bytes': limit + extra, 'status': status})
    # The publisher reads Gamma before an application can read its own packet.
    # Put the closing parenthesis in the last byte to catch silent truncation.
    expected = (directory / 'deployment-input-control').read_bytes()
    padded = source[:-1].ljust(DEPLOYMENT_INPUT_LIMIT - 1) + b')'
    for extra, status, output in [(0, 0, expected), (1, 253, b'')]:
        result = subprocess.run([deployment], input=padded + b' ' * extra, capture_output=True, timeout=90)
        if (result.returncode, result.stdout, result.stderr) != (status, output, b''):
            raise ValueError(f'deployment source boundary failed at {len(padded) + extra} bytes')
        cases.append({'role': 'deployment-source', 'input_bytes': len(padded) + extra, 'status': status})
    return cases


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


def image_boundaries(directory, producer, source, role, capacity, scalar, actual_size):
    # Append one inert field to the scalar program. The real label layout and
    # ELF publisher must produce a runnable image at the limit and refuse +1.
    layout = b'(i_layout (second compiled) 0 0 (m_empty))'
    if source.count(layout) != 1:
        raise ValueError('expected one final label layout in the Linux Gamma compiler')
    cases = []
    for extra, status, expected in [(0, 0, capacity), (1, 254, 0)]:
        padding = capacity + extra - actual_size
        padded = f'(i_layout (second (i_field compiled {padding} 0)) 0 0 (m_empty))'.encode()
        runner = build(directory, producer, source.replace(layout, padded), f'{role}-image-boundary-{extra}')
        with TemporaryDirectory(dir=directory) as scratch:
            image = Path(scratch) / 'scalar'
            with image.open('wb') as output:
                result = subprocess.run([runner], input=scalar, stdout=output, stderr=subprocess.PIPE)
            size = image.stat().st_size
            if (result.returncode, size, result.stderr) != (status, expected, b''):
                raise ValueError(f'{role} ELF publication failed at {capacity + extra} bytes')
            if size:
                with image.open('rb') as stream:
                    header = stream.read(120)
                if header[:4] != b'\x7fELF' or struct.unpack_from('<QQ', header, 96) != (size, size):
                    raise ValueError(f'{role} ELF segment lengths disagree with the published image')
                image.chmod(0o700)
                program = subprocess.run([image], capture_output=True, check=True)
                if program.stdout != b'*' or program.stderr:
                    raise ValueError(f'{role} maximum-size ELF failed its scalar control')
        cases.append({'role': role, 'requested_image_bytes': capacity + extra,
                      'status': status, 'stdout_bytes': size})
    return cases


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('stages', type=Path, help='Linux bootstrap directory containing the seed-built Gamma compiler')
    parser.add_argument('output', type=Path, help='new directory for the source variants and executables')
    parser.add_argument('--check-input-bounds', action='store_true',
                        help='exercise ordinary input, deployment source and application packet bounds')
    parser.add_argument('--check-output-bounds', action='store_true',
                        help='also exercise the exact and first overflowing 128 MiB and 256 MiB outputs')
    args = parser.parse_args()
    source = (args.stages / 'compiler.gamma').read_bytes()
    if source not in (gamma_backend_source('linux'), gamma_backend_source('linux-live')):
        raise ValueError('expected complete Linux Gamma compiler source from this checkout')
    stock = args.stages / 'gamma-compiler'
    if any(digest(stock) != digest(args.stages / name) for name in ('gamma0', 'gamma1')):
        raise ValueError('seed-built Gamma generations disagree')
    directory = args.output.resolve()
    directory.mkdir(parents=True)
    reproduced = build(directory, stock, source, 'stock-rebuild')
    if reproduced.read_bytes() != stock.read_bytes():
        raise ValueError('the supplied compiler did not reproduce itself from the selected Linux source')
    maker_source = publisher_source(source)
    maker = build(directory, stock, maker_source, 'publisher-builder')
    image_source = image_compiler_source(source)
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
    # Each compiler emits the input guard for the next generation.
    builder = build(directory, stock, deployment_source(maker_source), 'deployment-builder')
    deployment = build(directory, builder, deployment_source(image_source), 'gamma-deployment-compiler')
    report = {'deployment_compiler': digest(deployment), 'deployment_input_bytes': DEPLOYMENT_INPUT_LIMIT,
              'deployment_builder': digest(builder), 'stock': digest(stock), 'stock_source': hashlib.sha256(source).hexdigest(),
              'publisher_builder': digest(maker), 'image_compiler': digest(compiler), 'scalar': digest(candidate)}
    if args.check_input_bounds:
        report['input_controls'] = input_boundaries(directory, compiler, deployment)
    if args.check_output_bounds:
        report['output_controls'] = output_boundaries(directory, stock, maker, compiler)
        length = original.stat().st_size
        report['image_controls'] = image_boundaries(directory, stock, source, 'stock', 134217728, scalar, length)
        report['image_controls'] += image_boundaries(directory, maker, image_source, 'wide', 268435456, scalar, length)
    (directory / 'profile.json').write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps(report))


if __name__ == '__main__':
    main()
