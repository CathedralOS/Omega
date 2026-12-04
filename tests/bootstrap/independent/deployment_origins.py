"""Verify standalone construction sources against package roots in a fixed Git tree."""
import argparse
import os
import re
import struct
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory


def canonical_path(raw):
    parts = raw.split(b'/')
    return bool(parts) and all(part not in (b'', b'.', b'..')
                               and re.fullmatch(rb'[A-Za-z0-9_.-]+', part) for part in parts)


def read_source_rows(wire, reader):
    result = subprocess.run([reader], input=wire, capture_output=True)
    if result.returncode:
        raise ValueError(result.stderr.decode('utf-8', 'replace').strip() or
                         f'deployment reader exited {result.returncode}')
    packages, arena_size = struct.unpack_from('<II', result.stdout)
    arena = memoryview(wire)[len(wire) - arena_size:]
    return packages, arena, struct.iter_unpack('<5I', memoryview(result.stdout)[8:])


def build_reader(omega, directory):
    project = Path(__file__).with_name('deployment_source_rows') / 'build.omg'
    subprocess.run([omega, 'build', '--build-dir', str(directory), '--build-input', 'build.omg',
                    '--build-input', 'main.omg', '--build-input', 'stream.omg', str(project)],
                   check=True, stdout=subprocess.DEVNULL)
    return directory / ('omega-program.exe' if os.name == 'nt' else 'omega-program')


def verify(snapshot, revision, roots, wire, *, reader=None, omega="omega"):
    """Return the external root table only after checking every supplied source byte."""
    if not re.fullmatch('[0-9a-f]{40}|[0-9a-f]{64}', revision):
        raise ValueError('select an exact immutable Git commit')
    roots = [root.encode('ascii') for root in roots]
    if len(roots) != len(set(roots)) or not all(map(canonical_path, roots)):
        raise ValueError('package roots must be distinct canonical relative paths')

    if any(other.startswith(root + b'/') for root in roots for other in roots):
        raise ValueError('overlapping package roots require a separate package inventory')

    def git(*args):
        return subprocess.check_output(['git', '--no-replace-objects', '-C', str(snapshot), *args])

    if git('cat-file', '-t', revision).strip() != b'commit':
        raise ValueError('deployment revision must name a commit')
    if reader is None:
        with TemporaryDirectory(prefix='omega-deployment-reader-') as temporary:
            package_count, arena, rows = read_source_rows(wire, build_reader(omega, Path(temporary)))
    else:
        package_count, arena, rows = read_source_rows(wire, reader)
    if package_count != len(roots):
        raise ValueError('package roots differ from the deployment package count')
    supplied = [{} for _ in roots]
    for owner, lo, hi, path_lo, path_hi in rows:
        path = bytes(arena[path_lo:path_hi])
        if not canonical_path(path) or path in supplied[owner]:
            raise ValueError('duplicate or invalid package source path')
        supplied[owner][path] = arena[lo:hi]

    for root, expected in zip(roots, supplied):
        inventory = set()
        for record in git('ls-tree', '-rz', revision, '--', root).split(b'\0'):
            if not record:
                continue
            metadata, path = record.split(b'\t', 1)
            mode, kind, oid = metadata.split()
            if not path.startswith(root + b'/'):
                raise ValueError('invalid package root')
            relative = path[len(root) + 1:]
            if (mode, kind) not in ((b'100644', b'blob'), (b'100755', b'blob')):
                raise ValueError(f'unsupported package entry mode: {path!r}')
            if not relative.endswith(b'.omg'):
                continue
            if relative not in expected or git('cat-file', 'blob', oid) != expected[relative]:
                raise ValueError(f'package source differs at {path!r}')
            inventory.add(relative)
        if not inventory or inventory != expected.keys():
            raise ValueError(f'package source inventory differs at {root!r}')
    return b''.join(root + b'\0' for root in roots)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('snapshot', type=Path)
    parser.add_argument('revision')
    parser.add_argument('request', type=Path)
    parser.add_argument('output', type=Path)
    parser.add_argument('roots', nargs='+', help='package roots in the externally selected deployment order')
    parser.add_argument('--embedding', type=Path, help='also write the exact Epsilon constructor for this verified deployment')
    tools = parser.add_mutually_exclusive_group()
    tools.add_argument('--omega', default='omega', help='Omega compiler for the hosted source-row reader')
    tools.add_argument('--reader', type=Path, help='use an already-built source-row reader')
    args = parser.parse_args()
    wire = args.request.read_bytes()
    try:
        roots = verify(args.snapshot, args.revision, args.roots, wire, reader=args.reader, omega=args.omega)
    except (ValueError, OSError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"{parser.prog}: {error}\n")
    args.output.write_bytes(roots)
    if args.embedding:
        from process_domain import embedding, pack
        with TemporaryDirectory() as temporary:
            library = pack('bootstrap/omega/compiler/omega_compiler.epsilon.sources', Path(temporary) / 'library.epsilon')
            args.embedding.write_bytes(embedding(library, wire, roots))


if __name__ == '__main__':
    main()
