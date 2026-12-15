"""Verify standalone construction sources against package roots in a fixed Git tree."""
import argparse
import os
import re
import struct
import subprocess
from contextlib import contextmanager
from pathlib import Path, PurePosixPath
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
    if not result.stdout.startswith(b'DRW2') or len(result.stdout) < 12:
        raise ValueError('deployment reader lacks the selected Build entry check; rebuild it')
    packages, arena_size = struct.unpack_from('<II', result.stdout, 4)
    arena = memoryview(wire)[len(wire) - arena_size:]
    return packages, arena, struct.iter_unpack('<5I', memoryview(result.stdout)[12:])


def build_reader(omega, directory):
    project = Path(__file__).with_name('deployment_source_rows') / 'build.omg'
    subprocess.run([omega, 'build', '--build-dir', str(directory), '--build-input', 'build.omg',
                    '--build-input', 'main.omg', '--build-input', 'stream.omg',
                    '--build-input', 'build_entries.omg', str(project)],
                   check=True, stdout=subprocess.DEVNULL)
    return directory / ('omega-program.exe' if os.name == 'nt' else 'omega-program')


def git_object(snapshot, *arguments):
    return subprocess.check_output(['git', '--no-replace-objects', '-C', str(snapshot), *arguments])


@contextmanager
def blob_reader(snapshot):
    """Read one exact blob at a time from a shared Git process."""
    command = ['git', '--no-replace-objects', '-C', str(snapshot), 'cat-file', '--batch']
    with subprocess.Popen(command, stdin=subprocess.PIPE, stdout=subprocess.PIPE) as git:
        def read(oid):
            if not re.fullmatch(rb'[0-9a-f]{40}|[0-9a-f]{64}', oid):
                raise ValueError('expected a full Git object ID')
            git.stdin.write(oid + b'\n')
            git.stdin.flush()
            fields = git.stdout.readline().split()
            if len(fields) != 3 or fields[:2] != [oid, b'blob'] or not fields[2].isdigit():
                raise ValueError(f'expected Git blob {oid!r}')
            # Blob contents can include NULs, newlines and arbitrary header text.
            size = int(fields[2])
            data = git.stdout.read(size)
            if len(data) != size or git.stdout.read(1) != b'\n':
                raise ValueError(f'incomplete Git blob {oid!r}')
            return data

        yield read
        git.stdin.close()
        if git.stdout.read(1):
            raise ValueError('unexpected trailing Git batch output')
    if git.returncode:
        raise subprocess.CalledProcessError(git.returncode, command)


def check_revision(snapshot, revision):
    if not re.fullmatch('[0-9a-f]{40}|[0-9a-f]{64}', revision):
        raise ValueError('select an exact immutable Git commit')
    if git_object(snapshot, 'cat-file', '-t', revision).strip() != b'commit':
        raise ValueError('deployment revision must name a commit')


def snapshot_file(snapshot, revision, path):
    if revision is None:
        file = snapshot / path
        return file.read_bytes() if file.is_file() else None
    entry = git_object(snapshot, 'ls-tree', revision, '--', path)
    if not entry:
        return None
    mode, kind, oid = entry.split(b'\t', 1)[0].split()
    if mode not in (b'100644', b'100755') or kind != b'blob':
        raise ValueError(f'expected a regular deployment input at {path}')
    return git_object(snapshot, 'cat-file', 'blob', oid)


def hosted_imports(snapshot, revision):
    # Explicit Product imports can reach a file below a separate Build. The
    # ordinary planner can reproduce this list from its selected source map.
    text = snapshot_file(snapshot, revision, 'tests/bootstrap/independent/hosted-imports.sources')
    imports = {}
    for line in (text or b'').splitlines():
        root, path = line.split()
        if not canonical_path(root) or not canonical_path(path) or not path.endswith(b'.omg'):
            raise ValueError('invalid explicit hosted Product import')
        paths = imports.setdefault(root, set())
        if path in paths:
            raise ValueError('duplicate explicit hosted Product import')
        paths.add(path)
    return imports


def owned_directory(package, relative, has_build):
    """Return whether a package-relative directory belongs to the package itself."""
    # A nested Build starts a separate package. The bundled core default is
    # a selectable Build source owned by core itself.
    return (relative.name != '.git' and relative != PurePosixPath('build') and
            (not has_build or package / relative == PurePosixPath('source/library/core/defaults')))


def package_blobs(snapshot, revision, root, imports=()):
    """Return ordinary package-owned Omega source blobs and package-relative paths."""
    if not canonical_path(root):
        raise ValueError('invalid package root')
    package = PurePosixPath(root.decode('ascii'))
    inventory = {}
    for record in git_object(snapshot, 'ls-tree', '-rz', revision, '--', root).split(b'\0'):
        if not record:
            continue
        metadata, path = record.split(b'\t', 1)
        mode, kind, oid = metadata.split()
        if not path.startswith(root + b'/'):
            raise ValueError('invalid package root')
        if (mode, kind) not in ((b'100644', b'blob'), (b'100755', b'blob')):
            raise ValueError(f'unsupported package entry mode: {path!r}')
        relative = path[len(root) + 1:]
        if relative.endswith(b'.omg'):
            if not canonical_path(relative):
                raise ValueError(f'invalid package source path: {path!r}')
            inventory[relative] = oid
    owned = {}
    for relative, oid in inventory.items():
        rel_path = PurePosixPath(relative.decode('ascii'))
        if relative in imports or all(owned_directory(package, parent, (parent / 'build.omg').as_posix().encode('ascii') in inventory)
               for parent in rel_path.parents if parent.parts):
            owned[relative] = oid
    if not set(imports) <= owned.keys():
        raise ValueError(f'missing explicit hosted import at {root!r}')
    if not owned:
        raise ValueError(f'empty package source inventory at {root!r}')
    return owned


def required_build_file(root, path):
    return (path == b'build.omg'
            or (root, path) == (b'source/library/core', b'defaults/build.omg')
            or (root, path) == (b'source/application', b'product.omg'))


def verify(snapshot, revision, roots, wire, *, reader=None, omega="omega"):
    """Return the external root table only after checking every supplied source byte."""
    check_revision(snapshot, revision)
    roots = [root.encode('ascii') for root in roots]
    if len(roots) != len(set(roots)) or not all(map(canonical_path, roots)):
        raise ValueError('package roots must be distinct canonical relative paths')

    if reader is None:
        with TemporaryDirectory(prefix='omega-deployment-reader-') as temporary:
            package_count, arena, rows = read_source_rows(wire, build_reader(omega, Path(temporary)))
    else:
        package_count, arena, rows = read_source_rows(wire, reader)
    if package_count != len(roots):
        raise ValueError('package roots differ from the deployment package count')
    supplied = [{} for _ in roots]
    units, = struct.unpack_from('<I', wire, 16)
    for ordinal, (owner, lo, hi, path_lo, path_hi) in enumerate(rows):
        path = bytes(arena[path_lo:path_hi])
        if not canonical_path(path) or path in supplied[owner]:
            raise ValueError('duplicate or invalid package source path')
        if ordinal < units and required_build_file(roots[owner], path):
            raise ValueError('authored Build file appeared among Product sources')
        supplied[owner][path] = arena[lo:hi]

    imports = hosted_imports(snapshot, revision) if roots[0] == b'source/application' else {}
    if not imports.keys() <= set(roots):
        raise ValueError('explicit hosted import belongs to an absent package')
    # A separate Build can own a package inside another package's tree.
    # Check the physical paths before either owner can populate a frozen tree.
    claimed = set()
    for root, expected in zip(roots, supplied):
        inventory = package_blobs(snapshot, revision, root, imports.get(root, ()))
        if any(root.startswith(parent + b'/') for parent in roots) and b'build.omg' not in inventory:
            raise ValueError(f'nested package lacks an independent Build at {root!r}')
        if inventory.keys() != expected.keys():
            raise ValueError(f'package source inventory differs at {root!r}')
        with blob_reader(snapshot) as read:
            for path, oid in inventory.items():
                physical = root + b'/' + path
                if physical in claimed:
                    raise ValueError(f'package inventories overlap at {physical!r}')
                claimed.add(physical)
                if read(oid) != expected[path]:
                    raise ValueError(f'package source differs at {root!r}/{path!r}')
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
        from services.process_domain import embedding, pack
        with TemporaryDirectory() as temporary:
            library = pack('bootstrap/omega/compiler/omega_compiler.epsilon.sources', Path(temporary) / 'library.epsilon')
            args.embedding.write_bytes(embedding(library, wire, roots))


if __name__ == '__main__':
    main()
