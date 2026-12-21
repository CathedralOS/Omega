#!/usr/bin/env python3
"""Capture the hosted Omega compiler and optionally run the Epsilon bootstrap compiler.

This adapter orders exact files and explicit package edges. It performs no
Omega parsing, import rewriting, interpretation or code generation. Build
acquisition/provider admission is outside this separately supplied source set.
"""
import argparse
import ast
import hashlib
import json
import os
import re
import stat
from pathlib import Path, PurePosixPath
import struct
import subprocess
import tempfile
import time

try:
    from . import deployment_origins
except ImportError:
    import deployment_origins

owned_directory = deployment_origins.owned_directory

ROOT = Path(__file__).resolve().parents[3]
# The Product observer has no implicit core row or preparing Build edges.
# These deployment inputs are pinned alongside the Product observation.
HOSTED_INPUTS = {
    'core': ('omega_language_core', 'source/library/core', 1),
    'system': 'system',
    'build': (('omega', 'system'),),
}
PRODUCT_ROWS = 'tests/bootstrap/independent/hosted-product.sources'


def observed_graph(rows, inputs):
    """Read just the reviewed application, package and edge rows of the Build plan."""
    if not rows:
        raise ValueError('missing hosted Product observation')
    application = None
    packages = {}
    roots = set()
    dependencies = {}
    previous = b''
    for row in rows.splitlines():
        if row <= previous:
            raise ValueError('duplicate or unsorted hosted Product row')
        previous = row
        fields = row.decode('ascii').split('\t')
        if fields[0] == 'application' and len(fields) == 2 and application is None:
            application = fields[1]
        elif fields[0] == 'package' and len(fields) == 3:
            _, name, path = fields
            if name in packages or not re.fullmatch(r'[A-Za-z_][A-Za-z0-9_]*', name):
                raise ValueError(f'invalid or duplicate hosted package {name}')
            if not deployment_origins.canonical_path(path.encode('ascii')):
                raise ValueError(f'invalid hosted package root {path}')
            if path == 'installed/' + name:
                path = 'source/library/' + name
                role = 2 if name == inputs['system'] else 3
            elif path.startswith('source/') and not path.startswith('source/library/'):
                role = 0
            else:
                raise ValueError(f'unrecognized hosted package root {path}')
            if path in roots:
                raise ValueError(f'duplicate hosted package root {path}')
            roots.add(path)
            packages[name] = (name, path, role)
        elif fields[0] == 'edge' and len(fields) == 4:
            _, owner, alias, supplier = fields
            if alias != supplier:
                raise ValueError('hosted capture requires the supplier default alias')
            dependencies.setdefault(owner, []).append(alias)
        else:
            raise ValueError('unexpected hosted Product row')

    core = inputs['core']
    if core[0] in packages or core[1] in roots:
        raise ValueError('implicit core cannot be an observed package')
    if application not in packages or packages[application][2] != 0:
        raise ValueError('missing hosted application package')
    if not any(role == 2 for _, _, role in packages.values()):
        raise ValueError('missing installed system package')
    for owner, supplier in inputs['build']:
        targets = dependencies.setdefault((owner, 'build'), [])
        if supplier in targets:
            raise ValueError(f'duplicate preparing Build edge from {owner}')
        targets.append(supplier)
    for key, targets in dependencies.items():
        owner = key if isinstance(key, str) else key[0]
        if owner not in packages or any(target not in packages for target in targets):
            raise ValueError(f'unknown package on a hosted edge from {owner}')
    # The application owns ordinal zero. Keep all other rows in plan order.
    root = packages.pop(application)
    return (root, *packages.values(), core), {key: tuple(aliases) for key, aliases in dependencies.items()}


CLI_PACKAGES, CLI_DEPENDENCIES = observed_graph((ROOT / PRODUCT_ROWS).read_bytes(), HOSTED_INPUTS)


def hosted_graph(snapshot, revision):
    if revision is None:
        return CLI_PACKAGES, CLI_DEPENDENCIES
    # Historical deployments kept the full graph or just the private inputs in this
    # adapter. Read only the literals from the same Git revision as the
    # source blobs. Code from that revision never runs in the observer.
    path = 'tests/bootstrap/independent/construct.py'
    raw = deployment_origins.snapshot_file(snapshot, revision, path)
    if raw is None:
        raise ValueError('deployment revision has no explicit hosted graph')
    graph = {}
    for statement in ast.parse(raw, filename=path).body:
        if not isinstance(statement, ast.Assign) or len(statement.targets) != 1:
            continue
        target = statement.targets[0]
        if isinstance(target, ast.Name) and target.id in ('CLI_PACKAGES', 'CLI_DEPENDENCIES', 'HOSTED_INPUTS'):
            if target.id in graph:
                raise ValueError(f'duplicate historical graph input {target.id}')
            graph[target.id] = ast.literal_eval(statement.value)
    if set(graph) == {'HOSTED_INPUTS'}:
        rows = deployment_origins.snapshot_file(snapshot, revision, PRODUCT_ROWS)
        return observed_graph(rows, graph['HOSTED_INPUTS'])
    if set(graph) != {'CLI_PACKAGES', 'CLI_DEPENDENCIES'}:
        raise ValueError('deployment revision has no complete literal hosted graph')
    return graph['CLI_PACKAGES'], graph['CLI_DEPENDENCIES']


def scoped_graph(*, snapshot=ROOT, revision=None):
    packages, dependencies = hosted_graph(snapshot, revision)
    ordinals = {name: i for i, (name, _, _) in enumerate(packages)}
    product, build = [], []
    for key, aliases in dependencies.items():
        if isinstance(key, str):
            owner, edges = key, product
        elif isinstance(key, tuple) and len(key) == 2 and key[1] == 'build':
            owner, edges = key[0], build
        else:
            raise ValueError(f'unknown dependency scope {key!r}')
        edges.extend((ordinals[owner], ordinals[alias], alias) for alias in aliases)
    return packages, product, build


def package_graph(*, snapshot=ROOT, revision=None):
    """The closed-set wire and Product probes use only Product edges."""
    packages, product, _ = scoped_graph(snapshot=snapshot, revision=revision)
    return packages, product


ENTRY_NAME = b'entry_start'


def digest(data):
    return hashlib.sha256(data).hexdigest()


def validate_build_sources(packages, sources, entries):
    if len(sources) > 2048 or len(entries) != len(packages):
        raise ValueError('expected one Build entry selection per package and at most 2048 Build units')
    keys = set()
    core = [i for i, (_, role) in enumerate(packages) if role == 1]
    for supplier, path, _ in sources:
        if not 0 <= supplier < len(packages):
            raise ValueError('Build source has no owning package')
        if any(part in ('', '.', '..') for part in path.split('/')) or '\\' in path or '\x00' in path:
            raise ValueError('invalid package-relative Build source path')
        if (supplier, path) in keys:
            raise ValueError('duplicate package-relative Build source')
        keys.add((supplier, path))
    for index, (requester, source) in enumerate(entries):
        if requester != index or not 0 <= source < len(sources):
            raise ValueError('missing, duplicate or invalid package Build entry selection')
        supplier, path, _ = sources[source]
        if (supplier, path) == (requester, 'build.omg'):
            continue
        if core != [supplier] or path != 'defaults/build.omg' or (requester, 'build.omg') in keys:
            raise ValueError('Build entry is neither its package root nor the selected core default')


def encode(packages, edges, units, entry_unit, entry_name, *, paths,
           build_sources=None, build_entries=None):
    """Return the wire and the three original Product metadata tables."""
    return _encode(packages, edges, units, entry_unit, entry_name, paths,
                   build_sources, build_entries)[:4]


def _encode(packages, edges, units, entry_unit, entry_name, paths, build_sources, build_entries):
    if (build_sources is None) != (build_entries is None):
        raise ValueError('Build files and entry selections must be supplied together')
    if build_sources is not None:
        validate_build_sources(packages, build_sources, build_entries)
    buffer = bytearray()

    def retain(data):
        start = len(buffer)
        buffer.extend(data)
        return start, len(buffer)

    package_rows = [(*retain(name.encode('ascii')), role) for name, role in packages]
    edge_rows = [(requester, target, *retain(alias.encode('ascii')))
                 for requester, target, alias in edges]
    entry_start, entry_end = retain(entry_name)
    unit_rows = [(package, *retain(data)) for package, data in units]
    # Keep source coordinates independent of the lengths of the filenames.
    unit_rows = [(*row, *retain(path.encode('utf-8')))
                 for row, path in zip(unit_rows, paths, strict=True)]
    build_rows = []
    if build_sources is not None:
        build_rows = [(supplier, *retain(data), *retain(path.encode('utf-8')))
                      for supplier, path, data in build_sources]
    # This adapter captures inputs for multiple routes. A constructor with a
    # smaller execution profile must receive and reject the actual packet.
    if len(package_rows) > 2048 or len(edge_rows) > 4096 or len(unit_rows) + len(build_rows) > 16384:
        raise ValueError('source inventory row capacity exceeded')
    if len(buffer) > 0xffffffff:
        raise ValueError('source arena length does not fit a wire word')
    version = 1 if build_sources is None else 2
    words = [0, version, len(package_rows), len(edge_rows), len(unit_rows), entry_unit,
             entry_start, entry_end, len(buffer)]
    if build_sources is not None:
        words.append(len(build_rows))
    for rows in (package_rows, edge_rows, unit_rows, build_entries or (), build_rows):
        for row in rows:
            words.extend(row)
    wire = struct.pack('<' + 'I' * len(words), *words) + buffer
    return wire, package_rows, edge_rows, unit_rows, build_rows


def working_sources(snapshot, package, imports=()):
    base = snapshot / package
    if not base.is_dir():
        raise FileNotFoundError(base)
    paths = []
    for directory, children, files in os.walk(base):
        parent = Path(directory)
        relative = PurePosixPath(parent.relative_to(base))
        children[:] = [name for name in children if owned_directory(
            package, relative / name, (parent / name / 'build.omg').is_file())]
        paths.extend(relative / name for name in files if name.endswith('.omg'))
    paths = set(paths) | {PurePosixPath(path.decode('ascii')) for path in imports}
    for path in sorted(paths):
        yield path, (base / path).read_bytes()


def committed_sources(snapshot, revision, package, imports=()):
    blobs = {PurePosixPath(path.decode('ascii')): oid for path, oid in
             deployment_origins.package_blobs(snapshot, revision, package.as_posix().encode('ascii'), imports).items()}
    with deployment_origins.blob_reader(snapshot) as read:
        for path, oid in sorted(blobs.items()):
            yield path, read(oid)


def product_role(role):
    # V1 has no Build registrations. An ordinary bundled dependency has
    # no compiler privileges beyond those of a local package.
    return 0 if role == 3 else role


def installed_library(snapshot, revision):
    """Capture every directory and regular file once, including the catalog."""
    rows = {}
    if revision is not None:
        listing = deployment_origins.git_object(snapshot, 'ls-tree', '-rtz', revision + ':source/library')
        with deployment_origins.blob_reader(snapshot) as read:
            for record in listing.rstrip(b'\0').split(b'\0'):
                metadata, path = record.split(b'\t', 1)
                mode, kind, oid = metadata.split()
                if (mode, kind) == (b'040000', b'tree'):
                    rows[path] = None
                elif mode in (b'100644', b'100755') and kind == b'blob':
                    rows[path] = (mode == b'100755', read(oid))
                else:
                    raise ValueError(f'unsupported installed library entry {path!r}')
    else:
        root = snapshot / 'source/library'
        pending = [root]
        while pending:
            directory = pending.pop()
            if not stat.S_ISDIR(directory.lstat().st_mode):
                raise ValueError(f'expected installed library directory {directory}')
            for entry in directory.iterdir():
                path = entry.relative_to(root).as_posix().encode()
                mode = entry.lstat().st_mode
                if stat.S_ISDIR(mode):
                    rows[path] = None
                    pending.append(entry)
                elif stat.S_ISREG(mode):
                    rows[path] = (bool(mode & 0o111), entry.read_bytes())
                else:
                    raise ValueError(f'unsupported installed library entry {path!r}')
    return rows


def installed_catalog(library):
    file = library.get(b'packages.tsv')
    if file is None:
        raise ValueError('missing installed package catalog')
    catalog = {}
    for line in file[1].splitlines():
        name, _, path = line.partition(b'\t')
        if (not re.fullmatch(rb'[a-z][a-z0-9]*(?:_[a-z0-9]+)*', name)
                or not deployment_origins.canonical_path(path)
                or name in catalog or path in catalog.values()):
            raise ValueError(f'invalid or duplicate installed package catalog row {line!r}')
        catalog[name] = path
    return catalog


def library_member(library, directory):
    if directory not in library or library[directory] is not None:
        raise ValueError(f'missing installed package directory {directory!r}')
    prefix = directory + b'/'
    rows = {path[len(prefix):]: file for path, file in library.items() if path.startswith(prefix)}
    for path in rows:
        if b'\\' in path or b'\0' in path or any(part in (b'', b'.', b'..') for part in path.split(b'/')):
            raise ValueError(f'invalid installed snapshot path {path!r}')
    return rows


def bundled_members(packages, library):
    """Bind each supplied name to its exact catalog directory before projection."""
    catalog = installed_catalog(library) if library is not None else {}
    for index, (name, root, role) in enumerate(packages):
        if role in (2, 3):
            directory = catalog.get(name.encode())
            if directory is None or root.encode() != b'source/library/' + directory:
                raise ValueError(f'installed package catalog does not supply {name} at {root}')
            yield index, directory, library_member(library, directory)


def tree_identity(rows, blake3_digest):
    """Match SourceIdentityHasher and toolchain_tree_identity on captured entries."""
    data = bytearray(b'omega-source-tree-v4\0' + struct.pack('<Q', len(rows)))
    for path, file in sorted(rows.items()):
        data.extend(b'entry' + struct.pack('<Q', len(path)) + path)
        if file is None:
            data.extend(b'directory' + struct.pack('<H', 0o555))
        else:
            executable, contents = file
            data.extend(b'file' + struct.pack('<BQ', executable, len(contents)))
            data.extend(contents)
    return blake3_digest(bytes(data))


def add_snapshot_file(rows, path, data):
    relative = PurePosixPath(path)
    if relative.is_absolute() or '..' in relative.parts or not relative.name:
        raise ValueError('invalid Alpha snapshot path')
    for parent in relative.parents:
        if parent != PurePosixPath('.'):
            key = parent.as_posix().encode()
            if rows.setdefault(key, None) is not None:
                raise ValueError('file used as snapshot directory')
    key = relative.as_posix().encode()
    if key in rows:
        raise ValueError('duplicate Alpha snapshot path')
    rows[key] = (False, data)


def snapshot_identity(rows):
    state = hashlib.sha256()
    for path, data in sorted(rows.items()):
        state.update(struct.pack('<I', len(path)) + path)
        state.update(b'D' if data is None else b'F' + hashlib.sha256(data[1]).digest())
    return state.digest()


def snapshot_entries(rows):
    return [(1 if file is None else 2, path, file) for path, file in sorted(rows.items())]


def installed_core(library, directory):
    """Select the same source files for request capture and compiler admission."""
    for path, file in library_member(library, directory).items():
        if file is not None and path.endswith(b'.omg'):
            yield PurePosixPath(path.decode()), file[1]


def bundled_package(name, directory, rows, library_id, core, default, blake3_digest):
    """Project a complete catalog member with no repository revision or navigation."""
    lineage = b'\x05' + library_id + struct.pack('<I', len(directory)) + directory
    tree = tree_identity(rows, blake3_digest)
    domain = b'omega-source-content-v1'
    content = blake3_digest(struct.pack('<Q', len(domain)) + domain
                            + struct.pack('<Q', 64) + tree.hex().encode())
    return dict(name=name, lineage_payload=lineage, member=b'', revision=b'', tree=tree,
                content=content, core=core, default=default, build=1 if b'build.omg' in rows else 2,
                role=1, snapshots=snapshot_entries(rows))


def alpha_request(packages, dependencies, sources, builds, *, build_dependencies=()):
    return alpha_capture(packages, dependencies, sources, builds, build_dependencies, None)[0]


def alpha_capture(packages, dependencies, sources, builds, build_dependencies, library):
    """Project the captured files into OCREQ, before closed-set arena encoding."""
    import sys
    sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'conformance'))
    try:
        from vectors import (OCREQ_SUBJECT_LIMIT, blake3_digest, blake3_package_key, ocreq_multi_package_request)
    finally:
        sys.path.pop(0)

    if (len(packages) > 2048 or len(dependencies) + len(build_dependencies) > 8192
            or len(sources) + len(builds) > 8192):
        raise ValueError('Alpha request inventory exceeds capacity')
    snapshots = [{} for _ in packages]
    source_bytes = sum(len(data) for _, _, data in sources)
    source_count, build_count = len(sources), len(builds)
    total = source_bytes + sum(len(data) for _, _, data in builds)
    bundled = {}
    for index, directory, rows in bundled_members(packages, library):
        bundled[index] = directory
        snapshots[index] = rows
        for path, file in rows.items():
            if file is None:
                continue
            total += len(file[1])
            if path == b'build.omg':
                build_count += 1
            else:
                source_count += 1
                source_bytes += len(file[1])
    if source_count + build_count > 8192 or total > OCREQ_SUBJECT_LIMIT:
        raise ValueError('Alpha source content exceeds subject capacity')
    for owner, path, data in sources + builds:
        if owner in bundled:
            raise ValueError('bundled input supplied outside the installed library')
        add_snapshot_file(snapshots[owner], path, data)

    # Bind the workspace and core to the captured bytes, independently of
    # checkout location. Build selection stays with the receiving compiler.
    library_id = tree_identity(library, blake3_digest) if bundled else None
    identities = {i: snapshot_identity(rows) for i, rows in enumerate(snapshots) if i not in bundled}
    workspace = hashlib.sha256(b''.join(identities.values())).digest()
    core, = [index for index, (_, _, role) in enumerate(packages) if role == 1]
    default = hashlib.sha256(snapshots[core][b'defaults/build.omg'][1]).digest()
    # The closed set captures the implicit toolchain as a supplier. Its
    # snapshot still binds every owner above, but it is not a second root.
    # Preserve explicit edges and let the receiver check graph reachability.
    scopes = ((1, dependencies), (2, build_dependencies))
    implicit_core = core != 0 and not any(owner == core or target == core
                                          for _, rows in scopes for owner, target, _ in rows)
    ordered = []
    for index, (name, directory, _) in enumerate(packages):
        if index == core and implicit_core:
            continue
        rows = snapshots[index]
        if index in bundled:
            package = bundled_package(name.encode(), bundled[index], rows, library_id,
                                      identities[core], default, blake3_digest)
        else:
            member = directory.encode()
            lineage = b'\x03' + workspace + struct.pack('<I', len(member)) + member
            package = dict(name=name.encode(), lineage_payload=lineage, member=member,
                           revision=workspace, tree=identities[index], content=identities[index],
                           core=identities[core], default=default, build=1 if b'build.omg' in rows else 2,
                           role=1, snapshots=snapshot_entries(rows))
        if index == 0:
            package['role'] = 2
        ordered.append((blake3_package_key(package['name'], package['lineage_payload']), index, package))
    ordered.sort()
    indices = {original: index for index, (_, original, _) in enumerate(ordered)}
    # OCREQ orders by requester, alias, scope. The wire places scope
    # before alias, so native tuple order would split an alias's bindings.
    edges = [(indices[owner], scope, alias.encode(), indices[target])
             for scope, rows in scopes for owner, target, alias in rows]
    edges.sort(key=lambda row: (row[0], row[2], row[1]))
    wire, _ = ocreq_multi_package_request([package for _, _, package in ordered], edges, indices[0])
    return wire, {'contract': 'OCREQ V1 Alpha capture', 'input_sha256': digest(wire),
                  'input_bytes': len(wire), 'source_bytes': source_bytes,
                  'source_count': source_count, 'build_count': build_count}


def compiler_input(with_build_sources=False, *, revision=None, snapshot=ROOT, target='hosted', ocreq=False):
    if ocreq and (not with_build_sources or target != 'alpha_bootstrap'):
        raise ValueError('OCREQ requires the Alpha capture including Build sources')
    if revision is not None:
        deployment_origins.check_revision(snapshot, revision)
    package_specs, dependency_edges, build_edges = scoped_graph(snapshot=snapshot, revision=revision)
    if not with_build_sources:
        package_specs = [(name, root, product_role(role)) for name, root, role in package_specs]
    imports = deployment_origins.hosted_imports(snapshot, revision)
    if not imports.keys() <= {root.encode('ascii') for _, root, _ in package_specs}:
        raise ValueError('explicit hosted import belongs to an absent package')
    sources = []
    declarations = []
    build_sources = []
    library = None
    if ocreq and any(role in (2, 3) for _, _, role in package_specs):
        library = installed_library(snapshot, revision)
    for package, (_, directory, role) in enumerate(package_specs):
        if ocreq and role in (2, 3):
            continue
        root = PurePosixPath(directory)
        extra = imports.get(directory.encode('ascii'), ())
        if library is not None and role == 1:
            # Pin the implicit core from the same read as the installed packages.
            files = installed_core(library, root.relative_to('source/library').as_posix().encode())
        elif revision is None:
            files = working_sources(snapshot, root, extra)
        else:
            files = committed_sources(snapshot, revision, root, extra)
        build_inputs = {PurePosixPath('build.omg')}
        if package == 0:
            # The outer Build selects this authored interpreted Build entry.
            build_inputs.add(PurePosixPath('product.omg'))
        if role == 1:
            build_inputs.add(PurePosixPath('defaults/build.omg'))
        for relative, data in files:
            path = (root / relative).as_posix()
            if relative in build_inputs:
                build_sources.append((package, relative.as_posix(), data))
                declarations.append({'path': path, 'sha256': digest(data)})
            else:
                sources.append((package, path, data))
    # OCREQ identifies the application package. Only closed-set inputs
    # need an expected entry file and a preselected Build inventory.
    if ocreq:
        relative_sources = [(owner, PurePosixPath(path).relative_to(package_specs[owner][1]).as_posix(), data)
                            for owner, path, data in sources]
        return alpha_capture(package_specs, dependency_edges, relative_sources, build_sources,
                             build_edges, library)
    paths = [path for _, path, _ in sources]
    # The two entry_start machines belong to different files. Older snapshots
    # have only main.omg. The executed Build still has to confirm the binding.
    root = package_specs[0][1]
    alpha_entry = root + '/alpha_main.omg'
    entry = alpha_entry if target == 'alpha_bootstrap' and alpha_entry in paths else root + '/main.omg'
    entry_unit = paths.index(entry)
    build_entries = []
    if with_build_sources:
        roots = {(supplier, path): index for index, (supplier, path, _) in enumerate(build_sources)}
        default = next((roots.get((i, 'defaults/build.omg')) for i, (_, _, role) in enumerate(package_specs)
                        if role == 1), None)
        for requester in range(len(package_specs)):
            source = roots.get((requester, 'build.omg'), default)
            if source is None:
                raise ValueError('package has neither its own Build nor a captured core default')
            build_entries.append((requester, source))
    wire, packages, edges, units, build_rows = _encode(
        [(name, role) for name, _, role in package_specs], dependency_edges,
        [(package, data) for package, _, data in sources], entry_unit, ENTRY_NAME,
        [Path(path).relative_to(package_specs[package][1]).as_posix()
         for package, path, _ in sources],
        build_sources if with_build_sources else None, build_entries if with_build_sources else None)
    manifest = {
        'contract': 'closed-source-set construction; not OCREQ admission',
        'target': target, 'entry_unit': entry_unit, 'entry_name': ENTRY_NAME.decode(),
        'input_sha256': digest(wire), 'input_bytes': len(wire),
        'source_bytes': sum(len(data) for _, _, data in sources),
        'packages': [{'name': name, 'root': root, 'role': role, 'row': list(row)}
                     for (name, root, role), row in zip(package_specs, packages)],
        'edges': [list(row) for row in edges],
        'build_declarations_not_executed': declarations,
        'units': [{'id': index, 'package': package, 'path': path,
                   'start': row[1], 'end': row[2], 'path_start': row[3], 'path_end': row[4],
                   'sha256': digest(data)}
                  for index, ((package, path, data), row) in enumerate(zip(sources, units))],
    }
    if with_build_sources:
        manifest['closed_set_version'] = 2
        manifest['build_entries'] = build_entries
        manifest['build_units'] = [
            {'id': index, 'supplier': supplier, 'path': path, 'sha256': digest(data),
             'source_start': row[1], 'source_end': row[2], 'path_start': row[3], 'path_end': row[4]}
            for index, ((supplier, path, data), row) in enumerate(zip(build_sources, build_rows, strict=True))]
    if revision is not None:
        manifest['source_revision'] = revision
    return wire, manifest


def reported_source_locations(wire, manifest, offset):
    """Locate an arena byte in the verified packet, including either file at a boundary."""
    arena_start = len(wire) - struct.unpack_from('<I', wire, 32)[0]
    locations = []
    tables = [('Product', manifest['units'], 'start', 'end'),
              ('Build', manifest.get('build_units', []), 'source_start', 'source_end')]
    for kind, rows, start_key, end_key in tables:
        for row in rows:
            start, end = row[start_key], row[end_key]
            if not start <= offset <= end:
                continue
            path = row['path']
            if kind == 'Build':
                path = manifest['packages'][row['supplier']]['root'] + '/' + path
            prefix = wire[arena_start + start:arena_start + offset]
            locations.append({
                'kind': kind, 'ordinal': row['id'], 'path': path, 'sha256': row['sha256'],
                'byte': offset - start, 'line': prefix.count(b'\n') + 1,
                'byte_column': len(prefix) - prefix.rfind(b'\n'),
                'end_of_file': offset == end, 'wire_offset': arena_start + offset,
            })
    return locations


# AlphaBootstrapV5 reserves the first four bytes of the tape section for its length.
ALPHA_MAX_RAW_TAPE_SIZE = (16 << 20) - 4


def epsilon_tape(observation):
    """Extract stdout only when the Epsilon construction entry exited zero."""
    if len(observation) < 5 or observation[0] != 0:
        return b'', {'epsilon_observation_prefix': observation[:40].hex()}
    code = int.from_bytes(observation[1:5], 'little', signed=True)
    outcome = {'epsilon_exit': code}
    if code == 0:
        size = len(observation) - 5
        if not size or size > ALPHA_MAX_RAW_TAPE_SIZE:
            return b'', {**outcome, 'invalid_tape_bytes': size}
        if observation.startswith(b'\xffOCOUT', 5):
            return b'', {**outcome, 'unexpected_ocout_prefix': observation[5:45].hex()}
        return observation[5:], outcome
    if code in (1, 2, 3) and len(observation) == 9:
        outcome['source_offset'] = int.from_bytes(observation[5:], 'little')
    return b'', outcome


def construction_observation(observation, wire, manifest):
    tape, outcome = epsilon_tape(observation)
    if 'source_offset' in outcome:
        outcome['reported_source_locations'] = reported_source_locations(wire, manifest, outcome['source_offset'])
    return tape, outcome


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--input', type=Path, default=ROOT / 'build/omega-construction/input.bin')
    source = parser.add_mutually_exclusive_group()
    source.add_argument('--ocreq', action='store_true',
                        help='capture the Alpha OCREQ V1 request including authored Build sources')
    source.add_argument('--with-build-sources', action='store_true',
                        help='include package-owned Build sources and entry selections in a closed-set v2 input')
    source.add_argument('--prepared-revision', metavar='COMMIT',
                        help='verify an existing Alpha v2 packet and manifest against an exact Git commit')
    parser.add_argument('--epsilon-compiler', type=Path,
                        help='compiled Epsilon bootstrap compiler that writes a framed guest outcome')
    parser.add_argument('--output', type=Path, default=ROOT / 'build/omega-construction/omega.tape')
    args = parser.parse_args()
    producer = args.epsilon_compiler
    if args.ocreq and producer is not None:
        parser.error('--epsilon-compiler consumes closed-set packets, use the fixed-point gate for OCREQ')
    if producer is not None:
        paths = [args.input, args.input.with_suffix('.json'), args.input.with_suffix('.result.json'),
                 producer, args.output]
        if len({path.resolve() for path in paths}) != len(paths):
            parser.error('the constructor, input, manifests and output need distinct paths')
    manifest_path = args.input.with_suffix('.json')
    prepared = args.prepared_revision is not None
    try:
        wire, manifest = compiler_input(with_build_sources=prepared or args.with_build_sources or args.ocreq, ocreq=args.ocreq,
                                        revision=args.prepared_revision, target='alpha_bootstrap')
    except (ValueError, subprocess.CalledProcessError) as error:
        parser.error(str(error))

    manifest_text = json.dumps(manifest, indent=2) + '\n'

    def matches_capture():
        try:
            return manifest_path.read_text() == manifest_text and args.input.read_bytes() == wire
        except (OSError, UnicodeError):
            return False

    if prepared:
        if not matches_capture():
            parser.error('prepared Alpha packet or manifest differs from the pinned deployment')
    else:
        args.input.parent.mkdir(parents=True, exist_ok=True)
        args.input.write_bytes(wire)
        manifest_path.write_text(manifest_text)
    if args.ocreq:
        print(f'Alpha OCREQ: {len(wire)} bytes sha256={manifest["input_sha256"]}')
        return 0
    print(f'compiler closure: {len(manifest["units"])} units, {manifest["source_bytes"]} source bytes; entry {manifest["units"][manifest["entry_unit"]]["path"]}::{ENTRY_NAME.decode()}')
    print(f'input: {args.input} sha256={manifest["input_sha256"]}')
    if producer is None:
        return 0
    compiler = producer.resolve(strict=True)
    compiler_sha = digest(compiler.read_bytes())
    args.output.parent.mkdir(parents=True, exist_ok=True)
    started = time.monotonic()
    result = subprocess.run([str(compiler)], input=wire, capture_output=True, check=False)
    tape, outcome = construction_observation(result.stdout, wire, manifest)
    if prepared:
        unchanged = matches_capture()
    else:
        current, _ = compiler_input(with_build_sources=args.with_build_sources, target='alpha_bootstrap')
        unchanged = current == wire
    unchanged = unchanged and digest(compiler.read_bytes()) == compiler_sha
    accepted = result.returncode == 0 and not result.stderr and bool(tape) and unchanged
    receipt = {'compiler': str(compiler), 'compiler_kind': 'epsilon-executable', 'compiler_sha256': compiler_sha,
               'input_sha256': manifest['input_sha256'], 'elapsed_seconds': time.monotonic() - started,
               'runner_sha256': compiler_sha, 'exit': result.returncode, 'stdout_bytes': len(result.stdout),
               'stdout_sha256': digest(result.stdout), 'stderr': result.stderr.decode(errors='replace'),
               'inputs_unchanged': unchanged, 'published': accepted, **outcome}
    if prepared:
        receipt['source_revision'] = args.prepared_revision
    if accepted:
        receipt.update(tape_bytes=len(tape), tape_sha256=digest(tape))
        with tempfile.NamedTemporaryFile(dir=args.output.parent, delete=False) as output:
            output.write(tape)
            temporary = Path(output.name)
        temporary.replace(args.output)
    args.input.with_suffix('.result.json').write_text(json.dumps(receipt, indent=2) + '\n')
    print(json.dumps(receipt, indent=2))
    return 0 if accepted else 1


if __name__ == '__main__':
    raise SystemExit(main())
