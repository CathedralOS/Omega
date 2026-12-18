"""Compare the production Build handoff from a Git tree and its frozen hosted deployment."""
import argparse
from collections import Counter
import json
import os
from pathlib import Path
import re
import struct
import subprocess
import tarfile

import construct
import deployment_origins


def reference_tree(snapshot, revision, destination, paths=('source',)):
    archive = destination.parent / 'source.tar'
    subprocess.run(['git', '--no-replace-objects', '-C', str(snapshot), 'archive',
                    '--output', str(archive), revision, *paths], check=True)
    with tarfile.open(archive) as source:
        source.extractall(destination, filter='data')
    archive.unlink()


def frozen_tree(packet, manifest, destination):
    size = int.from_bytes(packet[32:36], 'little')
    arena = memoryview(packet)[len(packet) - size:]
    for row in manifest['units']:
        path = destination / row['path']
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(arena[row['start']:row['end']])
    for row in manifest['build_units']:
        owner = manifest['packages'][row['supplier']]['root']
        path = destination / owner / row['path']
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(arena[row['source_start']:row['source_end']])


def observe(runner, directory, work, library, *, mode=None, test_group_requests=False, dependency_reach=False):
    suffix = {None: '', '--test-group-requests': '-test-groups', '--dependency-reach': '-dependency-reach'}
    name = directory.name + suffix[mode]
    output = work / (name + '.tsv')
    diagnostics = work / (name + '.stderr')
    with output.open('wb') as stdout, diagnostics.open('wb') as stderr:
        args = [runner, directory, work / (name + '-build')]
        if mode:
            args.append(mode)
        else:
            if test_group_requests:
                args.extend(['--test-group-requests-out', work / (directory.name + '-test-groups.tsv')])
            if dependency_reach:
                args.extend(['--dependency-reach-out', work / (directory.name + '-dependency-reach.tsv')])
        result = subprocess.run(args,
                                env={**os.environ, 'OMEGA_LIBRARY_ROOT': str(library)},
                                stdout=stdout, stderr=stderr)
    if result.returncode:
        raise ValueError(f'{directory.name} Build exited {result.returncode}: {diagnostics.read_text().strip()}')
    return [tuple(row.split('\t')) for row in output.read_text().splitlines()]


def selected_imports(plan, revision, packages):
    # The source roots normally exclude nested packages. The compiler's
    # admitted source map tells us exactly which files crossed that boundary.
    sources = {(row[2], row[1].replace('installed/', 'source/library/', 1)
                if row[1].startswith('installed/') else row[1]) for row in plan if row[0] == 'source'}
    imports = {}
    for package in packages:
        root = package['root'].encode('ascii')
        ordinary = deployment_origins.package_blobs(construct.ROOT, revision, root)
        prefix = package['root'] + '/'
        owner = '-' if package['role'] == 1 else package['name']
        selected = {path[len(prefix):].encode('ascii') for name, path in sources
                    if name == owner and path.startswith(prefix)}
        nested = selected - ordinary.keys()
        if nested:
            imports[root] = nested
    return imports


def missing_import(diagnostic, relative, package=None):
    # A requester outside the owning package names its supplier in braces.
    # Accept only the withheld path, optionally followed by the local binding.
    targets = (relative, f'{{{package}}}/{relative}') if package else (relative,)
    return 'SourceImportInvalid' in diagnostic and any(
        re.search(rf'no admitted logical file `{re.escape(target)}(?: as [A-Za-z_][A-Za-z_0-9]*)?`', diagnostic)
        for target in targets)


def verify_load_inputs(imported, declared, packages, runner, frozen, work, library):
    owners = {package['root'].encode('ascii'): package['name'] for package in packages}
    # Test imports are resolved before the Product selection. For any extra
    # file in the constructor input, require a specific missing-import refusal
    # when that file alone is withheld from the private replay tree.
    for root, paths in sorted(declared.items()):
        for path in sorted(paths - imported.get(root, set())):
            relative = path.decode('ascii')
            file = frozen / root.decode('ascii') / relative
            parked = work / 'withheld.omg'
            file.rename(parked)
            try:
                observe(runner, frozen, work, library)
            except ValueError as error:
                if not missing_import(str(error), relative, owners[root]):
                    raise
                imported.setdefault(root, set()).add(path)
            else:
                raise ValueError(f'unused explicit hosted import: {file}')
            finally:
                parked.rename(file)


def deployment_edges(packet, manifest):
    # The planner sees files. The constructor also consumes ordinal rows
    # that do not affect those files, so check the actual wire bindings.
    if len(packet) < 40:
        raise ValueError('truncated deployment header')
    zero, version, count, edges, units, _, _, _, size, builds = struct.unpack_from('<10I', packet)
    packages = manifest['packages']
    if (zero, version, count, edges) != (0, 2, len(packages), len(manifest['edges'])):
        raise ValueError('deployment graph header differs from the manifest')
    # Each package also has a two-word Build selection.
    if len(packet) != 40 + 12 * count + 16 * edges + 20 * units + 8 * count + 20 * builds + size:
        raise ValueError('deployment tables do not meet the source arena')
    arena = memoryview(packet)[len(packet) - size:]
    offset = 40
    for index, package in enumerate(packages):
        lo, hi, role = struct.unpack_from('<3I', packet, offset)
        if ([lo, hi, role] != package['row'] or role != package['role'] or
                not lo < hi <= size or arena[lo:hi] != package['name'].encode('ascii')):
            raise ValueError(f'deployment package {index} differs from the manifest')
        offset += 12
    bindings = []
    for index, expected in enumerate(manifest['edges']):
        owner, target, lo, hi = struct.unpack_from('<4I', packet, offset)
        if ([owner, target, lo, hi] != expected or owner >= count or target >= count or not lo < hi <= size):
            raise ValueError(f'deployment edge {index} differs from the manifest')
        bindings.append(('edge', packages[owner]['name'], bytes(arena[lo:hi]).decode('ascii'), packages[target]['name']))
        offset += 16
    return bindings


def check_deployment(plan, packet, manifest):
    packages = manifest['packages']
    edges = sorted(deployment_edges(packet, manifest))
    observed_edges = sorted(row for row in plan if row[0] == 'edge')
    if observed_edges != edges:
        missing = sorted((Counter(observed_edges) - Counter(edges)).elements())
        extra = sorted((Counter(edges) - Counter(observed_edges)).elements())
        raise ValueError(f'evaluated Product edges differ from the packet: missing={missing}, extra={extra}')
    # Core supplies the language implicitly. The installed system package is
    # an ordinary resolved dependency with a stable logical installation path.
    expected = sorted(('package', row['name'], 'installed/system' if row['role'] == 2 else row['root'])
                      for row in packages if row['role'] != 1)
    if sorted(row for row in plan if row[0] == 'package') != expected:
        raise ValueError('evaluated packages differ from the Product dependency graph')
    paths = {row['path']: row['sha256'] for row in manifest['units']}
    paths.update((packages[row['supplier']]['root'] + '/' + row['path'], row['sha256'])
                 for row in manifest['build_units'])
    selected_paths = {row[1] for row in plan if row[0] == 'source'}
    missing = sorted(path for path in selected_paths if not path.startswith(('installed/', 'compiler/')) and path not in paths)
    if missing:
        raise ValueError(f'Product source selected by the Build is absent from the deployment: {missing}')
    for row in plan:
        if row[0] != 'source':
            continue
        path = row[1]
        if path.startswith(('installed/system/', 'installed/core/')):
            path = 'source/library/' + path.removeprefix('installed/')
        if path in paths and row[-1] != paths[path]:
            raise ValueError(f'evaluated source bytes differ from the deployment: {path}')


def selected_product_packet(plan, packet, manifest):
    """Reframe the observed Product selection for comparison after Build evaluation."""
    packages = manifest['packages']
    arena_size = int.from_bytes(packet[32:36], 'little')
    arena = memoryview(packet)[len(packet) - arena_size:]
    units = manifest['units']
    # Unowned Product instances in the ordinary planner belong to the implicit
    # core installation. A physical path alone cannot establish its requester.
    captured = {(row['path'], '-' if packages[row['package']]['role'] == 1
                 else packages[row['package']]['name']): row for row in units}
    selected = set()
    for row in plan:
        if row[0] != 'source' or row[3] != 'Product':
            continue
        path, owner = row[1:3]
        if path.startswith('installed/'):
            path = 'source/library/' + path.removeprefix('installed/')
        unit = captured.get((path, owner))
        if unit is None or unit['id'] in selected:
            raise ValueError(f'absent or duplicate Product instance: {owner} {path}')
        if construct.digest(arena[unit['start']:unit['end']]) != row[-1]:
            raise ValueError(f'selected Product bytes differ: {owner} {path}')
        selected.add(unit['id'])
    ordinals = sorted(selected)
    if manifest['entry_unit'] not in selected:
        raise ValueError('Product selection omits the construction entry unit')
    kept = [units[i] for i in ordinals]
    edges = [(owner, supplier, bytes(arena[lo:hi]).decode('ascii'))
             for owner, supplier, lo, hi in manifest['edges']]
    builds = [(row['supplier'], row['path'], arena[row['source_start']:row['source_end']])
              for row in manifest['build_units']]
    bodies = [(row['package'], arena[row['start']:row['end']]) for row in kept]
    paths = [bytes(arena[row['path_start']:row['path_end']]).decode() for row in kept]
    result, _, _, _ = construct.encode(
        [(p['name'], p['role']) for p in packages], edges, bodies, ordinals.index(manifest['entry_unit']),
        manifest['entry_name'].encode('ascii'), paths=paths, build_sources=builds, build_entries=manifest['build_entries'])
    return result, len(bodies), sum(len(body) for _, body in bodies)


def prepare_selected_constructor(work, selected, manifest, compiler_revision):
    from whole_request import deployment_constructor, pack
    deployment_origins.check_revision(construct.ROOT, compiler_revision)
    source_root = work / 'constructor-sources'
    reference_tree(construct.ROOT, compiler_revision, source_root, ('bootstrap/omega', 'bootstrap/delta/compiler/support'))
    source = deployment_constructor(work, selected, manifest, source_root)
    (work / 'selected-constructor.epsilon').write_bytes(source)
    support = pack(source_root / 'bootstrap/delta/compiler/support/support.gamma.sources', work / 'support.bin')
    return {'constructor_revision': compiler_revision,
            'selected_constructor_bytes': len(source), 'selected_constructor_sha256': construct.digest(source),
            'delta_support_sha256': construct.digest(support)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('revision', help='immutable Git commit')
    parser.add_argument('output', type=Path, help='new directory for the two source trees and reports')
    parser.add_argument('--plan-runner', type=Path, required=True, help='bootstrap-hosted-build example binary')
    parser.add_argument('--reader', type=Path, help='optional prebuilt Omega deployment source-row reader')
    parser.add_argument('--omega', default='omega', help='compiler used to build the Omega source-row reader')
    parser.add_argument('--test-group-requests', action='store_true',
                        help='compare executed Build test-group declaration requests before Product typing')
    parser.add_argument('--dependency-reach', action='store_true',
                        help='compare requester-local Product service ceilings, including deferred service paths')
    parser.add_argument('--prepare-selected-constructor', metavar='COMPILER_COMMIT',
                        help='prepare the observed Product constructor and Delta support from this exact Git commit')
    args = parser.parse_args()
    work = args.output.resolve()
    work.mkdir(parents=True)
    reference, frozen = work / 'reference', work / 'frozen'
    packet, manifest = construct.compiler_input(True, revision=args.revision)
    (work / 'product.bin').write_bytes(packet)
    roots = [row['root'] for row in manifest['packages']]
    deployment_origins.verify(construct.ROOT, args.revision, roots, packet,
                              reader=args.reader, omega=args.omega)
    # Keep the complete installed vocabulary, including Build sources outside the Product packages.
    reference_tree(construct.ROOT, args.revision, reference)
    frozen_tree(packet, manifest, frozen)
    # Both snapshots must see the same installation outside their source
    # roots, even for a dependency with a path inside source/library.
    reference_tree(construct.ROOT, args.revision, work / 'installed', ('source/library',))
    library = work / 'installed/source/library'
    runner = args.plan_runner.resolve(strict=True)
    reference_plan = observe(runner, reference, work, library,
                             test_group_requests=args.test_group_requests,
                             dependency_reach=args.dependency_reach)
    check_deployment(reference_plan, packet, manifest)
    imported = selected_imports(reference_plan, args.revision, manifest['packages'])
    declared = deployment_origins.hosted_imports(construct.ROOT, args.revision)
    verify_load_inputs(imported, declared, manifest['packages'], runner, frozen, work, library)
    observed = work / 'hosted-imports.sources'
    observed.write_bytes(b''.join(root + b' ' + path + b'\n' for root, paths in sorted(imported.items())
                                  for path in sorted(paths)))
    if imported != declared:
        raise ValueError(f'captured nested Product imports differ from evaluated selections; see {observed}')
    frozen_plan = observe(runner, frozen, work, library,
                          test_group_requests=args.test_group_requests,
                          dependency_reach=args.dependency_reach)
    if reference_plan != frozen_plan:
        raise ValueError(f'Build handoffs differ; compare {work / "reference.tsv"} and {work / "frozen.tsv"}')
    installed_tree = deployment_origins.git_object(construct.ROOT, 'rev-parse',
                                                  args.revision + ':source/library').decode().strip()
    selected, product_count, product_bytes = selected_product_packet(frozen_plan, packet, manifest)
    (work / 'selected-product.bin').write_bytes(selected)
    report = {'revision': args.revision, 'installed_library_tree': installed_tree,
              'packet_sha256': manifest['input_sha256'],
              'packet_bytes': len(packet), 'product_units': len(manifest['units']),
              'build_files': len(manifest['build_units']), 'runner_sha256': construct.digest(runner.read_bytes()),
              'plan_sha256': construct.digest((work / 'frozen.tsv').read_bytes()),
              'selected_source_count': sum(row[0] == 'source' for row in frozen_plan),
              'selected_product_packet_sha256': construct.digest(selected), 'selected_product_packet_bytes': len(selected),
              'selected_product_units': product_count, 'selected_product_body_bytes': product_bytes,
              'product_edges': len(manifest['edges']),
              'optimization_mask': next(int(row[1]) for row in frozen_plan if row[0] == 'optimization-mask'),
              'optimization_selections': [row[1] for row in frozen_plan if row[0] == 'optimization']}
    if args.test_group_requests:
        original = [tuple(row.split('\t')) for row in (work / 'reference-test-groups.tsv').read_text().splitlines()]
        replay = [tuple(row.split('\t')) for row in (work / 'frozen-test-groups.tsv').read_text().splitlines()]
        if original != replay:
            raise ValueError('executed test-group requests changed between the reference and frozen deployments')
        report['test_group_requests'] = len(replay)
        report['test_group_requests_sha256'] = construct.digest((work / 'frozen-test-groups.tsv').read_bytes())
    if args.dependency_reach:
        original = [tuple(row.split('\t')) for row in (work / 'reference-dependency-reach.tsv').read_text().splitlines()]
        replay = [tuple(row.split('\t')) for row in (work / 'frozen-dependency-reach.tsv').read_text().splitlines()]
        if original != replay or [row for row in replay if row[0] == 'edge'] != sorted(
                row for row in frozen_plan if row[0] == 'edge'):
            raise ValueError('requester-local service ceilings or their Product edges changed')
        report['dependency_reach_sha256'] = construct.digest((work / 'frozen-dependency-reach.tsv').read_bytes())
    if args.prepare_selected_constructor:
        report.update(prepare_selected_constructor(work, selected, manifest, args.prepare_selected_constructor))
    (work / 'result.json').write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps(report))


if __name__ == '__main__':
    main()
