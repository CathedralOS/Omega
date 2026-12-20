"""Compare requests from the authored hosted Builds with the ordinary dependency graph."""
import argparse
import json
from pathlib import Path
import posixpath
import re
import struct
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import construct
from hosted_build_stage import span
from services.process_domain import ROOT, add_invocation_budget, embedding, epsilon_request, execute, pack
from replay_hosted_build import check_deployment

# The selected stage uses these declaration bodies to resolve its entry and
# service designators. All Build source files and package edges stay present.
SCOPE = {
    'source/application/main.omg',
    'source/application/app_test_fixtures.omg',
    'source/application/cli/live_native_provider.omg',
    'source/library/core/authority/filesystem_authority.omg',
    'source/library/core/authority/process_authority.omg',
    'source/library/core/concurrency/wait_wake.omg',
    'source/library/core/memory/unsafe.omg',
    'source/library/core/process/process_exit.omg',
    'source/library/core/types/never.omg',
    'source/library/system/time_host.omg',
    'source/library/system/targets/linux_x86_64/posix_loader/native_frame.omg',
    'source/library/system/targets/linux_x86_64/posix_loader/posix_loader.omg',
    'source/library/system/virtual_memory.omg',
}


def source_arena(packet):
    return packet[-struct.unpack_from('<I', packet, 32)[0]:]


def project(replay):
    report = json.loads((replay / 'result.json').read_text())
    packet, manifest = construct.compiler_input(True, revision=report['revision'])
    plan = (replay / 'frozen.tsv').read_bytes()
    groups = (replay / 'frozen-test-groups.tsv').read_bytes()
    for frozen, original, digest in [(plan, 'reference.tsv', 'plan_sha256'),
                                     (groups, 'reference-test-groups.tsv', 'test_group_requests_sha256')]:
        if frozen != (replay / original).read_bytes() or construct.digest(frozen) != report[digest]:
            raise ValueError(f'damaged ordinary Build handoff: {original}')
    if packet != (replay / 'product.bin').read_bytes() or construct.digest(packet) != report['packet_sha256']:
        raise ValueError('the complete deployment differs from the pinned Git source')
    arena = source_arena(packet)
    plan_rows = [tuple(line.split('\t')) for line in plan.decode().splitlines()]
    check_deployment(plan_rows, packet, manifest)
    planned = {(row[1], row[2], row[-1]) for row in plan_rows if row[0] == 'source' and row[3] == 'Product'}
    packages = manifest['packages']
    units, paths, source_files = [], [], []
    for unit in manifest['units']:
        path, owner = unit['path'], unit['package']
        if path not in SCOPE:
            continue
        body = span(arena, unit['start'], unit['end'])
        # A path dependency can live inside system's tree and still have
        # its own source root. The installed packages use logical paths.
        package = packages[owner]
        logical = path.replace('source/library/', 'installed/', 1) if package['role'] else path
        requester = '-' if package['role'] == 1 else package['name']
        if (logical, requester, construct.digest(body)) not in planned:
            raise ValueError(f'the ordinary planner did not select {path} with the captured bytes')
        units.append((owner, body))
        paths.append(str(Path(path).relative_to(packages[owner]['root'])))
        source_files.append(path)
    if set(source_files) != SCOPE:
        raise ValueError('missing a scoped Product source')
    input_edges = [(a, b, span(arena, lo, hi).decode()) for a, b, lo, hi in manifest['edges']]
    builds = [(b['supplier'], b['path'], span(arena, b['source_start'], b['source_end']))
              for b in manifest['build_units']]
    entry = source_files.index(manifest['units'][manifest['entry_unit']]['path'])
    projected, _, _, rows = construct.encode([(p['name'], p['role']) for p in packages], input_edges,
                                            units, entry, manifest['entry_name'].encode(), paths=paths,
                                            build_sources=builds, build_entries=manifest['build_entries'])
    roots = b''.join(p['root'].encode() + b'\0' for p in packages)
    sources = [(name, row[1], row[2]) for name, row in zip(source_files, rows, strict=True)]
    return report, projected, roots, packages, builds, groups.decode().splitlines(), input_edges, sources


def service_declaration(arena, coordinate, sources):
    for name, start, end in sources:
        if start <= coordinate < end:
            identifier = re.match(rb'[A-Za-z_][A-Za-z_0-9]*', arena[coordinate:end])
            prefix = arena[start:coordinate]
            if identifier and re.search(rb'\bboundary\s+trait\s+$', prefix):
                return dict(source=name, byte=coordinate - start, name=identifier[0].decode())
            break
    raise ValueError('service ceiling does not identify a boundary trait in an admitted source')


def check(observation, projected, packages, builds, ordinary_groups, edges, sources, expected_mask):
    arena = source_arena(projected)
    if observation[:5] != b'\0\x2a\0\0\0':
        raise ValueError(f'scoped Build observer refused: {observation[:9].hex()}')
    words = iter(v for (v,) in struct.iter_unpack('<I', observation[5:]))
    root_scope = next(words), [next(words) for _ in packages]
    system = next(i for i, p in enumerate(packages) if p['role'] == 2 and p['name'] == 'system')
    if root_scope != (1, [int(i == system) for i in range(len(packages))]):
        raise ValueError('the preparing Build did not issue only the bundled system supplier')
    root_groups, observed_edges, results = [], [], {}
    # The Epsilon observer sees ordinary bundled suppliers as Product
    # packages. The manifest retains their installation for edge matching.
    owners = {i for i, p in enumerate(packages) if construct.product_role(p['role']) == 0}
    for _ in owners:
        owner, statements = next(words), next(words)
        if owner not in owners or owner in results:
            raise ValueError('missing or duplicate ordinary Build owner')
        name = packages[owner]['name']
        build_name = 'product.omg' if owner == 0 else 'build.omg'
        _, _, body = next(b for b in builds if b[:2] == (owner, build_name))
        if arena.count(body) != 1:
            raise ValueError(f'cannot identify the exact Build source for {name}')
        start = arena.index(body)
        filename = packages[owner]['root'] + '/' + build_name
        tags = [next(words) for _ in range(next(words))]
        group_count = next(words)
        for ordinal in range(group_count):
            coords = [next(words) for _ in range(8)]
            author, site, req, adapter = [tuple(coords[i:i + 2]) for i in range(0, 8, 2)]
            for lo, hi in [author, site, req] + ([adapter] if adapter != (0, 0) else []):
                if not start <= lo < hi <= start + len(body):
                    raise ValueError(f'group escaped Build source {filename}')
            if owner == 0:
                row = ['test-group-request', ordinal, filename, site[0] - start, site[1] - start,
                       filename, author[0] - start, author[1] - start, span(arena, *author).decode(), 'false']
                for selected in [req] + ([adapter] if adapter != (0, 0) else []):
                    row.extend([filename, selected[0] - start, selected[1] - start, span(arena, *selected).decode()])
                root_groups.append('\t'.join(map(str, row)))
        registrations = []
        for _ in range(next(words)):
            kind, lo, hi = next(words), next(words), next(words)
            if not start <= lo < hi <= start + len(body) or kind not in (0, 1):
                raise ValueError(f'dependency escaped Build source {filename}')
            location = span(arena, lo, hi).decode()
            matches = [i for i, p in enumerate(packages)
                       if (kind == 0 and posixpath.relpath(p['root'], packages[owner]['root']) == location)
                       or (kind == 1 and p['role'] in (2, 3) and p['name'] == location)]
            if len(matches) != 1:
                raise ValueError(f'{name} registered an ambiguous or unknown supplier: {location}')
            supplier, = matches
            observed_edges.append((owner, supplier, packages[supplier]['name']))
            services = []
            for _ in range(next(words)):
                kind, start_site = next(words), next(words)
                if kind == 0:
                    service = service_declaration(arena, start_site, sources)
                    parents = []
                    while parent := next(words):
                        declaration = service_declaration(arena, parent, sources)
                        if parent == start_site or declaration in parents:
                            raise ValueError(f'repeated service ancestor in {filename}')
                        parents.append(declaration)
                    services.append(dict(service, parents=parents))
                elif kind == 1:
                    end_site = next(words)
                    if not start <= start_site < end_site <= start + len(body):
                        raise ValueError(f'deferred service escaped Build source {filename}')
                    services.append(dict(deferred=span(arena, start_site, end_site).decode(),
                                         source=filename, byte=start_site - start))
                else:
                    raise ValueError(f'invalid service occurrence in {filename}')
            registrations.append(dict(supplier=packages[supplier]['name'], source=location, services=services))
        results[owner] = dict(package=name, statements=statements, optimization_tags=tags,
                              test_group_requests=group_count, registrations=registrations)
    if next(words, None) is not None or root_groups != ordinary_groups:
        raise ValueError('test-group events differ from the complete ordinary Build or observation has trailing rows')
    if sorted(observed_edges) != sorted(edges):
        raise ValueError('issued requester-local Product registrations differ from the ordinary graph')
    if sum(1 << tag for tag in results[0]['optimization_tags']) != expected_mask:
        raise ValueError('executed root optimization selections differ from the ordinary Build')
    return results


def compare_reach(replay, result, expected_digest):
    original = (replay / 'reference-dependency-reach.tsv').read_bytes()
    frozen = (replay / 'frozen-dependency-reach.tsv').read_bytes()
    if frozen != original or construct.digest(frozen) != expected_digest:
        raise ValueError('damaged ordinary Product service ceiling report')
    edge_rows, identities, deferred = set(), {}, {}
    for line in frozen.decode().splitlines():
        kind, owner, alias, supplier, *value = line.split('\t')
        key = (owner, alias, supplier)
        if kind == 'edge' and not value and key not in edge_rows:
            edge_rows.add(key)
        elif kind in ('service', 'deferred') and len(value) == 1:
            table = identities if kind == 'service' else deferred
            table.setdefault(key, []).append(value[0])
        else:
            raise ValueError(f'invalid ordinary Product service row: {line}')
    matched = set()
    for record in result.values():
        for registration in record['registrations']:
            supplier = registration['supplier']
            # This ground subset issues the default package name on each registration.
            key = (record['package'], supplier, supplier)
            declared = registration['services']
            normal = identities.get(key, [])
            # A checked parent can be reached through several children on
            # one edge. The planner records each declaration only once.
            checked = {(item['source'], item['byte']): item['name']
                       for child in declared if 'deferred' not in child
                       for item in [child, *child['parents']]}
            paths = sorted(item['deferred'] for item in declared if 'deferred' in item)
            if key not in edge_rows or key in matched or len(checked) + len(paths) != len(normal):
                raise ValueError(f'issued service count or requester differs: {key}')
            matched.add(key)
            if paths != sorted(deferred.get(key, [])):
                raise ValueError(f'issued deferred Product service paths differ: {key}')
            for (source, _), name in checked.items():
                if source.startswith('source/library/core/'):
                    identity = (rf'trait-application(declaration(nominal\(toolchain-owner\,path\({name}\)\)),'
                                'arguments(),lifetimes())')
                    if identity not in normal:
                        raise ValueError(f'issued core service identity differs: {key} {name}')
            registration['ordinary_service_identities'] = normal
            registration['ordinary_deferred_service_paths'] = deferred.get(key, [])
    if matched != edge_rows or (identities.keys() | deferred.keys()) - matched:
        raise ValueError('incomplete ordinary Product service graph')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('replay', type=Path, help='complete replay_hosted_build.py --test-group-requests --dependency-reach output')
    parser.add_argument('output', type=Path)
    route = parser.add_mutually_exclusive_group(required=True)
    route.add_argument('--evaluator', type=Path)
    route.add_argument('--prepare', action='store_true', help='prepare the scoped Epsilon source for compilation')
    route.add_argument('--constructor', type=Path, help='native executable built from the prepared observer.epsilon')
    add_invocation_budget(parser)
    args = parser.parse_args()
    work = args.output.resolve()
    work.mkdir(parents=True)
    report, projected, roots, packages, builds, groups, edges, sources = project(args.replay)
    (work / 'scoped.bin').write_bytes(projected)
    compiler = pack('bootstrap/omega/compiler/omega_compiler.epsilon.sources', work / 'omega.epsilon')
    driver = embedding(compiler, projected, roots)
    hook = b'1 -> final_stage(row, prepared, self.run_scoped_build(source, row, application))'
    if driver.count(hook) != 1:
        raise ValueError('missing final Build stage in the production sequence')
    driver = driver.replace(hook, b'1 -> self.observe_hosted_builds(source, prepared, row)')
    driver += (ROOT / 'tests/bootstrap/independent/hosted/hosted_build_stage.epsilon').read_bytes()
    driver += Path(__file__).with_suffix('.epsilon').read_bytes()
    (work / 'observer.epsilon').write_bytes(driver)
    if args.prepare:
        pack('bootstrap/delta/compiler/support/support.gamma.sources', work / 'support.bin')
        return
    runner = (args.evaluator or args.constructor).resolve()
    frame = projected
    if args.evaluator:
        evaluator = pack('bootstrap/epsilon/interpreter/epsilon_compiler.delta.sources', work / 'evaluator.delta')
        frame = epsilon_request(evaluator, driver, projected)
    elif execute(runner, projected[:-1], args.seconds) != (0, struct.pack('<BI', 0, 3)):
        raise ValueError('compiled observer did not refuse a truncated deployment')
    code, observation = execute(runner, frame, args.seconds)
    (work / 'observation.bin').write_bytes(observation)
    if code:
        raise ValueError(f'Build observer exited {code}')
    results = check(observation, projected, packages, builds, groups, edges, sources, report['optimization_mask'])
    compare_reach(args.replay, results, report['dependency_reach_sha256'])
    output = dict(revision=report['revision'], complete_deployment=report['packet_sha256'],
                  scoped_deployment=construct.digest(projected), request=construct.digest(frame),
                  observer_source=construct.digest(driver), observation=construct.digest(observation),
                  ordinary_graph=report['plan_sha256'], ordinary_groups=report['test_group_requests_sha256'],
                  ordinary_reach=report['dependency_reach_sha256'], packages=list(results.values()))
    output['evaluator' if args.evaluator else 'constructor'] = construct.digest(runner.read_bytes())
    (work / 'result.json').write_text(json.dumps(output, indent=2) + '\n')
    print(f'{len(results)} authored Builds, {len(edges)} matched dependency registrations, {len(groups)} root test groups')


if __name__ == '__main__':
    main()
