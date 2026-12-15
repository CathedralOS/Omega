#!/usr/bin/env python3
"""Match the root Build's joined Product definitions to its Rust-issued test group requests."""
import argparse
import json
from pathlib import Path
import struct
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import construct
from hosted_requests import project, source_arena
from services.process_domain import ROOT, embedding, epsilon_request, execute, pack


def check(data, scoped, builds, sources, requests):
    if data[:5] != b'\0\x2a\0\0\0' or len(data) < 5 + 32 * len(requests):
        raise ValueError(f'group join refused or truncated: {data[:5].hex()}')
    words = iter(value for (value,) in struct.iter_unpack('<I', data[5:]))
    owner, _, optimizations = next(words), next(words), next(words)
    for _ in range(optimizations):
        next(words)
    if owner != 0 or next(words) != len(requests):
        raise ValueError('the reached root group inventory differs from the ordinary Build')
    arena = source_arena(scoped)
    fixture_path = 'source/application/app_test_fixtures.omg'
    first, end = next((lo, hi) for path, lo, hi in sources if path == fixture_path)
    _, _, build = next(b for b in builds if b[:2] == (0, 'product.omg'))
    if arena.count(build) != 1:
        raise ValueError('expected the unique unmodified root Build')
    start = arena.index(build)
    results = []
    for request, row in zip(requests, struct.iter_unpack('<8I', data[-32 * len(requests):]), strict=True):
        _, ordinal, filename, site_lo, site_hi, *fields = request.split('\t')
        path = fields[8].split('::')
        adapter_name = fields[12].split('::') if len(fields) == 13 else []
        if (path[:1] != ['|app_fix|'] or len(path) != 3 or
                (adapter_name and (adapter_name[:1] != ['|app_fix|'] or len(adapter_name) != 2))):
            raise ValueError(f'unexpected ordinary request shape: {request}')
        issued = [next(words) for _ in range(8)]
        site = row[:2]
        if list(site) != issued[2:4] or arena[issued[4]:issued[5]].decode() != fields[8]:
            raise ValueError(f'group {ordinal} disagrees with its reached requirement')
        if adapter_name and arena[issued[6]:issued[7]].decode() != fields[12]:
            raise ValueError(f'group {ordinal} disagrees with its reached adapter')
        if not adapter_name and issued[6:] != [0, 0]:
            raise ValueError(f'group {ordinal} acquired an adapter occurrence')
        if filename != 'source/application/product.omg' or site != (start + int(site_lo), start + int(site_hi)):
            raise ValueError(f'group {ordinal} changed selecting site')
        names = path[1:] + adapter_name[1:]
        spans = list(zip(row[2::2], row[3::2], strict=True))
        if not adapter_name and spans.pop() != (0, 0):
            raise ValueError(f'group {ordinal} acquired an adapter')
        for name, (lo, hi) in zip(names, spans, strict=True):
            if not first <= lo < hi <= end or arena[lo:hi] != name.encode():
                raise ValueError(f'group {ordinal} did not resolve {name} from {fixture_path}')
        results.append(dict(ordinal=int(ordinal), source=fixture_path, declarations=[
            dict(name=name, start=lo-first, end=hi-first) for name, (lo, hi) in zip(names, spans, strict=True)]))
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('replay', type=Path)
    parser.add_argument('evaluator', type=Path)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    work = args.output.resolve()
    work.mkdir(parents=True)
    report, scoped, roots, _, builds, requests, _, sources = project(args.replay)
    if not requests:
        raise ValueError('the frozen root did not issue any test group')
    compiler = pack('bootstrap/omega/compiler/omega_compiler.epsilon.sources', work / 'omega.epsilon')
    closure = pack('bootstrap/epsilon/interpreter/epsilon_compiler.delta.sources', work / 'evaluator.delta')
    entry = embedding(compiler, scoped, roots)
    hook = b'1 -> final_stage(row, prepared, self.run_scoped_build(source, row, application))'
    if entry.count(hook) != 1:
        raise ValueError('missing final Build stage in the ordinary sequence')
    entry = entry.replace(hook, b'1 -> return self.observe_root_group_join(source, prepared, row)')
    for name in ['hosted_build_stage.epsilon', 'hosted_requests.epsilon', 'test_group_join.epsilon']:
        entry += (Path(__file__).parent / name).read_bytes()
    frame = epsilon_request(closure, entry, scoped)
    status, data = execute(args.evaluator.resolve(), frame)
    (work / 'observation.bin').write_bytes(data)
    if status:
        raise ValueError(f'evaluator exited {status}')
    groups = check(data, scoped, builds, sources, requests)
    (work / 'result.json').write_text(json.dumps(dict(complete=report['packet_sha256'],
        selected=construct.digest(scoped), compiler=construct.digest(compiler),
        request=construct.digest(frame), observation=construct.digest(data), groups=groups), indent=2)+'\n')
    print(f'{len(groups)} root group registrations matched their Product definitions')


if __name__ == '__main__':
    main()
