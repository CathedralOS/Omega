"""Compare a seed-derived preparing Build with the ordinary hosted Build handoff."""
import argparse
import json
from pathlib import Path
import struct

from process_domain import ROOT, epsilon_request, execute, pack
import construct
from deployment_origins import canonical_path


def span(source, start, end):
    if not 0 <= start < end <= len(source):
        raise ValueError(f'invalid source span {start}..{end}')
    return source[start:end]


def words(record, width):
    if len(record) % (width * 4):
        raise ValueError('incomplete Epsilon observation')
    return struct.iter_unpack('<' + 'I' * width, record)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('replay', type=Path, help='successful replay_hosted_build.py output')
    parser.add_argument('output', type=Path, help='new directory for stage observations')
    parser.add_argument('--evaluator', required=True, type=Path)
    args = parser.parse_args()
    work = args.output.resolve()
    work.mkdir(parents=True)
    reference = json.loads((args.replay / 'result.json').read_text())
    packet, manifest = construct.compiler_input(True, product_cli=True, revision=reference['revision'])
    plan = (args.replay / 'frozen.tsv').read_bytes()
    if (packet != (args.replay / 'product.bin').read_bytes() or
            construct.digest(plan) != reference['plan_sha256'] or
            plan != (args.replay / 'reference.tsv').read_bytes()):
        raise ValueError('frozen packet or ordinary Build handoff differs from the replay')
    arena = packet[-int.from_bytes(packet[32:36], 'little'):]
    units = manifest['build_units']
    owner = manifest['units'][manifest['entry_unit']]['package']
    root = units[dict(manifest['build_entries'])[owner]]
    if root['supplier'] != owner:
        raise ValueError('hosted Build must be owned by the application')
    source = span(arena, root['source_start'], root['source_end'])
    closure = pack('bootstrap/epsilon/interpreter/epsilon_compiler.delta.sources', work / 'evaluator.delta')
    library = pack('bootstrap/omega/compiler/omega_compiler.epsilon.sources', work / 'omega.epsilon')
    entry = (ROOT / 'bootstrap/omega/construct_omega.epsilon').read_bytes()
    hook = b'self.construct_standalone("");'
    if entry.count(hook) != 1:
        raise ValueError('missing standalone constructor entry')
    driver = library + entry.replace(hook, b'self.observe_stage();') + Path(__file__).with_suffix('.epsilon').read_bytes()

    def run(name, mode, body):
        code, output = execute(args.evaluator.resolve(), epsilon_request(closure, driver, bytes([mode]) + body))
        (work / (name + '.bin')).write_bytes(output)
        if code != 0 or output[:5] != bytes(5):
            raise ValueError(f'{name}: host exit {code}, guest {output[:9].hex()}')
        return output[5:]

    def preparing(name, body):
        out = run(name, 0, body)
        entry, = words(out[:8], 2)
        successor = span(body, *entry)
        if not canonical_path(successor):
            raise ValueError('invalid successor path')
        registrations = [(kind, span(body, lo, hi)) for kind, lo, hi in words(out[8:], 3)]
        return successor.decode('ascii'), registrations

    path, registrations = preparing('root', source)
    if registrations != [(1, b'system')]:
        raise ValueError(f'unexpected preparing registrations: {registrations!r}')
    selected, = (row for row in units if row['supplier'] == owner and row['path'] == path)
    successor = span(arena, selected['source_start'], selected['source_end'])
    imports = words(run('successor-imports', 1, successor), 4)
    package, = (row for row in manifest['packages'] if row['role'] == 2 and row['name'] == 'system')
    observed = []
    for lo, hi, start, end in imports:
        if lo == hi or span(successor, lo, hi) != registrations[0][1]:
            continue
        file = span(successor, start, end)
        if not canonical_path(file):
            raise ValueError('invalid staged import path')
        relative = file.decode('ascii')
        unit, = (row for row in manifest['units'] if row['path'] == package['root'] + '/' + relative)
        row = '\t'.join(('source', 'installed/system/' + relative, 'system', 'Build', 'User', unit['sha256']))
        if row.encode() not in plan.splitlines():
            raise ValueError(f'ordinary Build did not select {relative} with the staged bytes')
        observed.append((relative, unit['sha256']))
    if not observed:
        raise ValueError('expected a selected system Build input')
    call = b'    _ = |dependency|::add(builder, system);\n'
    if source.count(call) != 1 or preparing('without-add', source.replace(call, b'')) != (path, []):
        raise ValueError('removing the executed registration must preserve only the successor path')
    print(json.dumps({'revision': reference['revision'], 'successor': path, 'build_inputs': observed}))


if __name__ == '__main__':
    main()
