"""Compare a seed-derived preparing Build with the ordinary hosted Build handoff."""
import argparse
import json
from pathlib import Path
import struct
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from services.process_domain import ROOT, epsilon_request, execute, pack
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


def optimization_controls(successor):
    assign = b'builder.product=BuildProduct::Application{name:"omega"}; '
    call = b'Optimizations::enable(@mutable builder.optimizations, Optimization::ControlFlowCleanup);'
    def stage(operations, helpers=b'', prefix=b''):
        return prefix + b'machine build(builder:@mutable BuildPlan){ ' + assign + operations + b' } ' + helpers
    helper = b'machine profile(builder:@mutable BuildPlan){ ' + call + b' }'
    return [
        ('hosted', successor),
        ('active', stage(b'profile(builder);', helper)),
        ('inactive', stage(b'', helper)),
        ('wrong-owner', stage(call.replace(b'Optimizations::', b'Foreign::'))),
        ('bare-installed-owner', stage(call, prefix=b'use substitute.omg as Optimizations; ')),
        ('file-qualified-owner', stage(call.replace(b'Optimizations::', b'|Optimizations|::'),
                                       prefix=b'use substitute.omg as Optimizations; ')),
        ('local-owner', stage(call, prefix=b'data Optimizations {} ')),
        ('local-plan', stage(call, prefix=b'data BuildPlan {} ')),
        ('wrong-handle', stage(call.replace(b'@mutable builder.', b'@mutable other.'))),
        ('shared', stage(call.replace(b'@mutable builder.', b'@builder.'))),
        ('wrong-choice', stage(call.replace(b'ControlFlowCleanup', b'UnknownChoice'))),
        ('duplicate', stage(call + b' ' + call)),
    ]


def observe_optimizations(run, name, successor, reference):
    controls = optimization_controls(successor)
    inputs = bytearray()
    for _, body in controls:
        inputs.extend(struct.pack('<HB', len(body), len(name)))
        inputs.extend(body + name)
    out = run('executed-optimizations', 2, bytes(inputs))
    result = {}
    offset = 0
    for case, body in controls:
        accepted, name_end, registrations, first, count = struct.unpack_from('<3IiI', out, offset)
        offset += 20
        tags = struct.unpack_from('<' + 'I' * count, out, offset)
        offset += 4 * count
        result[case] = dict(accepted=accepted, name_end=name_end, registrations=registrations,
                            first=first, tags=list(tags), mask=sum(1 << tag for tag in tags))
        if count and (first < 0 or body[first:first + len(b'Optimizations')] != b'Optimizations'):
            raise ValueError(f'{case}: invalid first selected operation coordinate')
    if offset != len(out):
        raise ValueError('trailing Build selection observations')
    if result['hosted']['mask'] != reference['optimization_mask']:
        raise ValueError(f'hosted Build selections differ from the ordinary profile: {result["hosted"]}')
    if result['active']['tags'] != [1] or not result['active']['accepted']:
        raise ValueError('reached Build helper did not select the expected tag')
    if not result['inactive']['accepted'] or result['inactive']['tags']:
        raise ValueError('an uncalled Build helper issued a selection')
    for case, _ in controls[3:-1]:
        if case == 'bare-installed-owner':
            if not result[case]['accepted'] or result[case]['tags'] != [1]:
                raise ValueError('a file alias hid the independently installed namespace')
        elif result[case]['accepted'] or result[case]['tags']:
            raise ValueError(f'{case}: accepted an unauthorized selection')
    if result['duplicate']['accepted'] or result['duplicate']['tags'] != [1]:
        raise ValueError('duplicate selection was accepted')
    return result


def observe_test_groups(run, name):
    requirement = b'|fix|::Checks::exercise'
    adapter = b'|fix|::with_fixture'
    call = b'builder.tests.group::<' + requirement + b', ' + adapter + b'>()'
    single = b'builder.tests.group::<' + requirement + b'>()'
    declaration = b'use fixtures.omg as fix; '
    def stage(body, helper=b''):
        return declaration + b'machine build(builder:@mutable BuildPlan){' + body + b'} ' + helper
    def discard(operation):
        return b'_ = ' + operation + b';'
    helper = b'machine configure(builder:@mutable BuildPlan){' + discard(call) + b'}'
    controls = [
        ('single', stage(discard(single)), b'build', single, requirement, b''),
        ('adapter', stage(b'configure(builder);', helper), b'configure', call, requirement, adapter),
        ('inactive', stage(b'', helper), None, None, None, None),
        ('wrong-handle', stage(discard(call.replace(b'builder.', b'other.'))), False, None, None, None),
        ('wrong-field', stage(discard(call.replace(b'.tests.', b'.other.'))), False, None, None, None),
        ('wrong-selector', stage(discard(call.replace(b'.tests.', b'::tests::'))), False, None, None, None),
        ('wrong-arity', stage(discard(call.replace(b'>()', b', Third>()'))), False, None, None, None),
        ('value-operand', stage(discard(call.replace(requirement, b'42u8'))), False, None, None, None),
    ]
    inputs = b''.join(struct.pack('<HB', len(source), len(name)) + source + name for _, source, *_ in controls)
    out = run('test-group-requests', 3, inputs)
    offset = 0
    result = {}
    for case, source, author, operation, expected, fixture in controls:
        accepted, count = struct.unpack_from('<II', out, offset)
        offset += 8
        if accepted != (author is not False) or count != int(isinstance(author, bytes)):
            raise ValueError(f'{case}: unexpected Build result {accepted} or registration count {count}')
        if count:
            coordinates = struct.unpack_from('<8I', out, offset)
            offset += 32
            actual = [span(source, start, end) if (start, end) != (0, 0) else b''
                      for start, end in zip(coordinates[::2], coordinates[1::2])]
            if actual != [author, operation, expected, fixture]:
                raise ValueError(f'{case}: registration has the wrong author, operation or declaration operands: {actual}')
        result[case] = dict(accepted=bool(accepted), registrations=count)
    if offset != len(out):
        raise ValueError('trailing test group observations')
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('replay', type=Path, help='successful replay_hosted_build.py output')
    parser.add_argument('output', type=Path, help='new directory for stage observations')
    parser.add_argument('--evaluator', required=True, type=Path)
    args = parser.parse_args()
    work = args.output.resolve()
    work.mkdir(parents=True)
    reference = json.loads((args.replay / 'result.json').read_text())
    packet, manifest = construct.compiler_input(True, revision=reference['revision'])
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
    selections = observe_optimizations(run, manifest['packages'][owner]['name'].encode(), successor, reference)
    groups = observe_test_groups(run, manifest['packages'][owner]['name'].encode())
    (work / 'test-group-observations.json').write_text(json.dumps(groups, indent=2) + '\n')
    (work / 'optimization-observations.json').write_text(json.dumps(selections, indent=2) + '\n')
    print(json.dumps({'revision': reference['revision'], 'successor': path, 'build_inputs': observed,
                      'executed_optimization_mask': selections['hosted']['mask']}))


if __name__ == '__main__':
    main()
