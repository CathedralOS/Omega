#!/usr/bin/env python3
"""Exercise a standalone Alpha process assigned to one exact Build deployment."""
import argparse
import runpy
from itertools import chain
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from services.build_dependencies import deployments as dependency_deployments
from services.build_designators import deployments as designator_deployments
from services.fixture_satisfactions import deployments as fixture_deployments
from services.ordinary_test_requirements import deployments as conformance_deployments
from services.sealed_providers import deployments as sealed_deployments
from services.stream_primitives import deployments as stream_deployments
from services.terminal_provider_selection import deployments as terminal_deployments
from services.service_reach import (ROOT, add_invocation_budget, epsilon_request, execute,
                           pack, rooted_application_cases, stamp)


def epsilon_literal(data):
    spelling = [bytes([byte]) if 32 <= byte < 127 and byte not in (34, 92)
                else f'\\x{byte:02x}'.encode() for byte in range(256)]
    literal = bytearray(b'"')
    for byte in data:
        literal.extend(spelling[byte])
    literal.append(34)
    return bytes(literal)


def embedding(library, deployment, roots=b'', *, source_root=ROOT):
    # The immutable argument belongs to the embedding. Guest input has its own
    # transport and cannot select the argument or modify the entry source.
    entry = (source_root / 'bootstrap/omega/construct_omega.epsilon').read_bytes()
    hook = b'self.construct_standalone("");'
    if entry.count(hook) != 1:
        raise ValueError('standalone embedding hook changed')
    declaration = (b'self.construct_deployment(' + epsilon_literal(deployment) + b', ' + epsilon_literal(roots) + b');'
                   if roots else b'self.construct_standalone(' + epsilon_literal(deployment) + b');')
    return library + entry.replace(hook, declaration)


DEPLOYMENTS = {
    'construction-tables': ('construction-source-tables', 42),
    'construction-input': ('construction-input-reader', 42),
    'selected': ('build-selection-grants-no-domain', -257),
    'current-package-successor': ('build-current-package-successor', -257),
    'unselected': ('build-missing-provider-no-domain', None),
    'called-helper': ('build-called-helper', -257),
    'hosted-helper': ('build-hosted-helper', None),
    'unreached-helper': ('build-unreached-helper', None),
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    deployments = chain(dependency_deployments(), designator_deployments(), terminal_deployments(),
                        conformance_deployments(), fixture_deployments(), stream_deployments(), sealed_deployments())
    standalone = {name: (wire, roots, status) for name, wire, roots, status in deployments}
    parser.add_argument('--deployment', choices=[*DEPLOYMENTS, *standalone], default='selected')
    route = parser.add_mutually_exclusive_group()
    route.add_argument('--constructor', type=Path, help='native constructor built from the generated embedding')
    route.add_argument('--evaluator', type=Path, help='run the generated embedding under an Epsilon evaluator')
    add_invocation_budget(parser)
    args = parser.parse_args()
    work = args.output.resolve()
    work.mkdir(parents=True, exist_ok=True)
    cases = {name: (wire, outcome) for name, wire, outcome in rooted_application_cases()}
    if args.deployment in standalone:
        approved, roots, expected = standalone[args.deployment]
    else:
        case, process_exit = DEPLOYMENTS[args.deployment]
        approved, refusal = cases[case]
        expected = process_exit if process_exit is not None else refusal
        roots = b''
    other = cases['build-entry-without-selection'][0]
    library = pack('bootstrap/omega/compiler/omega_compiler.epsilon.sources', work / 'omega.epsilon')
    driver = embedding(library, approved, roots)
    (work / 'constructor.epsilon').write_bytes(driver)
    (work / 'deployment.input').write_bytes(approved)
    (work / 'other.input').write_bytes(other)
    changed = approved[:-1] + bytes([approved[-1] ^ 1])
    (work / 'changed-last-byte.input').write_bytes(changed)
    if not (args.constructor or args.evaluator):
        return
    if args.evaluator:
        evaluator = pack('bootstrap/epsilon/interpreter/epsilon_compiler.delta.sources', work / 'evaluator.delta')
    for name, wire in [('deployment', approved), ('other', other), ('changed-last-byte', changed)]:
        request = epsilon_request(evaluator, driver, wire) if args.evaluator else wire
        runner = args.evaluator or args.constructor
        code, observed = execute(runner.resolve(), request, args.seconds)
        (work / f'{name}.out').write_bytes(observed)
        if code:
            raise SystemExit(f'{name}: constructor exited {code}')
        outcome = expected if name == 'deployment' else bytes([0, 3, 0, 0, 0])
        if isinstance(outcome, bytes):
            if observed != outcome:
                raise SystemExit(f'{name}: expected {outcome.hex()}, got {observed[:32].hex()}')
            print(f'{name}: refused, no tape', flush=True)
            continue
        if not observed.startswith(bytes(5)) or len(observed) == 5:
            raise SystemExit(f'{name}: expected tape, got {observed[:32].hex()}')
        tape = work / 'exit.tape'
        tape.write_bytes(observed[5:])
        seed = work / 'exit'
        stamp(tape, seed)
        observe = runpy.run_path(str(ROOT / 'tests/bootstrap/interpreted/alpha/reference/alpha_ref.py'))['observe']
        examples = [(b'', outcome, b'')] if isinstance(outcome, int) else outcome
        for data, status, output in examples:
            alpha = observe(observed[5:], data)
            linux = execute(seed, data, timeout=args.seconds)
            if alpha != (status & 0xffffffff, output) or linux != (status & 0xff, output):
                raise SystemExit(f'{name} input {data!r} expected status {status}, output {output!r}, '
                                 f'got Alpha {alpha!r}, Linux {linux!r}')
            print(f'{name}: Alpha HALT {alpha[0]:#x}, Linux exit {linux[0]}, output {output!r}', flush=True)


if __name__ == '__main__':
    main()
