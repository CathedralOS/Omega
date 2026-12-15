#!/usr/bin/env python3
"""Prepare the interpreted and compiled routes to the Omega construction application."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / "tests/bootstrap"))
from compiled import delta_request, pack, shell
from conformance.vectors import epsilon_request
from independent.epsilon.composition import compiler_source, linked_program
from independent import construct


def write(work, name, data):
    (work / name).write_bytes(data)
    print(f"{name}: {len(data)} bytes sha256={sha256(data).hexdigest()}")


def constructor_source(work, source_root=ROOT):
    library = pack(source_root / "bootstrap/omega/compiler/omega_compiler.epsilon.sources", work / "omega.epsilon")
    return library + (source_root / "bootstrap/omega/construct_omega.epsilon").read_bytes()


def pack_space_runs(packet):
    """Encode the approved literal. The independent input stays byte-exact."""
    packed = bytearray()
    # Each distance digit has 91 printable values, '#' through '}'.
    window = 91 * 91
    latest = {}
    prior = [-1] * window
    expire = window
    start = 0
    while start < len(packet):
        # Keep at most two windows of prefix positions in memory.
        if start >= expire:
            latest = {key: pos for key, pos in latest.items() if start - pos <= window}
            expire = start + window
        if packet.startswith(b'    ', start):
            end = min(start + 94, len(packet))
            pos = start + 4
            while pos < end and packet[pos] == 32:
                pos += 1
            packed.extend((126, pos - start + 31))
            start = pos
            continue

        # Inspect a bounded chain of earlier occurrences of this prefix.
        # The newest wins ties. A copy may overlap its own source.
        candidate = latest.get(packet[start:start + 6], -1)
        # A reference must save at least one byte over its five-byte code.
        count = 5
        limit = min(96, len(packet) - start)
        for _ in range(32):
            if candidate < 0 or start - candidate > window or count >= limit:
                break
            if packet.startswith(packet[start:start + count + 1], candidate):
                previous = candidate
                count += 1
                while count < limit and packet[previous + count] == packet[start + count]:
                    count += 1
            candidate = prior[candidate % window]

        if count >= 6:
            high, low = divmod(start - previous - 1, 91)
            packed.extend(b'~!')
            packed.extend((high + 35, low + 35, count + 29))
        else:
            octet = packet[start]
            packed.append(octet)
            if octet == 126:
                packed.append(octet)
            count = 1

        # Record interior positions too. Do this after searching so a
        # match exactly one window back still owns its link slot.
        for pos in range(start, start + count):
            prefix = packet[pos:pos + 6]
            prior[pos % window] = latest.get(prefix, -1)
            latest[prefix] = pos
        start += count
    return bytes(packed)


def deployment_constructor(work, packet, manifest, source_root=ROOT, *,
                           plan_target=None, probe_target=None, pack_spaces=False):
    from independent.process_domain import embedding, epsilon_literal
    if plan_target is not None and probe_target is not None:
        raise ValueError("choose one deployment purpose")
    roots = b''.join(row['root'].encode('ascii') + b'\0' for row in manifest['packages'])
    library = pack(source_root / "bootstrap/omega/compiler/omega_compiler.epsilon.sources", work / "omega.epsilon")
    approved = pack_space_runs(packet) if pack_spaces else packet
    source = embedding(library, approved, roots, source_root=source_root)
    if not pack_spaces and plan_target is None and probe_target is None:
        return source
    # Only the embedding chooses the literal encoding and construction purpose.
    hook = b'self.construct_deployment("'
    if source.count(hook) != 1:
        raise ValueError("expected one embedded deployment call")
    if plan_target is None and probe_target is None:
        return source.replace(hook, b'self.construct_packed_deployment("', 1)
    if probe_target is not None:
        start = b'self.probe_encoded(DeploymentEncoding::SpaceRuns, ' if pack_spaces else b'self.probe_deployment('
        return source.replace(hook, start + epsilon_literal(probe_target.encode("utf-8")) + b', "', 1)
    start = b'self.verify_encoded_plan(DeploymentEncoding::SpaceRuns, ' if pack_spaces else b'self.verify_plan('
    call = start + epsilon_literal(plan_target.encode("utf-8")) + b', "'
    return source.replace(hook, call, 1) + Path(__file__).with_name("deployment_plan.epsilon").read_bytes()


def small_constructor_case(root):
    source = b"machine main() -> u8 { 42 }\n"
    stdin, _, _, _ = construct.encode([("app", 0)], [], [(0, source)], 0, b"main", paths=["main.omg"])
    with tempfile.TemporaryDirectory() as temp:
        guest = constructor_source(Path(temp), root)
    return guest, stdin, None  # The emitted program must execute on Alpha.


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, help="directory for construction requests")
    parser.add_argument("--receipt", type=Path,
                        help="also write a private 8 MiB input version of the canonical evaluator Gamma receipt")
    parser.add_argument("--entry-control", action="store_true",
                        help="also frame the original package graph with just its entry source unit")
    parser.add_argument("--frame-result", type=Path, metavar="OBSERVATION",
                        help="use the prepared directory and frame the Epsilon compiler output for Delta")
    parser.add_argument("--product-cli", action="store_true",
                        help="capture source/application/build.omg and its packages instead of the construction application")
    parser.add_argument("--deployment-revision", metavar="COMMIT",
                        help="prepare a v2 process deployment from the exact Git commit and package roots")
    parser.add_argument("--pack-spaces", action="store_true",
                        help="encode spaces and repeated bytes in the embedded deployment, keeping product.bin unchanged")
    purpose = parser.add_mutually_exclusive_group()
    purpose.add_argument("--plan-target", metavar="TARGET",
                        help="replay the complete v2 Build graph for a concrete target without compiling a Product")
    purpose.add_argument("--probe-target", metavar="TARGET",
                         help="replay v2 Builds and run Product compilation without publishing a tape")
    args = parser.parse_args()
    if args.pack_spaces and not args.deployment_revision:
        parser.error("--pack-spaces requires --deployment-revision")
    if args.plan_target is not None and not args.deployment_revision:
        parser.error("--plan-target requires --deployment-revision")
    if args.probe_target is not None and not args.deployment_revision:
        parser.error("--probe-target requires --deployment-revision")
    work = args.output.resolve()
    if args.frame_result:
        if args.receipt or args.entry_control or args.product_cli or args.deployment_revision:
            parser.error("--frame-result uses an already prepared directory")
        try:
            program = linked_program(args.frame_result.read_bytes())
        except ValueError as error:
            parser.exit(1, str(error) + "\n")
        support = (work / "support.bin").read_bytes()
        write(work, "omega.delta", program)
        write(work, "omega.dcreq", delta_request(program, support, profile=2))
        return
    if args.deployment_revision and args.entry_control:
        parser.error("--entry-control uses a partial v1 request outside the complete v2 deployment")
    work.mkdir(parents=True)
    product = work / "product.bin"
    if args.deployment_revision:
        try:
            packet, manifest = construct.compiler_input(True, product_cli=args.product_cli,
                                                       revision=args.deployment_revision)
        except (ValueError, subprocess.CalledProcessError) as error:
            parser.exit(1, f"{parser.prog}: {error}\n")
        write(work, "product.bin", packet)
        if args.plan_target is not None:
            manifest.update(target=args.plan_target, contract="Build plan only, no Product publication")
        if args.probe_target is not None:
            manifest.update(target=args.probe_target, contract="Build and Product probe, no tape publication")
        product.with_suffix(".json").write_text(json.dumps(manifest, indent=2) + "\n")
        guest = deployment_constructor(work, packet, manifest, plan_target=args.plan_target,
                                       probe_target=args.probe_target, pack_spaces=args.pack_spaces)
    else:
        command = [sys.executable, Path(construct.__file__), "--input", product]
        if args.product_cli:
            command.append("--product-cli")
        subprocess.run(command, check=True)
        guest = constructor_source(work)
    evaluator = pack("bootstrap/epsilon/interpreter/epsilon_compiler.delta.sources",
                     work / "evaluator.delta")
    support = pack("bootstrap/delta/compiler/support/support.gamma.sources", work / "support.bin")
    interpreter = evaluator + (ROOT / "bootstrap/epsilon/interpreter.delta").read_bytes()
    write(work, "compiler.dcreq", delta_request(compiler_source(evaluator), support, profile=2))
    write(work, "evaluator.dcreq", delta_request(interpreter, support, profile=2))
    write(work, "whole.epsilon", guest)
    write(work, "whole.eereq", epsilon_request(evaluator, guest, product.read_bytes()))

    if args.entry_control:
        manifest = json.loads(product.with_suffix(".json").read_text())
        entry = manifest["units"][manifest["entry_unit"]]
        source = (ROOT / entry["path"]).read_bytes()
        if sha256(source).hexdigest() != entry["sha256"]:
            raise SystemExit("entry source changed after the constructor captured it")
        package_specs, edges = construct.package_graph(args.product_cli)
        packages = [(name, role) for name, _, role in package_specs]
        package_root = package_specs[entry["package"]][1]
        logical_path = Path(entry["path"]).relative_to(package_root).as_posix()
        stdin, _, _, _ = construct.encode(packages, edges, [(entry["package"], source)],
                                            0, construct.ENTRY_NAME, paths=[logical_path])
        write(work, "entry-unit.bin", stdin)
        write(work, "entry-unit.eereq", epsilon_request(evaluator, guest, stdin))

    if args.receipt:
        receipt = args.receipt.resolve(strict=True)
        shell('. "$OMEGA_REPO_ROOT/tools/bootstrap/paths.sh"; '
              '. "$OMEGA_REPO_ROOT/tools/bootstrap/epsilon/evaluator_env.sh"; '
              'require_epsilon_evaluator_entry_receipt_identity "$1"', receipt)
        original = receipt.read_bytes()
        adapter = (ROOT / "bootstrap/delta/compiler/support/adapter.gamma").read_bytes()
        old = b"(lt 4194304 (input))"
        if adapter.count(old) != 1 or original.count(adapter) != 1:
            raise SystemExit("expected one bound input limit in the generated Delta adapter")
        wide = adapter.replace(old, b"(lt 8388608 (input))")
        write(work, "epsilon-8m.gamma", original.replace(adapter, wide))


if __name__ == "__main__":
    main()
