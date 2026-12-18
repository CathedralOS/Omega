"""Run closed-source Omega test cases through a supplied bootstrap compiler and Alpha."""
import argparse
import json
from pathlib import Path
import struct
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[4]
sys.path.insert(0, str(ROOT / "tests/bootstrap"))
from compiled import execute, stamp

from independent.construct import encode


def declaration(definitions, header):
    start = definitions.index(header)
    return definitions[start:definitions.index(b"\n}", start) + 2]


def numeric_policy_sources():
    numeric = ROOT / "source/library/core/numeric"
    policy = (numeric / "numeric_policy.omg").read_bytes()
    integer = (numeric / "integer.omg").read_bytes()
    # Keep the carrier predicate and its dependencies with the production domains.
    domains = policy[policy.index(b"use numeric/integer.omg;"):policy.index(b"public machine + Wrapping::add")]
    carriers = b"\n".join(declaration(integer, header) for header in (
        b"public data Carrier ", b"public machine carrier<T>", b"public machine is_fixed_width_integer<T>",
    ))
    return domains, carriers


def application_packet(source):
    texts = source if isinstance(source, tuple) else (source,)
    units = [(0, part.encode("utf-8")) for part in texts]
    paths = ["main.omg", *(f"part{index}.omg" for index in range(1, len(units)))]
    return encode([("app", 0)], [], units, 0, b"main", paths=paths)[0]


def package_sources(case_directory, manifest):
    records = json.loads(manifest.read_text(encoding="utf-8"))
    packages = [(record["name"], record.get("role", 0)) for record in records]
    indices = {name: index for index, (name, _) in enumerate(packages)}
    if not packages or len(indices) != len(packages):
        raise ValueError(f"{manifest}: expected distinct packages")
    edges, units, paths = [], [], []
    local_sources = set(case_directory.rglob("*.omg"))
    for owner, record in enumerate(records):
        if not record["name"] or Path(record["name"]).name != record["name"] or record["name"] == "..":
            raise ValueError(f"{manifest}: invalid package name {record['name']!r}")
        for dependency in record.get("uses", []):
            if isinstance(dependency, str):
                name = alias = dependency
            elif isinstance(dependency, dict) and dependency.keys() == {"package", "as"}:
                name, alias = dependency["package"], dependency["as"]
            else:
                raise ValueError(f"{manifest}: invalid dependency {dependency!r}")
            if not isinstance(name, str) or name not in indices:
                raise ValueError(f"{manifest}: unknown package {name!r}")
            if not isinstance(alias, str) or not alias or not alias.isascii():
                raise ValueError(f"{manifest}: expected a nonempty ASCII import spelling for {name}")
            edges.append((owner, indices[name], alias))
        if "root" in record:
            base = (ROOT / record["root"]).resolve()
            base.relative_to(ROOT)
        else:
            base = case_directory / record["name"]
        for name in record["files"]:
            path = base / name
            if Path(name).is_absolute() or ".." in Path(name).parts or path.suffix != ".omg":
                raise ValueError(f"{manifest}: invalid Omega source {name}")
            local = case_directory / record["name"] / name
            if "root" in record and local in local_sources:
                if path.exists():
                    raise ValueError(f"{manifest}: both a fixture and maintained source for {name}")
                path = local
            units.append((owner, path.read_bytes()))
            paths.append(name)
            local_sources.discard(path)
    if not units or local_sources:
        raise ValueError(f"{case_directory}: missing unit or unlisted Omega source: {local_sources}")
    return packages, edges, units, paths


def fixture_sources(case_directory):
    if case_directory.is_file():
        return [("app", 0)], [], [(0, case_directory.read_bytes())], ["main.omg"]
    for manifest in (case_directory / "packages.json", case_directory.parent / "packages.json"):
        if manifest.is_file():
            return package_sources(case_directory, manifest)
    main = case_directory / "main.omg"
    if not main.is_file():
        raise ValueError(f"{case_directory}: missing main.omg")
    files = [main, *sorted(path for path in case_directory.iterdir() if path != main)]
    if any(path.suffix != ".omg" or not path.is_file() for path in files):
        raise ValueError(f"{case_directory}: expected only Omega source files")
    return [("app", 0)], [], [(0, path.read_bytes()) for path in files], [path.name for path in files]


def fixture_rows(directory):
    """Read each standalone Omega program with its expected Alpha exit or compiler refusal."""
    results = []
    seen = set()
    remaining = {path for path in directory.iterdir() if path.is_dir() or path.suffix == ".omg"}
    manifest = directory / "cases.tsv"
    for line_number, row in enumerate(manifest.read_text(encoding="utf-8").splitlines(), 1):
        try:
            name, outcome, status, *location = row.split("\t")
            code = int(status)
            if location and (outcome != "refuse" or len(location) != 2 or not location[1]):
                raise ValueError
            if outcome not in ("exit", "refuse") or name in seen or not name or Path(name).name != name:
                raise ValueError
        except ValueError as error:
            raise ValueError(f"{manifest}:{line_number}: invalid or duplicate case: {row}") from error
        seen.add(name)
        file = directory / (name + ".omg")
        folder = directory / name
        candidates = [path for path in (file, folder) if path in remaining]
        if len(candidates) != 1:
            raise ValueError(f"{manifest}:{line_number}: expected exactly one file or directory for {name}")
        case = candidates[0]
        remaining.remove(case)
        packages, edges, units, paths = fixture_sources(case)
        packet, _, _, rows = encode(packages, edges, units, 0, b"main", paths=paths)
        if location:
            try:
                index = int(location[0])
                if not 0 <= index < len(units):
                    raise ValueError
                offset = units[index][1].index(location[1].encode("utf-8"))
            except ValueError as error:
                raise ValueError(f"{manifest}:{line_number}: unknown unit or missing diagnostic text") from error
            code = (code, rows[index][1] + offset)
        results.append((name, packet, outcome, code))
    if not seen:
        raise ValueError(f"{manifest}: empty case suite")
    unlisted = sorted(path.name for path in remaining)
    if unlisted:
        raise ValueError(f"{manifest}: Omega sources without an expected outcome: {unlisted}")
    return results


def fixture_cases(directory):
    outcomes = {"exit": [], "refuse": []}
    for name, packet, outcome, code in fixture_rows(directory):
        outcomes[outcome].append((name, packet, code))
    return outcomes["exit"], outcomes["refuse"]


def run_cases(description, programs=None, refusals=None):
    parser = argparse.ArgumentParser(description=description)
    if programs is None:
        parser.add_argument("suite", type=Path, help="directory containing cases.tsv and its Omega sources")
        parser.add_argument("--case", help="run one named fixture from the suite")
    parser.add_argument("constructor", type=Path)
    parser.add_argument("output", type=Path, help="new directory for exact packets, observations and tapes")
    parser.add_argument("--seconds", type=int, help="optional limit per invocation")
    args = parser.parse_args()
    if programs is None:
        programs, refusals = fixture_cases(args.suite)
        if args.case is not None:
            programs = [row for row in programs if row[0] == args.case]
            refusals = [row for row in refusals if row[0] == args.case]
            if not programs and not refusals:
                parser.error(f"{args.suite}: unknown case {args.case!r}")
    directory = args.output.resolve()
    directory.mkdir(parents=True, exist_ok=False)
    producer = args.constructor.resolve(strict=True)
    cases = [(name, source, 0, code) for name, source, code in programs]
    cases.extend((name, source, code, None) for name, source, code in refusals)
    for name, source, expected_status, expected in cases:
        packet = source if isinstance(source, bytes) else application_packet(source)
        (directory / (name + ".bin")).write_bytes(packet)
        result = subprocess.run([producer], input=packet, capture_output=True, timeout=args.seconds)
        observation = result.stdout
        (directory / (name + ".eeout")).write_bytes(observation)
        assert result.returncode == 0 and result.stderr == b"", (name, result.returncode, result.stderr)
        assert len(observation) >= 5 and observation[0] == 0, (name, observation[:40])
        status = struct.unpack_from("<i", observation, 1)[0]
        if expected is None:
            assert len(observation) == 9, (name, observation[:40])
            actual = struct.unpack_from("<iI", observation, 1) if isinstance(expected_status, tuple) else status
            assert actual == expected_status, (name, actual, expected_status)
        else:
            assert status == 0 and len(observation) > 5, (name, observation[:40])
            tape = directory / (name + ".tape")
            tape.write_bytes(observation[5:])
            image = directory / name
            stamp(tape, image)
            assert execute(image, timeout=args.seconds) == (expected, b""), name
        print(f"{name}: passed", flush=True)
    print(f"{len(programs)} executed products and {len(cases) - len(programs)} refusals")


if __name__ == "__main__":
    run_cases(__doc__)
