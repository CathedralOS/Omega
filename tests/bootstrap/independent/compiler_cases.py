"""Run closed-source Omega test cases through a supplied bootstrap compiler and Alpha."""
import argparse
from pathlib import Path
import struct
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / "tests/bootstrap"))
from compiled import execute, stamp

from independent.construct import encode


def application_packet(source):
    texts = source if isinstance(source, tuple) else (source,)
    units = [(0, part.encode("utf-8")) for part in texts]
    paths = ["main.omg", *(f"part{index}.omg" for index in range(1, len(units)))]
    return encode([("app", 0)], [], units, 0, b"main", paths=paths)[0]


def kernel_packet(driver_name, modules):
    kernel = ROOT / "source/subsystems/compiler/math-kernel"
    driver = ROOT / "tests/fixtures/bootstrap/kernel_terms/pass" / driver_name / "main.omg"
    sources = [(0, driver.read_bytes()), *((1, (kernel / name).read_bytes()) for name in modules)]
    return encode([("app", 0), ("kernel", 1)], [(0, 1, "kernel")], sources,
                  0, b"main", paths=["main.omg", *modules])[0]


def fixture_cases(directory):
    """Read each standalone Omega program with its expected Alpha exit or compiler refusal."""
    outcomes = {"exit": [], "refuse": []}
    seen = set()
    manifest = directory / "cases.tsv"
    for line_number, row in enumerate(manifest.read_text(encoding="utf-8").splitlines(), 1):
        try:
            name, outcome, status = row.split("\t")
            code = int(status)
            if outcome not in outcomes or name in seen or not name or Path(name).name != name:
                raise ValueError
        except ValueError as error:
            raise ValueError(f"{manifest}:{line_number}: invalid or duplicate case: {row}") from error
        seen.add(name)
        source = (directory / (name + ".omg")).read_bytes().decode("utf-8")
        outcomes[outcome].append((name, source, code))
    if not seen:
        raise ValueError(f"{manifest}: empty case suite")
    unlisted = sorted(path.name for path in directory.glob("*.omg") if path.stem not in seen)
    if unlisted:
        raise ValueError(f"{manifest}: Omega sources without an expected outcome: {unlisted}")
    return outcomes["exit"], outcomes["refuse"]


def run_cases(description, programs=None, refusals=None):
    parser = argparse.ArgumentParser(description=description)
    if programs is None:
        parser.add_argument("suite", type=Path, help="directory containing cases.tsv and its Omega sources")
    parser.add_argument("constructor", type=Path)
    parser.add_argument("output", type=Path, help="new directory for exact packets, observations and tapes")
    parser.add_argument("--seconds", type=int, help="optional limit per invocation")
    args = parser.parse_args()
    if programs is None:
        programs, refusals = fixture_cases(args.suite)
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
            assert status == expected_status and len(observation) == 9, (name, observation[:40])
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
