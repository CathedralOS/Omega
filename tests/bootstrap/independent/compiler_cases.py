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


def run_cases(description, programs, refusals):
    parser = argparse.ArgumentParser(description=description)
    parser.add_argument("constructor", type=Path)
    parser.add_argument("output", type=Path, help="new directory for exact packets, observations and tapes")
    parser.add_argument("--seconds", type=int, help="optional limit per invocation")
    args = parser.parse_args()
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
