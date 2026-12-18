"""Interleaved head-to-head throughput comparator for the Omega and Rust Wave 6 scanners.

We write two fixed payloads (4,096 repetitions of a clean declaration line and
the frozen `compiler_snapshot/program.omg`) into a temporary file and run both
binaries for 12 rounds, alternating execution order every round to cancel
thermal or scheduler drift and discarding the first 2 rounds as warmup. Each
invocation must report the exact payload byte count in `work_units`, a positive
`TIMING elapsed_ns`, and a non-trivia token count in `checksum` that matches
across both binaries and all rounds; otherwise we fail loudly. Outputs a JSON
report with the git revision, payload SHA-256, raw nanosecond samples, and
median GiB/s per scanner.
"""
import argparse
import hashlib
import json
import re
import statistics
import subprocess
import tempfile
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("omega", type=Path)
parser.add_argument("rust", type=Path)
args = parser.parse_args()
binaries = {"omega": args.omega.resolve(), "rust": args.rust.resolve()}
root = Path(__file__).resolve().parents[4]
revision = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=root, text=True).strip()
line = b"fn compute_value(alpha: usize, beta: usize) { let res = alpha; }\n"
cases = {"Repeated clean line": line * 4096,
         "Compiler snapshot (program.omg)": (root / "tools/bench/workloads/compiler_snapshot/program.omg").read_bytes()}
results = []
with tempfile.TemporaryDirectory() as directory:
    source = Path(directory) / "source.omg"
    for label, payload in cases.items():
        assert payload.endswith(b"\n")
        source.write_bytes(payload)
        samples = {name: [] for name in binaries}
        counts = set()
        for round_index in range(12):
            order = list(binaries) if round_index % 2 == 0 else list(reversed(binaries))
            for name in order:
                output = subprocess.check_output([binaries[name], source], stdin=subprocess.DEVNULL,
                                                 text=True, timeout=60)
                match = re.search(r"work_units=(\d+) work_kind=bytes checksum=(\d+)", output)
                timing = re.search(r"TIMING elapsed_ns=(\d+)", output)
                if not match or not timing or int(match[1]) != len(payload) or int(timing[1]) <= 0:
                    raise ValueError(f"Invalid {name} measurement: {output}")
                counts.add(int(match[2]))
                if round_index >= 2:
                    samples[name].append(int(timing[1]))
        if len(counts) != 1 or 0 in counts:
            raise ValueError(f"{label}: non-trivia token counts disagree: {counts}")
        results.append(dict(label=label, bytes=len(payload), sha256=hashlib.sha256(payload).hexdigest(),
                            tokens=counts.pop(), elapsed_ns=samples,
                            gib_s={name: len(payload) * 1e9 / (2**30 * statistics.median(times))
                                   for name, times in samples.items()}))
print(json.dumps(dict(revision=revision, samples=results), indent=2))
