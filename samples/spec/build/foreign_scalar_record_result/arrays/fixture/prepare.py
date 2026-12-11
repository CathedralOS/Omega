#!/usr/bin/env python3
"""Build the matching-host array lldiv provider and run its real C self-test."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import subprocess
import sys

LIBRARIES = {
    'Linux': 'libomega_arraydiv_fixture.so',
    'Darwin': 'libomega_arraydiv_fixture.dylib',
    'Windows': 'omega_arraydiv_fixture.dll',
}


def main():
    fixture = Path(__file__).resolve().parent
    sys.path.insert(0, str(fixture.parents[2] / 'foreign_nested_record_backing' / 'fixture'))
    from prepare import build_commands, select_compiler

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path)
    parser.add_argument('--cc', default=os.environ.get('CC'))
    arguments = parser.parse_args()
    system, machine = platform.system(), platform.machine().lower()
    if system not in LIBRARIES or machine not in ('x86_64', 'amd64', 'aarch64', 'arm64'):
        parser.error('the fixture supports the six hosted x86-64/ARM64 profiles')
    compiler = select_compiler(arguments.cc, system)
    output = (arguments.output or fixture.parents[5] / 'build/foreign_owned_array_division_fixture').resolve()
    output.mkdir(parents=True, exist_ok=True)
    executable = output / ('provider-test.exe' if system == 'Windows' else 'provider-test')
    library = output / LIBRARIES[system]
    commands = build_commands(compiler, system, fixture / 'provider.c',
                              executable, library, 'ARRAY_DIVISION_FIXTURE_TEST')
    commands.append([str(executable)])
    for command in commands:
        result = subprocess.run(command, capture_output=True, text=True, timeout=60)
        if result.returncode:
            raise SystemExit(result.stdout + result.stderr or
                             f'fixture command failed with exit {result.returncode}: {command}')
    print(json.dumps({
        'host': platform.platform(),
        'library': str(library),
        'library_sha256': hashlib.sha256(library.read_bytes()).hexdigest(),
        'provider_sha256': hashlib.sha256((fixture / 'provider.c').read_bytes()).hexdigest(),
        'map_sha256': hashlib.sha256((fixture / 'provider.map').read_bytes()).hexdigest(),
        'selftest_sha256': hashlib.sha256(executable.read_bytes()).hexdigest(),
        'selftest_exit': 0,
        'commands': commands,
    }, indent=2))


if __name__ == '__main__':
    main()
