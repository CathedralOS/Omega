#!/usr/bin/env python3
"""Build the matching-host nested lldiv provider and run its real C self-test."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess

LIBRARIES = {
    'Linux': 'libomega_nesteddiv_fixture.so',
    'Darwin': 'libomega_nesteddiv_fixture.dylib',
    'Windows': 'omega_nesteddiv_fixture.dll',
}


def build_commands(compiler, system, provider, executable, library):
    if system == 'Windows' and Path(compiler).stem.lower() == 'cl':
        common = [compiler, '/nologo', '/std:c11', '/W4', '/WX', '/O2']
        return [
            common + ['/DNESTED_DIVISION_FIXTURE_TEST', f'/Fo{executable.with_suffix(".obj")}',
                      f'/Fe{executable}', str(provider)],
            common + ['/LD', f'/Fo{library.with_suffix(".obj")}', f'/Fe{library}',
                      str(provider), '/link', f'/IMPLIB:{library.with_suffix(".lib")}'],
        ]

    common = [compiler, '-std=c11', '-Wall', '-Wextra', '-Werror', '-O2']
    if system == 'Linux':
        shared = ['-fPIC', '-shared',
                  '-Wl,--version-script=' + str(provider.with_suffix('.map'))]
    elif system == 'Darwin':
        shared = ['-dynamiclib', '-Wl,-install_name,' + library.name]
    else:
        shared = ['-shared']
    return [
        common + ['-DNESTED_DIVISION_FIXTURE_TEST', str(provider), '-o', str(executable)],
        common + shared + [str(provider), '-o', str(library)],
    ]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path)
    parser.add_argument('--cc', default=os.environ.get('CC'))
    arguments = parser.parse_args()
    system, machine = platform.system(), platform.machine().lower()
    if system not in LIBRARIES or machine not in ('x86_64', 'amd64', 'aarch64', 'arm64'):
        parser.error('the fixture supports the six hosted x86-64/ARM64 profiles')

    compiler = arguments.cc
    if not compiler:
        compiler = ('clang' if shutil.which('clang') else 'cl') if system == 'Windows' else 'cc'
    fixture = Path(__file__).resolve().parent
    output = (arguments.output or fixture.parents[5] / 'build/foreign_nested_division_fixture').resolve()
    output.mkdir(parents=True, exist_ok=True)
    executable = output / ('provider-test.exe' if system == 'Windows' else 'provider-test')
    library = output / LIBRARIES[system]
    provider = fixture / 'provider.c'
    commands = build_commands(compiler, system, provider, executable, library)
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
        'provider_sha256': hashlib.sha256(provider.read_bytes()).hexdigest(),
        'map_sha256': hashlib.sha256((fixture / 'provider.map').read_bytes()).hexdigest(),
        'selftest_sha256': hashlib.sha256(executable.read_bytes()).hexdigest(),
        'selftest_exit': 0,
        'commands': commands,
    }, indent=2))


if __name__ == '__main__':
    main()
