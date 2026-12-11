#!/usr/bin/env python3
"""Build the matching-host array lldiv provider and run its real C self-test."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess

LIBRARY_NAMES = {
    'Linux': 'lib{}.so',
    'Darwin': 'lib{}.dylib',
    'Windows': '{}.dll',
}


def build_commands(compiler, system, provider, executable, library, test_define):
    if system == 'Windows' and Path(compiler).stem.lower() == 'cl':
        common = [compiler, '/nologo', '/std:c11', '/W4', '/WX', '/O2']
        return [
            common + [f'/D{test_define}', f'/Fo{executable.with_suffix(".obj")}',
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
        common + [f'-D{test_define}', str(provider), '-o', str(executable)],
        common + shared + [str(provider), '-o', str(library)],
    ]


def prepare_fixture(fixture, description, library_stem, output_directory, test_define):
    parser = argparse.ArgumentParser(description=description)
    parser.add_argument('--output', type=Path)
    parser.add_argument('--cc', default=os.environ.get('CC'))
    arguments = parser.parse_args()
    system, machine = platform.system(), platform.machine().lower()
    if system not in LIBRARY_NAMES or machine not in ('x86_64', 'amd64', 'aarch64', 'arm64'):
        parser.error('the fixture supports the six hosted x86-64/ARM64 profiles')

    compiler = arguments.cc
    if not compiler:
        compiler = ('clang' if shutil.which('clang') else 'cl') if system == 'Windows' else 'cc'
    output = (arguments.output or fixture.parents[5] / 'build' / output_directory).resolve()
    output.mkdir(parents=True, exist_ok=True)
    executable = output / ('provider-test.exe' if system == 'Windows' else 'provider-test')
    library = output / LIBRARY_NAMES[system].format(library_stem)
    provider = fixture / 'provider.c'
    commands = build_commands(compiler, system, provider, executable, library, test_define)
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
    prepare_fixture(Path(__file__).resolve().parent, __doc__, 'omega_arraydiv_fixture',
                    'foreign_owned_array_division_fixture', 'ARRAY_DIVISION_FIXTURE_TEST')
