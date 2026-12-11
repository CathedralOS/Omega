#!/usr/bin/env python3
"""Build and exercise the matching-host C fixture; supplies no compiler semantics."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import shutil
import signal
import subprocess

LIBRARY_NAMES = {'Linux': 'lib{}.so',
                 'Darwin': 'lib{}.dylib',
                 'Windows': '{}.dll'}
CONTROLS = ['exhausted', 'null_root', 'stale', 'duplicate_register',
            'duplicate_complete', 'release_live', 'null_output',
            'duplicate_release', 'stale_pending']

def parse_fixture_args(parser):
    parser.add_argument('--cc', default=os.environ.get('CC'))
    arguments = parser.parse_args()
    system, machine = platform.system(), platform.machine().lower()
    if system not in LIBRARY_NAMES or machine not in ('x86_64', 'amd64', 'aarch64', 'arm64'):
        parser.error('the fixture supports the six hosted x86-64/ARM64 profiles')

    compiler = arguments.cc
    if not compiler:
        compiler = ('clang' if shutil.which('clang') else 'cl') if system == 'Windows' else 'cc'
    return arguments, system, machine, compiler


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


def prepare_fixture(fixture, library_stem, output_directory):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path)
    arguments, system, machine, compiler = parse_fixture_args(parser)
    output = (arguments.output or fixture.parents[4] / 'build' / output_directory).resolve()
    output.mkdir(parents=True, exist_ok=True)
    provider = fixture / 'provider.c'
    executable = output / ('provider-test.exe' if system == 'Windows' else 'provider-test')
    library = output / LIBRARY_NAMES[system].format(library_stem)
    commands = build_commands(compiler, system, provider, executable, library, 'RETENTION_FIXTURE_TEST')
    commands.append([str(executable)])
    for command in commands:
        result = subprocess.run(command, capture_output=True, text=True, timeout=60)
        if result.returncode:
            raise SystemExit(result.stdout + result.stderr)
    controls = []
    # Keep the deliberate instruction fault distinct from a normal exit,
    # breakpoint on Windows, or access violation.
    if system == 'Windows':
        trap = 0xc000001d
    elif machine in ('arm64', 'aarch64'):
        trap = -signal.SIGTRAP
    else:
        trap = -signal.SIGILL
    for case in CONTROLS:
        # A native executable observes the actual deliberate trap. Windows
        # ctypes catches SEH as a Python OSError instead of terminating with
        # the native exception status, so it is not this process-exit oracle.
        command = [str(executable), case]
        result = subprocess.run(command, capture_output=True, text=True, timeout=10)
        status = result.returncode
        if system == 'Windows':
            status &= 0xffffffff
        if status != trap:
            raise SystemExit(f'{case}: expected the native deliberate trap, '
                             f'observed {result.returncode}: {result.stderr}')
        controls.append({'case': case, 'exit': result.returncode})
    print(json.dumps({'host': platform.platform(), 'library': str(library),
                      'library_sha256': hashlib.sha256(library.read_bytes()).hexdigest(),
                      'provider_sha256': hashlib.sha256(provider.read_bytes()).hexdigest(),
                      'selftest_exit': 0, 'commands': commands, 'controls': controls}, indent=2))

if __name__ == '__main__':
    prepare_fixture(Path(__file__).resolve().parent, 'omega_nestlease_fixture',
                    'foreign_retained_nested_fixture')
