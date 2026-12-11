#!/usr/bin/env python3
"""Build the matching-host nested lldiv provider and run its real C self-test."""
from pathlib import Path
import sys


if __name__ == '__main__':
    fixture = Path(__file__).resolve().parent
    sys.path.insert(0, str(fixture.parents[1] / 'arrays' / 'fixture'))
    from prepare import prepare_fixture

    prepare_fixture(fixture, __doc__, 'omega_nesteddiv_fixture',
                    'foreign_nested_division_fixture', 'NESTED_DIVISION_FIXTURE_TEST')
