#!/usr/bin/env python3
"""Build and exercise the matching-host C fixture; supplies no compiler semantics."""
from pathlib import Path
import sys

if __name__ == '__main__':
    fixture = Path(__file__).resolve().parent
    sys.path.insert(0, str(fixture.parents[1] / 'foreign_nested_record_backing' / 'fixture'))
    from prepare import prepare_fixture

    prepare_fixture(fixture, 'omega_mutretain_fixture', 'foreign_retained_mutable_fixture')
