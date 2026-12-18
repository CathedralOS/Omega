"""Verify shared OCREQ V1 structured package lineage and Phase 3 vectors."""
import unittest
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tests/bootstrap/conformance"))
import vectors


class StructuredLineagePhase3Tests(unittest.TestCase):
    def test_spec_golden_blake3_keys(self):
        cases = {label: key for label, _, err, key in vectors.ocreq_phase3_lineage_cases() if err is None}
        self.assertEqual(
            cases["origin-github"].hex(),
            "42be2ebbc6b873a7a921b50fb98f11e61a1b876cc1e5dad7437dd3b8871da6f2",
        )
        self.assertEqual(
            cases["origin-git-ssh"].hex(),
            "f4bbd55786769fc5cd7dc84ccdf017db1e7ee6ce55348837c1d05e94524192fa",
        )

    def test_all_six_origins_produce_distinct_nonzero_keys(self):
        origin_labels = [
            "origin-github",
            "origin-gitlab",
            "origin-git-https",
            "origin-git-ssh",
            "origin-git-scp",
            "origin-workspace",
            "origin-external-local",
            "origin-bundled",
        ]
        by_label = {label: (err, key) for label, _, err, key in vectors.ocreq_phase3_lineage_cases()}
        seen = set()
        for label in origin_labels:
            err, key = by_label[label]
            self.assertIsNone(err, label)
            self.assertEqual(len(key), 32, label)
            self.assertNotEqual(key, bytes(32), label)
            self.assertNotIn(key, seen, label)
            seen.add(key)

    def test_alias_and_resolution_invariance_and_ordering_cases(self):
        by_label = {label: (req, err, key) for label, req, err, key in vectors.ocreq_phase3_lineage_cases()}
        self.assertEqual(by_label["changed-resolution-a"][2], by_label["changed-resolution-b"][2])
        self.assertNotEqual(by_label["changed-resolution-a"][0], by_label["changed-resolution-b"][0])
        self.assertEqual(by_label["alias-only-a"][2], by_label["alias-only-b"][2])
        self.assertNotEqual(by_label["alias-only-a"][0], by_label["alias-only-b"][0])
        self.assertIsNone(by_label["changed-lineage-ordered"][1])
        self.assertIsNotNone(by_label["misordered-keys"][1])
        self.assertIsNotNone(by_label["duplicate-key-diff-resolution"][1])
        self.assertEqual(by_label["phase3-before-phase4-and-phase8"][1], by_label["misordered-keys"][1])


if __name__ == "__main__":
    unittest.main()
