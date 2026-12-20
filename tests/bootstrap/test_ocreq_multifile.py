"""Verify shared multi-file and cross-package OCREQ V1 vectors for Omega D."""
import struct
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tests/bootstrap/conformance"))
import vectors


class OcreqMultifileTests(unittest.TestCase):
    def test_multifile_and_cross_package_vectors_well_framed(self):
        cases = list(vectors.ocreq_multifile_cases())
        self.assertGreaterEqual(len(cases), 12)
        positives = [label for label, _, expected in cases if expected is not None]
        refusals = [label for label, _, expected in cases if expected is None]
        self.assertEqual(
            positives,
            [
                "indexed-field-case-limits",
                "local-build-riscv-entry",
                "local-build-first",
                "local-build-second",
                "local-build-anonymous",
                "provider-linux-targets",
                "provider-first",
                "provider-second",
                "provider-isolated",
                "provider-indexed",
                "provider-cross-file",
                "provider-cross-file-indexed",
                "provider-crash",
                "provider-crash-narrow",
                "provider-crash-indexed",
                "provider-crash-blocks",
                "provider-blocks",
                "provider-blocks-narrow",
                "provider-blocks-false",
                "provider-blocks-transitive",
                "provider-blocks-never",
                "provider-array",
                "provider-array-indexed",
                "provider-array-exclusive",
                "provider-length",
                "provider-length-indexed",
                "provider-length-shared",
                "provider-result",
                "provider-result-indexed",
                "provider-result-record",
                "staged-build",
                "multifile-same-pkg",
                "multifile-cross-pkg-anon-root",
                "cross-pkg-named-subdir",
                "local-build-in-dep",
                "local-build-path",
                "local-build-staged-path",
                "local-build-scope-only",
                "local-build-scope-both",
                "supplier-provider",
                "supplier-provider-indexed",
                "supplier-provider-private",
                "build-demand-providers",
                "local-build-scope-split",
                "service-grant",
                "service-grant-child",
                "service-grant-transitive",
                "cross-file-fixture",
                "multi-operation-fixture",
                "multi-operation-inline",
                "multi-operation-named",
                "multi-operation-indexed",
                "multi-operation-named-indexed",
                "local-build-dep-group",
                "local-build-app-group",
                "local-build-dep-group-fixture",
                "local-build-app-group-fixture",
                "local-build-dep-group-forward",
                "local-build-app-group-forward",
                "local-build-dep-group-forward-open",
                "local-build-app-group-forward-open",
                "local-build-dep-group-forward-infer",
                "local-build-app-group-forward-infer",
                "local-build-dep-group-forward-empty",
                "local-build-app-group-forward-empty",
                "local-build-dep-group-tags",
                "local-build-app-group-tags",
                "local-build-dep-group-tags-adapter",
                "local-build-app-group-tags-adapter",
                "local-build-dep-group-private",
                "local-build-app-group-private",
                "local-build-dep-group-provider",
                "local-build-app-group-provider",
                "local-build-dep-group-host",
                "local-build-dep-group-host-abort",
                "local-build-dep-group-host-both",
                "build-demand-indirect",
                "build-demand-unused",
                "build-demand-local",
                "build-demand-local-unused",
                "build-demand-bare",
            ],
        )
        self.assertGreaterEqual(len(refusals), 9)
        for label, payload, _ in cases:
            self.assertTrue(payload.startswith(b"OCREQ\x01\x00\x00"), label)
            subject_len, inv_len = struct.unpack_from("<II", payload, 8)
            self.assertEqual(16 + subject_len + inv_len, len(payload), label)


if __name__ == "__main__":
    unittest.main()
