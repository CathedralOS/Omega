import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

import spec_parity


class RejectionReasonTests(unittest.TestCase):
    def test_path_only_matches_do_not_earn_agreement(self):
        rust = b"error: /samples/linear/main.omg:3:39: expected expression"
        omega = b"error: check samples/linear/main.omg (err=11, stage=check, pos=80): expected expression"
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            sample = root / "invalid"
            sample.mkdir()
            (sample / "main.omg").touch()
            (sample / "sample.json").write_text('{"rejection_contains":["linear"]}')
            project = spec_parity.load_sample_project(sample, root)
            outputs = [(1, b"", rust, False), (1, b"", omega, False)]
            with patch.object(spec_parity, "run_cmd", side_effect=outputs):
                row = spec_parity.evaluate_sample(
                    project, Path("rust"), Path("omega"), "linux_x86_64", "check", False, 60
                )

        self.assertEqual(row["rust"]["status"], "fail")
        self.assertEqual(row["omega"]["status"], "reject_semantic")
        self.assertEqual(row["rust"]["first_diagnostic"], rust.decode())
        self.assertEqual(row["omega"]["first_diagnostic"], omega.decode())

    def test_locations_preserve_paths_and_numbers_in_the_reason(self):
        reason = "missing types.omg::Ticket (ID 1:2:3)"
        for line, source in [
            (rf"error: C:\samples\linear\main.omg:2:3: {reason}", False),
            (f"error: root: with spaces/main.omg:2:3: {reason}", False),
            (f"error: check root with spaces/main.omg: {reason}", True),
            (rf"error: check C:\root with spaces\main.omg: {reason}", True),
            (f"error: check file:{reason}", True),
            (f"error: check root with spaces/main.omg (err=11, stage=check, pos=8): {reason}", True),
        ]:
            with self.subTest(line=line):
                self.assertEqual(spec_parity.rejection_reasons(line, source_compiler=source), reason)
        diagnostic = f"error: {reason}\n    in package `linear`, main.omg:2:3\n    at file.omg:2:3"
        self.assertEqual(spec_parity.rejection_reasons(diagnostic, source_compiler=False), f"error: {reason}")


if __name__ == "__main__":
    unittest.main()
