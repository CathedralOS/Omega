import tempfile
import unittest
from dataclasses import replace
from pathlib import Path
from unittest.mock import patch

import spec_parity


class RejectionReasonTests(unittest.TestCase):
    def test_path_only_matches_do_not_earn_agreement(self):
        rust = b"error: /samples/linear/main.omg:3:39: expected expression"
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            sample = root / "invalid"
            sample.mkdir()
            (sample / "main.omg").touch()
            (sample / "sample.json").write_text('{"rejection_contains":["linear"]}')
            project = spec_parity.load_sample_project(sample, root)

        # Replay the same POSIX path on every test host.
        project = replace(project, rel_path="samples/a directory: linear/invalid")
        path = f"{project.rel_path}/main.omg"
        for info in ["", " (err=11, stage=check, pos=80)"]:
            omega = f"error: check {path}{info}: expected expression".encode()
            outputs = [(1, b"", rust, False), (1, b"", omega, False)]
            with self.subTest(info=info), patch.object(spec_parity, "run_cmd", side_effect=outputs):
                row = spec_parity.evaluate_sample(
                    project, Path("rust"), Path("omega"), "linux_x86_64", "check", False, 60
                )
                self.assertEqual(row["rust"]["status"], "fail")
                self.assertEqual(row["omega"]["status"], "reject_semantic")
                self.assertEqual(row["omega"]["detail"], "expected expression")
                self.assertEqual(row["rust"]["first_diagnostic"], rust.decode())
                self.assertEqual(row["omega"]["first_diagnostic"], omega.decode())

    def test_echoed_path_cannot_supply_a_stage_record(self):
        path = "samples/a.omg (err=99, stage=load, pos=1): old/main.omg"
        for suffix, expected in [
            (": expected expression", ("check", None, "expected expression")),
            (" (err=11, stage=check, pos=80): missing type", ("check", 11, "missing type")),
        ]:
            line = f"error: check {path}{suffix}"
            with self.subTest(suffix=suffix):
                self.assertEqual(spec_parity.parse_source_diagnostic(line, 1, False, entry=path), expected)
                self.assertTrue(spec_parity.has_recognized_source_diagnostic(line, entry=path))
                self.assertEqual(spec_parity.rejection_reasons(line, source_entry=path), expected[2])

    def test_locations_preserve_paths_and_numbers_in_the_reason(self):
        reason = "missing types.omg::Ticket (ID 1:2:3)"
        for line, entry in [
            (rf"error: C:\samples\linear\main.omg:2:3: {reason}", None),
            (f"error: root: with spaces/main.omg:2:3: {reason}", None),
            (f"error: check root with spaces/main.omg: {reason}", "root with spaces/main.omg"),
            (rf"error: check C:\root with spaces\main.omg: {reason}", r"C:\root with spaces\main.omg"),
            (f"error: check file:{reason}", "file"),
            (f"error: check root with spaces/main.omg (err=11, stage=check, pos=8): {reason}", "root with spaces/main.omg"),
        ]:
            with self.subTest(line=line):
                self.assertEqual(spec_parity.rejection_reasons(line, source_entry=entry), reason)
        diagnostic = f"error: {reason}\n    in package `linear`, main.omg:2:3\n    at file.omg:2:3"
        self.assertEqual(spec_parity.rejection_reasons(diagnostic), f"error: {reason}")


if __name__ == "__main__":
    unittest.main()
