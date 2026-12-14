from contextlib import redirect_stdout
import io
import json
import sys
import tempfile
import unittest
from dataclasses import replace
from pathlib import Path, PureWindowsPath
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import spec_parity


class CompilerConstructionTests(unittest.TestCase):
    def test_build_and_sample_timeouts_are_independent(self):
        project = spec_parity.load_sample_project(
            spec_parity.REPO / "samples/spec/language/generic_callback_termination/valid", spec_parity.REPO
        )
        with tempfile.TemporaryDirectory() as tmp:
            rust = Path(tmp) / "rust"
            rust.touch()
            for options, build_limit in [([], None), (["--build-timeout", "301"], 301)]:
                calls = []

                def run(argv, cwd, timeout, env):
                    calls.append((argv[1], timeout))
                    if argv[1] == "build":
                        built = Path(argv[argv.index("--build-dir") + 1]) / "omega"
                        built.touch()
                        return 0, f"published native output to {built}\n".encode(), b"", False
                    return 0, b"", b"", False

                argv = [
                    "spec_parity.py", str(rust), "--build-omega", "--mode", "check",
                    "--jobs", "1", "--timeout", "7", *options,
                ]
                with (
                    self.subTest(options=options),
                    patch.object(sys, "argv", argv),
                    patch.object(spec_parity, "discover_spec_samples", return_value=([project], 0)),
                    patch.object(spec_parity, "run_cmd", side_effect=run),
                    redirect_stdout(io.StringIO()),
                ):
                    self.assertEqual(spec_parity.main(), 0)
                self.assertEqual(calls, [("build", build_limit), ("--check", 7), ("--check", 7)])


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
                self.assertIn("linear", row["omega"]["oracle_mismatch"])
                self.assertEqual(row["rust"]["first_diagnostic"], rust.decode())
                self.assertEqual(row["omega"]["first_diagnostic"], omega.decode())

    def test_native_pin_requires_a_compiler_verdict(self):
        project = spec_parity.load_sample_project(
            spec_parity.REPO / "samples/spec/build/progress_provider", spec_parity.REPO
        )
        pin, = project.native_rejection
        verdict = f"error: {pin}"
        for code, diagnostic, expected in [
            (1, verdict, "native-rejected"),
            (3, verdict, "fail"),
            (1, f"{verdict}\nerror: internal compiler error: checker failed", "fail"),
            (1, f"error: compiler defect: {pin}", "fail"),
            (1, f"error: unrelated\n    at {pin}.omg:1:1", "fail"),
            (1, f"error: {pin} for symbol `compiler defect:`", "native-rejected"),
        ]:
            outputs = [(0, b"", b"", False), (code, b"", diagnostic.encode(), False)]
            with self.subTest(code=code, diagnostic=diagnostic), patch.object(
                spec_parity, "run_cmd", side_effect=outputs
            ):
                row = spec_parity.evaluate_sample(
                    project, Path("rust"), None, "linux_x86_64", "full", False, 60, rust_only=True
                )
                self.assertEqual(row["rust"]["status"], expected)

    def test_native_compilers_are_judged_on_their_own_diagnostics(self):
        project = spec_parity.load_sample_project(
            spec_parity.REPO / "samples/spec/build/progress_provider", spec_parity.REPO
        )
        pin, = project.native_rejection
        project = replace(project, rel_path=f"samples/{pin}: directory/provider")
        product = f"{project.rel_path}/{project.product_entry_name}"
        checked = (0, b"", b"", False)
        rows = []
        for rust_message, omega_message, rust_status, omega_status, parity_status in [
            (pin, pin, "native-rejected", "native_reject_exact", "agree"),
            (pin, "different error", "native-rejected", "native_reject_semantic", "reject_semantic"),
            ("different error", pin, "fail", "native_reject_exact", "rust_fail"),
            (pin, f"internal compiler error: {pin}", "native-rejected", "unjudged_refusal", "omega_fail"),
        ]:
            rust = f"error: {rust_message}".encode()
            omega = f"error: build {product} (err=11, stage=emit, pos=8): {omega_message}".encode()
            with self.subTest(rust=rust_message, omega=omega_message), patch.object(
                spec_parity, "run_cmd",
                side_effect=[checked, checked, (1, b"", rust, False), (1, b"", omega, False)],
            ):
                row = spec_parity.evaluate_sample(
                    project, Path("rust"), Path("omega"), "linux_x86_64", "full", False, 60
                )
                self.assertEqual(row["rust"]["status"], rust_status)
                self.assertEqual(row["omega"]["status"], omega_status)
                self.assertEqual(row["parity_status"], parity_status)
                if omega_status == "native_reject_semantic":
                    self.assertIn(pin, row["omega"]["oracle_mismatch"])
                rows.append(row)

        report = spec_parity.build_report(rows, 0, "linux_x86_64", "full", Path("rust"), Path("omega"), [])
        self.assertEqual(report["summary"]["executed"], 4)
        self.assertEqual(report["summary"]["parity_agree"], 2)
        self.assertEqual(report["summary"]["oracle_agree"], 1)
        self.assertEqual(report["summary"]["by_category"][project.category]["oracle_agree"], 1)

    def test_check_agreement_and_runtime_without_oracle_have_distinct_counts(self):
        project = spec_parity.load_sample_project(
            spec_parity.REPO / "samples/spec/language/generic_callback_termination/valid", spec_parity.REPO
        )
        rust, omega = Path("rust"), Path("omega")
        with patch.object(spec_parity, "run_cmd", return_value=(0, b"", b"", False)):
            checked = spec_parity.evaluate_sample(project, rust, omega, "linux_x86_64", "check", False, 60)
        summary = spec_parity.build_report([checked], 0, "linux_x86_64", "check", rust, omega, [])["summary"]
        self.assertEqual((summary["parity_agree"], summary["oracle_agree"]), (1, 1))

        checked["rust"]["status"] = checked["omega"]["status"] = "no-oracle"
        unchecked = spec_parity.finalize_positive_verdict(checked)
        summary = spec_parity.build_report([unchecked], 0, "linux_x86_64", "full", rust, omega, [])["summary"]
        self.assertEqual((summary["parity_agree"], summary["oracle_agree"]), (1, 0))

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

    def test_site_and_reason_must_belong_to_the_same_error(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            sample = root / "placed" / "invalid"
            sample.mkdir(parents=True)
            (sample / "main.omg").touch()
            (sample / "sample.json").write_text(json.dumps({
                "rejection_contains": ["transferred"],
                "rejection_at": {"file": "main.omg", "line": 34, "column": 28},
            }))
            project = spec_parity.load_sample_project(sample, root)
            site = f"{sample / 'main.omg'}:34:28"
            for diagnostic in [
                f"error: {site}: transferred",
                f"error: transferred\n  in package `placed`, {site}",
                "error: transferred\n  at placed/invalid/main.omg:34:28",
            ]:
                with self.subTest(diagnostic=diagnostic):
                    self.assertIsNone(spec_parity.judge_rejection(project, diagnostic))
            for diagnostic in [
                f"error: transferred\n  at {site}1",
                f"error: transferred\n  at {site}1\nerror: unrelated\n  at {site}",
                f"error: unrelated\n  at {site}\nwarning: transferred",
                f"error: transferred\nnote: first use\n  at {site}",
                "error: transferred\n  in package `other`, main.omg:34:28",
            ]:
                with self.subTest(diagnostic=diagnostic):
                    self.assertIn("main.omg:34:28", spec_parity.judge_rejection(project, diagnostic))
            # The source compiler echoes the entry and reports an offset. That
            # record does not identify a line and column in the imported file.
            entry = "placed/invalid/build.omg"
            diagnostics = f"error: check {entry} (err=11, stage=check, pos=34): transferred"
            self.assertIn("main.omg:34:28", spec_parity.judge_rejection(project, diagnostics, source_entry=entry))

    def test_windows_diagnostic_uses_the_printed_drive_or_share(self):
        site = spec_parity.RejectionSite(Path("main.omg"), 34, 28)
        for root, rendered in [
            ("//?/C:/work/sample", "C:/work/sample/main.omg"),
            ("//?/UNC/server/share/sample", "//server/share/sample/main.omg"),
            ("//server/share/sample", "//server/share/sample/main.omg"),
        ]:
            with self.subTest(root=root):
                self.assertEqual(site.diagnostic_file(PureWindowsPath(root)), PureWindowsPath(rendered))

    def test_invalid_position_cannot_silently_disable_the_check(self):
        valid = {"file": "main.omg", "line": 34, "column": 28}
        for site in [None, {**valid, "line": 0}, {**valid, "column": True},
                     {**valid, "file": "../main.omg"}, {**valid, "offset": 34}]:
            with self.subTest(site=site), self.assertRaisesRegex(ValueError, "rejection_at"):
                spec_parity.RejectionSite.from_manifest({"rejection_at": site}, Path("sample.json"))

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
