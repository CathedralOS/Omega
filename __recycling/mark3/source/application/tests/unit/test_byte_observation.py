import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from byte_observation import SCALAR_ARGUMENT_LIMIT, byte_call_outcome, check_flipped_witness, run_native


class ByteCallRejectionTests(unittest.TestCase):
    def test_only_the_expected_source_rejection_earns_credit(self):
        reason = "this call has no visible declaration in its source scope"
        source = "error: check main.omg (err=142, stage=lower, pos=94): could not lower the call"
        rust = f"error: main.omg:2:61: {reason}"
        for code, stderr, expected in [
            (1, rust, "refused"),
            (1, source, "refused"),
            (0, rust, None),
            (3, source, None),
            (-6, rust, None),
            (1, "error: expected a semicolon", None),
            (1, f"error: expected a semicolon\n{rust}", None),
            (1, source.replace("err=142", "err=165"), None),
            (1, source.replace("stage=lower", "stage=parse"), None),
            (1, source.replace("main.omg", "other.omg"), None),
            (1, source.replace("check ", "build "), None),
            (1, f"{rust}\nerror: compiler defect: invalid term", None),
            (1, f"error: /tmp/{reason}/main.omg:2:61: expected a semicolon", None),
        ]:
            with self.subTest(code=code, stderr=stderr):
                result = subprocess.CompletedProcess([], code, stdout="", stderr=stderr)
                self.assertEqual(byte_call_outcome(result, reason, 142), expected)

    def test_scalar_borrow_rule_and_older_checker_limitation(self):
        reason = "argument for a borrowed formal that is not a borrow"
        current = "error: main.omg:2:70: " + reason
        older = "error: " + SCALAR_ARGUMENT_LIMIT + " while reading the body of `main`"
        for stderr, stdout, expected_reason, expected in [
            (current, "", reason, "refused"),
            (older, "", reason, "checker limitation"),
            (older, "", "this call has no visible declaration", None),
            (current, "error: compiler defect: invalid term", reason, None),
            (older, "error: compiler defect: invalid term", reason, None),
            (older + "\nerror: unexpected token", "", reason, None),
            ("error: not supported yet: another construct", "", reason, None),
        ]:
            with self.subTest(stderr=stderr, stdout=stdout, reason=expected_reason):
                result = subprocess.CompletedProcess([], 1, stdout=stdout, stderr=stderr)
                self.assertEqual(byte_call_outcome(result, expected_reason, 165), expected)

class ByteWitnessTrapTests(unittest.TestCase):
    def test_requires_a_fresh_trap_record_and_an_omega_execution_fault(self):
        trap = "psi\tcrash\tTrap\n"
        fault = "error: run build.omg: psi interpreter faulted"
        for rust_exit, record, omega_exit, diagnostic, passes in [
            (0, trap, 1, fault, True),
            (200, None, 1, fault, False),
            (0, None, 1, fault, False),
            (0, "psi\treturn\n", 1, fault, False),
            (0, "psi\tcrash\tAbort\n", 1, fault, False),
            (0, trap, 0, fault, False),
            (0, trap, 1, "error: run build.omg: psi work budget exhausted", False),
            (0, trap, 1, fault + "\nerror: compiler defect: invalid term", False),
        ]:
            with self.subTest(record=record, rust=rust_exit, omega=omega_exit, diagnostic=diagnostic):
                def execute(args, **kwargs):
                    if args[0] == "rust":
                        outputs = Path(args[args.index("--outputs") + 1])
                        self.assertFalse(outputs.exists())
                        if record is not None:
                            outputs.mkdir()
                            (outputs / "termination.tsv").write_text(record)
                        return subprocess.CompletedProcess(args, rust_exit, "", "")
                    return subprocess.CompletedProcess(args, omega_exit, "", diagnostic)

                with tempfile.TemporaryDirectory() as tmp, patch("byte_observation.subprocess.run", execute):
                    if passes:
                        check_flipped_witness("rust", "omega", Path(tmp))
                    else:
                        with self.assertRaises(AssertionError):
                            check_flipped_witness("rust", "omega", Path(tmp))


class ByteWitnessNativeTests(unittest.TestCase):
    def test_each_compiler_must_publish_its_own_executable(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            first = root / "rust" / "omega"
            second = root / "selfhost" / "omega"
            launched = []
            filename = "witness.exe" if os.name == "nt" else "witness"

            def execute(args, **kwargs):
                if len(args) > 1:
                    if args[0] == str(first):
                        output = Path(args[args.index("--build-dir") + 1]) / filename
                        output.touch()
                        output.chmod(0o755)
                else:
                    launched.append(Path(args[0]))
                return subprocess.CompletedProcess(args, 0, "", "")

            with patch("byte_observation.subprocess.run", execute):
                run_native(first, root, "linux_x86_64")
                with self.assertRaisesRegex(AssertionError, "no executable produced"):
                    run_native(second, root, "linux_x86_64")
            self.assertEqual([path.name for path in launched], [filename])
