import subprocess
import unittest

from byte_observation import SCALAR_ARGUMENT_LIMIT, byte_call_outcome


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

    def test_scalar_checker_limitation_is_distinct_from_a_refusal(self):
        message = "error: " + SCALAR_ARGUMENT_LIMIT + " while reading the body of `main`"
        for stderr, stdout, reason, expected in [
            (message, "", SCALAR_ARGUMENT_LIMIT, "checker limitation"),
            (message, "", "this call has no visible declaration", None),
            (message, "error: compiler defect: invalid term", SCALAR_ARGUMENT_LIMIT, None),
            (message + "\nerror: unexpected token", "", SCALAR_ARGUMENT_LIMIT, None),
            ("error: not supported yet: another construct", "", SCALAR_ARGUMENT_LIMIT, None),
        ]:
            with self.subTest(stderr=stderr, stdout=stdout, reason=reason):
                result = subprocess.CompletedProcess([], 1, stdout=stdout, stderr=stderr)
                self.assertEqual(byte_call_outcome(result, reason, 165), expected)
