import subprocess
import unittest

from byte_observation import refused_at_byte_call


class ByteCallRejectionTests(unittest.TestCase):
    def test_only_the_expected_source_rejection_earns_credit(self):
        reason = "unknown member `bogus`"
        source = "error: check main.omg (err=142, stage=lower, pos=94): could not lower the call"
        rust = f"error: main.omg:2:61: {reason}"
        for code, stderr, expected in [
            (1, rust, True),
            (1, source, True),
            (0, rust, False),
            (3, source, False),
            (-6, rust, False),
            (1, "error: expected a semicolon", False),
            (1, f"error: expected a semicolon\n{rust}", False),
            (1, source.replace("err=142", "err=165"), False),
            (1, source.replace("stage=lower", "stage=parse"), False),
            (1, f"{rust}\nerror: compiler defect: invalid term", False),
            (1, f"error: /tmp/{reason}/main.omg:2:61: expected a semicolon", False),
        ]:
            with self.subTest(code=code, stderr=stderr):
                result = subprocess.CompletedProcess([], code, stdout="", stderr=stderr)
                self.assertEqual(refused_at_byte_call(result, reason, 142), expected)
