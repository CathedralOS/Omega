"""Check the native closure probe's packet, observation and reporting boundaries."""
from contextlib import redirect_stdout
import io
import re
from pathlib import Path
import struct
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from independent import closure_probe as probe


class ClosureProbeTests(unittest.TestCase):
    def test_source_text_packet_preserves_files_and_dependency(self):
        wire, count, locations = probe.packet(*probe.LADDER[0])
        self.assertEqual(count, 2)
        self.assertEqual(struct.unpack_from("<3I", wire, 8), (2, 1, 3))
        arena = wire[-struct.unpack_from("<I", wire, 32)[0]:]
        self.assertCountEqual([path for _, _, path in locations[1:]], [
            "source/foundation/source-text/float_literal.omg",
            "source/foundation/source-text/source_text.omg",
        ])
        for start, end, path in locations[1:]:
            self.assertEqual(arena[start:end], (probe.construct.ROOT / path).read_bytes())
        self.assertIn(b"|subject|::span_len(", arena)

    def test_standalone_request_packet_uses_the_sealed_request_and_product_codec(self):
        case = next(case for case in probe.LADDER if case[0] == "standalone_request")
        wire, count, locations = probe.packet(*case)
        self.assertEqual(count, 3)
        arena = wire[-struct.unpack_from("<I", wire, 32)[0]:]
        (start, end, _), (unit_start, unit_end, path) = locations[:2]
        core_path = "source/library/core/cryptography/blake3.omg"
        [(core_start, core_end)] = [(a, b) for a, b, origin in locations if origin == core_path]
        self.assertEqual(arena[core_start:core_end], (probe.construct.ROOT / core_path).read_bytes())
        self.assertEqual(path, "source/subsystems/compiler/facade/standalone_request/standalone_request.omg")
        self.assertEqual(arena[unit_start:unit_end], (probe.construct.ROOT / path).read_bytes())
        driver = arena[start:end]
        request = (probe.construct.ROOT / "tests/bootstrap/interpreted/omega-request/request.bin").read_bytes()
        initializer = driver.split(b" = [", 1)[1].split(b"]", 1)[0]
        self.assertEqual(bytes(int(n) for n in re.findall(rb"(\d+)u8", initializer)), request)
        self.assertEqual(driver.count(b"|subject|::check_ocreq_structure("), 2)
        self.assertIn(b"|subject|::encode_ocout_frame(", driver)
        self.assertEqual(driver.count(b"|subject|::check_commitment("), 2)
        self.assertIn(f"request[{len(request) - 1}] = {request[-1] ^ 1}u8;".encode(), driver)
        self.assertIn(f"offset == {len(request) - 1}u64".encode(), driver)

    def test_backend_packet_includes_implicit_core_and_transitive_sources(self):
        case = next(case for case in probe.LADDER if case[0] == "backend_isa_alpha")
        wire, _, locations = probe.packet(*case)
        arena = wire[-struct.unpack_from("<I", wire, 32)[0]:]
        start, end, _ = locations[0]
        self.assertIn(b"use {subject}/tape.omg as subject;", arena[start:end])
        self.assertIn(b"use {subject}/encoding.omg;", arena[start:end])
        paths = [path for _, _, path in locations]
        self.assertIn("source/library/core/cryptography/blake3.omg", paths)
        self.assertIn("source/foundation/wire/hashes/digest_encoder.omg", paths)
        self.assertEqual(len(paths), len(set(paths)))
        self.assertFalse(any(path.endswith(("/build.omg", "_test.omg")) for path in paths))

    def test_lowered_names_packet_includes_production_names_and_core(self):
        case = next(case for case in probe.LADDER if case[0] == "lowered_program_names")
        wire, _, locations = probe.packet(*case)
        arena = wire[-struct.unpack_from("<I", wire, 32)[0]:]
        for path in ("source/subsystems/compiler/source-to-psi/representations/lowered-program/values/names.omg",
                     "source/library/core/collections/byte_observation.omg"):
            [(start, end)] = [(a, b) for a, b, origin in locations if origin == path]
            self.assertEqual(arena[start:end], (probe.construct.ROOT / path).read_bytes())

    def test_wire_packet_reads_operation_evidence_across_the_package_boundary(self):
        case = next(case for case in probe.LADDER if case[0] == "psi_artifact_wire")
        wire, _, locations = probe.packet(*case)
        arena = wire[-struct.unpack_from("<I", wire, 32)[0]:]
        start, end, _ = locations[0]
        driver = arena[start:end]
        self.assertIn(b"use {subject}/verification/operation_evidence.omg as subject;", driver)
        self.assertIn(b"|subject|::observe_operation(@mutable sites, 64u64, 0u64)", driver)
        self.assertIn(b"|subject|::OperationWord = sites.dense_operations[1u64]", driver)
        for path in ("source/subsystems/compiler/psi/artifact/wire/verification/operation_evidence.omg",
                     "source/library/core/cryptography/blake3.omg"):
            [(start, end)] = [(a, b) for a, b, origin in locations if origin == path]
            self.assertEqual(arena[start:end], (probe.construct.ROOT / path).read_bytes())

    def test_source_to_psi_packet_calls_the_alpha_page_parser_with_core(self):
        case = next(case for case in probe.LADDER if case[0] == "compiler_source_to_psi")
        wire, _, locations = probe.packet(*case)
        arena = wire[-struct.unpack_from("<I", wire, 32)[0]:]
        start, end, _ = locations[0]
        driver = arena[start:end]
        self.assertIn(b"use {subject}/source-syntax/source_syntax.omg as subject;", driver)
        self.assertIn(b"main() -> u8 crashes? Trap", driver)
        self.assertIn(b"machine answer() -> u8 { 42u8 }", driver)
        self.assertIn(b"|subject|::parse_scalar_page(source, 0u32, 1u32, @mutable workspace)", driver)
        self.assertIn(b"parsed in |subject|::ParseResult::Complete", driver)
        parser = "source/subsystems/compiler/source-to-psi/source-syntax/source_syntax.omg"
        [(a, b)] = [(a, b) for a, b, origin in locations if origin == parser]
        self.assertEqual(arena[a:b], (probe.construct.ROOT / parser).read_bytes())
        paths = [path for _, _, path in locations]
        self.assertEqual(paths.count("source/library/core/collections/byte_observation.omg"), 1)
        self.assertFalse(any(path.endswith(("/build.omg", "_test.omg")) for path in paths))

    def test_only_a_nonempty_tape_reaches_alpha(self):
        with tempfile.TemporaryDirectory() as directory, patch.object(probe, "execute") as execute, \
                patch.object(probe, "run_alpha_tape") as alpha:
            for status, output in [(1, bytes(6)), (0, bytes(5)), (0, b"\x01"),
                                   (0, struct.pack("<Bi", 0, 3)), (0, struct.pack("<BiB", 0, 2, 1))]:
                execute.return_value = status, output
                result = probe.probe("constructor", b"wire", Path(directory), 5)
                self.assertNotEqual(result.compiler, "PASS")
                self.assertIsNone(result.offset)
            alpha.assert_not_called()
            execute.return_value = 0, bytes(5) + b"tape"
            for observation in [(42, b""), (1, b""), (42, b"noise")]:
                alpha.return_value = observation
                result = probe.probe("constructor", b"wire", Path(directory), 5)
                self.assertEqual(result.alpha == "PASS(42)", observation == (42, b""))
            self.assertEqual(alpha.call_args.args[0].read_bytes(), b"tape")
            alpha.side_effect = subprocess.TimeoutExpired("alpha", 5)
            self.assertEqual(probe.probe("constructor", b"wire", Path(directory), 5).alpha, "TIMEOUT")

    def test_histogram_counts_zero_and_repeated_offsets_only_on_refusal(self):
        case = probe.LADDER[0]
        _, _, locations = probe.packet(*case)
        start = next(start for start, _, path in locations
                     if path == "source/foundation/source-text/source_text.omg")
        replies = [(0, struct.pack("<BiI", 0, code, offset))
                   for code, offset in [(1, 0), (2, start), (3, start)]]
        replies.append((0, struct.pack("<Bi", 0, 3)))
        output = io.StringIO()
        with patch.object(probe, "execute", side_effect=replies), redirect_stdout(output):
            self.assertEqual(probe.report("constructor", [case] * 4, 5), 1)
        table = output.getvalue()
        self.assertEqual(table.count("source_text.omg:0"), 2)
        self.assertEqual(table.split("Count\n")[1].split(), ["0", "1", str(start), "2"])
