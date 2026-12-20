"""Check mixed route handoffs and the distinction between observations and refusals."""
import argparse
import importlib.util
import json
import os
from hashlib import sha256
from itertools import product
from pathlib import Path
import struct
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

from compiled import add_invocation_budget, execute, omega_storage_program, reference
from independent.epsilon.composition import linked_program
from independent.epsilon.enum_test import byte_class_case, byte_class_wrong_base_case
from route import MODES, ROOT, Program, Route, check_observation, execute_route, observation_kind, prior_invocations


class FixedPointTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        path = ROOT / "tests/bootstrap/interpreted/omega-executable/gate.py"
        spec = importlib.util.spec_from_file_location("omega_executable_gate", path)
        cls.gate = importlib.util.module_from_spec(spec)
        with patch.object(sys, "path", sys.path.copy()):
            spec.loader.exec_module(cls.gate)

    @unittest.skipUnless(os.name == "posix", "requires the shell launcher")
    def test_shell_entry_identity_refuses_same_size_mutation(self):
        entries = ROOT / "tests/bootstrap/conformance/omega"
        command = ["sh", "-ec", """
            OMEGA_REPO_ROOT=$PWD
            . tools/bootstrap/paths.sh
            . tools/bootstrap/omega/compiler_env.sh
            OMEGA_PATH_OMEGA_EXECUTABLE_ENTRIES=$1
            require_omega_executable_entries_identity
        """, "check-entry"]

        def check(directory):
            return subprocess.run([*command, directory], cwd=ROOT, stdin=subprocess.DEVNULL,
                                  capture_output=True, timeout=30)

        original = check(entries)
        self.assertEqual(original.returncode, 0, original.stderr)
        with tempfile.TemporaryDirectory() as scratch:
            directory = Path(scratch)
            for name in ("main.epsilon", "matrix"):
                (directory / name).symlink_to(entries / name)
            entry = "main_ocreq.epsilon"
            data = (entries / entry).read_bytes()
            (directory / entry).write_bytes(bytes([data[0] ^ 1]) + data[1:])
            changed = check(directory)
            self.assertEqual(changed.returncode, 3, changed.stderr)
            self.assertIn(b"main_ocreq.epsilon SHA-256", changed.stderr)

    def test_fixed_point_evaluator_accounts_for_whole_customer_input(self):
        with patch.object(sys, "platform", "linux"), patch.object(self.gate.platform, "machine", return_value="x86_64"):
            self.assertEqual(self.gate.fixed_point_evaluator(128 << 20), "interpreted")
            self.assertEqual(self.gate.fixed_point_evaluator((128 << 20) + 1), "linux-live")
            self.assertEqual(self.gate.fixed_point_evaluator(192 << 20), "linux-live")
            with self.assertRaisesRegex(SystemExit, "192 MiB"):
                self.gate.fixed_point_evaluator((192 << 20) + 1)
        with patch.object(sys, "platform", "darwin"):
            self.assertEqual(self.gate.fixed_point_evaluator(128 << 20), "interpreted")
            with self.assertRaisesRegex(SystemExit, "Linux x86-64"):
                self.gate.fixed_point_evaluator((128 << 20) + 1)

    def test_deployment_preserves_customer_frame_and_requires_clean_execution(self):
        receipt = b"checked receipt"
        frame = struct.pack("<I", 3) + b"D!!" + b"sealed request"
        observation = b"guest observation"

        def stage(command, payload, limit, label, timed_out):
            self.assertEqual(limit, 45)
            if "--application" in command:
                self.assertEqual(command[command.index("--application") + 1].read_bytes(), receipt)
                self.assertIn("--full-input", command)
            if Path(command[0]).name == "deployed":
                self.assertEqual(payload, frame)
                return 0, observation, b""
            self.assertEqual(payload, b"")
            return 0, b"", b""

        with tempfile.TemporaryDirectory() as directory:
            with patch.object(self.gate, "run", side_effect=stage) as steps:
                self.assertEqual(self.gate.evaluate_deployment(directory, receipt, frame, 45), observation)
                self.assertEqual(steps.call_count, 4)
                self.assertIn("--live-pairs", steps.call_args_list[0].args[0])
            for bad in [(253, b"", b""), (0, observation, b"diagnostic")]:
                with patch.object(self.gate, "run", side_effect=[(0, b"", b"")] * 3 + [bad]):
                    with self.assertRaisesRegex(SystemExit, "Deployment evaluator failure"):
                        self.gate.evaluate_deployment(directory, receipt, frame, 45)
            with patch.object(self.gate, "run", return_value=(1, b"", b"error")) as failed:
                with self.assertRaisesRegex(SystemExit, "Cold Linux Gamma compiler failed"):
                    self.gate.evaluate_deployment(directory, receipt, frame, 45)
                self.assertEqual(failed.call_count, 1)
            self.assertEqual(list(Path(directory).iterdir()), [])

    @unittest.skipUnless(os.name == "posix", "requires process groups")
    def test_gate_timeout_reaps_compiled_producer_in_its_own_session(self):
        with tempfile.TemporaryDirectory() as directory:
            pid = Path(directory) / "producer.pid"
            producer = ("import os, sys, time; from pathlib import Path; "
                        "Path(sys.argv[1]).write_text(str(os.getpid())); time.sleep(15)")
            route = ("import sys; sys.path.insert(0, sys.argv[1]); from compiled import invoke; "
                     "invoke([sys.executable, '-c', sys.argv[2], sys.argv[3]], b'', None)")
            command = [sys.executable, "-c", route, ROOT / "tests/bootstrap", producer, pid]
            with self.assertRaisesRegex(SystemExit, "timed out.*no compiler judgment"):
                self.gate.run(command, b"", 2, "compiled route", "no compiler judgment")
            with self.assertRaises(ProcessLookupError):
                os.kill(int(pid.read_text()), 0)

    def test_compiled_route_binds_inputs_rungs_and_observation(self):
        customer, stdin, observation = b"compiler", b"request and core", b"observation"
        pins = {"delta.gamma": "delta_compiler.gamma", "support.bin": "support.bin",
                "epsilon.delta": "epsilon_compiler.delta"}

        packed = {"packed-delta.gamma": b"words", "packed-support.bin": b"decoder"}

        def stage(command, payload, limit, label, timed_out):
            self.assertEqual((payload, limit), (b"", 45))
            self.assertIn("--full-input", command)
            self.assertIn("--live-pairs", command)
            self.assertEqual(command[command.index("--source") + 1].read_bytes(), customer)
            self.assertEqual(command[command.index("--stdin") + 1].read_bytes(), stdin)
            result = command[2]
            result.mkdir()
            for name in pins:
                (result / name).write_bytes(name.encode())
            for name, data in packed.items():
                (result / name).write_bytes(data)
            (result / "guest.eeout").write_bytes(observation)
            (result / "result.json").write_text(json.dumps(report))
            return 0, b"", b""

        report = dict(result="observed", deployment_input_limit=192 << 20,
                      source_sha256=sha256(customer).hexdigest(), stdin_sha256=sha256(stdin).hexdigest(),
                      observation_sha256=sha256(observation).hexdigest())
        with tempfile.TemporaryDirectory() as scratch, patch.object(sys, "platform", "linux"), \
                patch.object(self.gate.platform, "machine", return_value="x86_64"), \
                patch.object(self.gate, "run", side_effect=stage) as invoke, \
                patch("independent.delta.delta_literal_compiler.select_source",
                      return_value=tuple(packed.values())) as select:
            directory = Path(scratch)
            for artifact, pin in pins.items():
                (directory / pin).write_bytes(artifact.encode())
            self.assertEqual(self.gate.compiled_observation(directory, customer, stdin, 45), observation)
            select.assert_called_once_with(b"delta.gamma", b"support.bin", compact_ropes=True)
            for name in packed:
                with self.subTest(name=name), patch.dict(packed, {name: b"changed"}):
                    with self.assertRaisesRegex(SystemExit, "deployment selection"):
                        self.gate.compiled_observation(directory, customer, stdin, 45)
            for field in report:
                with self.subTest(field=field), patch.dict(report, {field: None}):
                    with self.assertRaisesRegex(SystemExit, "requested deployment"):
                        self.gate.compiled_observation(directory, customer, stdin, 45)
            for artifact, pin in pins.items():
                (directory / pin).write_bytes(b"changed")
                with self.assertRaisesRegex(SystemExit, "diverged"):
                    self.gate.compiled_observation(directory, customer, stdin, 45)
                (directory / pin).write_bytes(artifact.encode())
            invoke.side_effect = [(253, b"", b""), (0, b"", b"error")]
            for _ in range(2):
                with self.assertRaisesRegex(SystemExit, "Compiled route failed"):
                    self.gate.compiled_observation(directory, customer, stdin, 45)
            self.assertEqual({p.name for p in directory.iterdir()}, set(pins.values()))

    def test_request_requires_exact_alpha_invocation_commitment_and_pin(self):
        request = self.gate.ocreq_request(b"source", b"main.omg")
        with tempfile.TemporaryDirectory() as scratch:
            path = Path(scratch) / "compiler.ocreq"
            path.write_bytes(request)
            self.assertEqual(self.gate.fixed_point_request(path, sha256(request).hexdigest()), request)
            with self.assertRaises(SystemExit):
                self.gate.fixed_point_request(path, "0" * 64)
            for malformed in (request[:15], request[:-1], request + b"extra", request.replace(b"source", b"change"),
                              request.replace(b"alpha_bootstrap", b"wrong_bootstrap")):
                path.write_bytes(malformed)
                with self.assertRaises(SystemExit):
                    self.gate.fixed_point_request(path, sha256(malformed).hexdigest())

    def test_implicit_core_binds_default_without_adding_an_unreachable_owner(self):
        from independent.construct import alpha_request
        packages = [('app', 'app', 0), ('toolchain', 'library/core', 1)]
        sources = [(0, 'main.omg', b'machine main()->u8{42}'), (1, 'types.omg', b'core types')]
        builds = [(1, 'defaults/build.omg', b'core default')]
        request = alpha_request(packages, [], sources, builds)
        # A single named owner using the default Build, then core and default pins.
        self.assertEqual(struct.unpack_from('<III', request, 16), (1, 1, 2))
        self.assertEqual(request[60:92], sha256(b'core default').digest())
        self.assertNotIn(b'core types', request)
        self.assertNotIn(b'core default', request)
        changed = alpha_request(packages, [], [sources[0], (1, 'types.omg', b'changed')], builds)
        self.assertNotEqual(request[28:60], changed[28:60])
        self.assertEqual(request[60:92], changed[60:92])
        explicit = alpha_request(packages, [(0, 1, 'lib')], sources, builds)
        self.assertEqual(struct.unpack_from('<I', explicit, 16), (2,))
        self.assertIn(b'core types', explicit)
        self.assertIn(b'core default', explicit)

    def test_deployment_core_matches_capture_without_taking_input_from_it(self):
        from independent.construct import alpha_request
        entry = (ROOT / "tests/bootstrap/conformance/omega/main_ocreq.epsilon").read_bytes()
        packages = [("app", "app", 0), ("toolchain", "source/library/core", 1)]
        sources = [(0, "main.omg", b"application"), (1, "nested/types.omg", b"types")]
        builds = [(1, "defaults/build.omg", b"default")]
        request = alpha_request(packages, [], sources, builds)
        with tempfile.TemporaryDirectory() as scratch:
            root = Path(scratch)
            core = root / "source/library/core"
            (core / "defaults").mkdir(parents=True)
            (core.parent / "packages.tsv").write_bytes(b"")
            (core / "nested").mkdir()
            (core / "nested/types.omg").write_bytes(b"types")
            (core / "nested/README.md").write_bytes(b"outside the core source projection")
            with self.assertRaisesRegex(SystemExit, "defaults/build.omg"):
                self.gate.core_deployment(entry, root)
            (core / "defaults/build.omg").write_bytes(b"default")
            driver, image = self.gate.core_deployment(entry, root)
            from independent.services.process_domain import epsilon_literal
            pin = struct.pack("<I", len(image)) + self.gate.blake3_digest(image)
            self.assertEqual(len(pin), 36)
            self.assertIn(b"self.run(self.console.remaining_input, " + epsilon_literal(pin) + b', "");', driver)
            self.assertNotIn(epsilon_literal(image), driver)
            self.assertEqual(image[:64], request[28:92])
            self.assertNotIn(b"application", image)
            self.assertNotIn(b"outside the core", image)
            self.assertNotIn(image, request)
            name = b"omega_language_core"
            self.assertEqual(struct.unpack_from("<I", image, 64), (len(name),))
            self.assertEqual(image[68:68 + len(name)], name)
            self.assertEqual(struct.unpack_from("<II", image, 68 + len(name)), (1, 4))
            (core / "nested/types.omg").write_bytes(b"other")
            changed_driver, changed_image = self.gate.core_deployment(entry, root)
            self.assertNotEqual(driver, changed_driver)
            self.assertNotEqual(image[:32], changed_image[:32])
            self.assertEqual(image[32:64], changed_image[32:64])
            with self.assertRaisesRegex(SystemExit, "hook"):
                self.gate.core_deployment(driver, root)
            (core / "build.omg").write_bytes(b"local")
            with self.assertRaisesRegex(SystemExit, "local Build"):
                self.gate.core_deployment(entry, root)

    def test_deployment_catalog_matches_complete_captured_supplier_rows(self):
        from independent import construct
        from independent.services.process_domain import epsilon_literal
        entry = (ROOT / "tests/bootstrap/conformance/omega/main_ocreq.epsilon").read_bytes()
        with tempfile.TemporaryDirectory() as scratch:
            root = Path(scratch)
            library = root / "source/library"
            for path, contents in {
                "core/defaults/build.omg": b"default",
                "packages.tsv": b"system\tlib\nhardware\thw\n",
                "lib/build.omg": b"local",
                "lib/src/file.omg": b"types",
                "lib/data": b'non-source\x00"\\',
                "hw/device.omg": b"device",
            }.items():
                file = library / path
                file.parent.mkdir(parents=True, exist_ok=True)
                file.write_bytes(contents)
            (library / "lib/data").chmod(0o755)
            packages = [("app", "app", 0), ("system", "source/library/lib", 2),
                        ("core", "source/library/core", 1), ("hardware", "source/library/hw", 3)]
            edges = [(0, 3, "hardware"), (0, 1, "system")]
            request, _ = construct.alpha_capture(
                packages, edges, [(0, "main.omg", b"application")],
                [(0, "build.omg", b"root"), (2, "defaults/build.omg", b"default")],
                [], construct.installed_library(root, None))

            # Read each complete row from the capture. Key order need not
            # match catalog order. Only hardware uses the default Build.
            driver, image = self.gate.core_deployment(entry, root)
            starts = {}
            for name, build in ((b"app", 1), (b"system", 1), (b"hardware", 2)):
                header = struct.pack("<II", 1, build) + image[:32 * build]
                starts[name] = request.index(header + struct.pack("<I", len(name)) + name)
            subject_end = 16 + struct.unpack_from("<I", request, 8)[0]
            last = subject_end - 8 - 4 - sum(16 + len(alias) for _, _, alias in edges)
            offsets = sorted(starts.values()) + [last]
            catalog = b""
            for name in (b"system", b"hardware"):
                start = starts[name]
                row = request[start:offsets[offsets.index(start) + 1]]
                catalog += struct.pack("<I", len(row)) + self.gate.blake3_digest(row)
            self.assertEqual(len(catalog), 2 * 36)
            self.assertNotIn(b"non-source", driver)
            pin = struct.pack("<I", len(image)) + self.gate.blake3_digest(image)
            self.assertIn(b"self.run(self.console.remaining_input, " + epsilon_literal(pin)
                          + b", " + epsilon_literal(catalog) + b");", driver)
            self.assertNotIn(b"lib/data", image)

            # The same core must bind a different driver on changes to
            # executable flags, file bytes, or the wider library identity.
            data = library / "lib/data"
            changes = [lambda: data.write_bytes(b"changed"),
                       lambda: (library / "other").write_bytes(b"unselected")]
            if data.stat().st_mode & 0o111:
                changes.insert(0, lambda: data.chmod(0o644))
            for change in changes:
                change()
                updated, same_core = self.gate.core_deployment(entry, root)
                self.assertEqual(same_core, image)
                self.assertNotEqual(updated, driver)
                driver = updated
            for invalid in (b"system\t../lib\n", b"system\tlib\nother\tlib\n", b"system\tmissing\n"):
                (library / "packages.tsv").write_bytes(invalid)
                with self.subTest(invalid=invalid), self.assertRaises(ValueError):
                    self.gate.core_deployment(entry, root)

    def test_hosted_capture_contains_only_reachable_suppliers(self):
        from independent.construct import scoped_graph

        packages, product, build = scoped_graph()
        for name, path, role in packages:
            if role == 0:
                self.assertTrue((ROOT / path / 'build.omg').is_file(), name)
        suppliers = [[] for _ in packages]
        for owner, target, alias in product + build:
            self.assertEqual(alias, packages[target][0])
            suppliers[owner].append(target)
        reached = {0}
        pending = [0]
        while pending:
            for target in suppliers[pending.pop()]:
                if target not in reached:
                    reached.add(target)
                    pending.append(target)
        # The implicit core also binds the deployment's default Build.
        self.assertEqual([name for index, (name, _, role) in enumerate(packages)
                          if index not in reached and role != 1], [])

    def test_hosted_product_edges_follow_the_registering_build(self):
        from independent.construct import scoped_graph

        packages, product, _ = scoped_graph()
        edges = {(packages[owner][0], alias) for owner, _, alias in product}
        self.assertIn(('application_test_groups', 'psi_declaration_encoding'), edges)
        self.assertIn(('compiler_build_providers', 'omega_source_text'), edges)
        self.assertIn(('compiler_build_providers', 'backend_target'), edges)
        for supplier in ('build_provider_closure_recovery', 'build_providers_settled_roster'):
            self.assertIn(('compiler_build_providers', supplier), edges)
            self.assertNotIn(('compiler_project_build_driver', supplier), edges)
        lowering = 'prepared_typed_trees_to_lowered_program'
        self.assertIn((lowering, 'stage05_lowering_components'), edges)
        self.assertNotIn((lowering, 'stage05_lowering_body'), edges)

    def test_alpha_capture_crosses_both_old_limits_and_preserves_builds(self):
        from independent.construct import alpha_request
        packages = [('application', 'app', 0), ('core', 'library/core', 1)]
        sources = [(0, f'src/file{index}.omg', bytes([index]) * 2048) for index in range(65)]
        builds = [(0, 'build.omg', b'authored Build'), (1, 'defaults/build.omg', b'core default')]
        request = alpha_request(packages, [(0, 1, 'core')], sources, builds)
        self.assertGreater(len(request), 131072)
        self.assertIn(b'authored Build', request)
        self.assertIn(b'src/file64.omg', request)
        self.assertEqual(request, alpha_request(packages, [(0, 1, 'core')], sources[::-1], builds))
        with tempfile.TemporaryDirectory() as scratch:
            path = Path(scratch) / 'capture.ocreq'
            path.write_bytes(request)
            self.assertEqual(self.gate.fixed_point_request(path, sha256(request).hexdigest()), request)
            for invalid in (request[:-1], request[:65536], request + b'!'):
                path.write_bytes(invalid)
                with self.assertRaisesRegex(SystemExit, 'Truncated|trailing'):
                    self.gate.fixed_point_request(path, sha256(invalid).hexdigest())
        with self.assertRaisesRegex(ValueError, 'duplicate'):
            alpha_request(packages, [], sources + sources[:1], builds)

    def test_oversized_sections_fail_before_body_read(self):
        with tempfile.TemporaryDirectory() as scratch:
            path = Path(scratch) / 'oversized.ocreq'
            for sizes in ((201326593, 0), (0, 1048577), (0xffffffff, 0xffffffff)):
                header = b'OCREQ\x01\x00\x00' + struct.pack('<II', *sizes)
                path.write_bytes(header)
                with self.assertRaisesRegex(SystemExit, 'capacity'):
                    self.gate.fixed_point_request(path, sha256(header).hexdigest())

    @patch.dict(os.environ, ALPHA_SEED="seed", ALPHA_SEED_SHA256="a" * 64)
    def test_fixed_point_executes_each_generation_and_publishes_together(self):
        with tempfile.TemporaryDirectory() as scratch:
            directory = Path(scratch)
            bundle = directory / "fixed-point"
            invocations = []

            def execute_generation(command, payload, limit, label, timeout_message):
                self.assertFalse(bundle.exists())
                tape = (Path(command[-1]) / "program.tape").read_bytes()
                invocations.append((tape, payload, limit))
                return 0, b"omega", b""

            with patch.object(self.gate, "run", side_effect=execute_generation):
                self.gate.verify_fixed_point(directory, b"request", b"omega0", b"customer", 20, core=b"core")
                with self.assertRaises(SystemExit):
                    self.gate.verify_fixed_point(directory, b"other", b"other", b"customer", 20)
            self.assertEqual(invocations, [(b"omega0", b"request", 20), (b"omega", b"request", 20)])
            manifest = json.loads((bundle / "manifest.json").read_text())
            self.assertEqual(manifest["alpha_seed_sha256"], "a" * 64)
            self.assertEqual(manifest["core_image"], {"bytes": 4, "sha256": sha256(b"core").hexdigest()})
            for name, data in (("omega0_compiler_bytecode.tape", b"omega0"),
                               ("omega_compiler_bytecode.tape", b"omega"), ("compiler.ocreq", b"request")):
                self.assertEqual((bundle / name).read_bytes(), data)
                self.assertEqual(manifest["artifacts"][name], {"bytes": len(data), "sha256": sha256(data).hexdigest()})
            self.assertEqual(manifest["omega_rebuild"], manifest["artifacts"]["omega_compiler_bytecode.tape"])

    def test_refusal_is_never_executed_as_the_first_compiler(self):
        with tempfile.TemporaryDirectory() as scratch, patch.object(self.gate, "run") as execute:
            for tape in (b"", b"\xffOCOUT\x01\x00"):
                with self.assertRaises(SystemExit):
                    self.gate.verify_fixed_point(Path(scratch), b"request", tape, b"customer", 20)
            execute.assert_not_called()

    def test_failed_generation_or_difference_publishes_nothing(self):
        success = (0, b"omega", b"")
        failures = [(1, b"omega", b""), (0, b"", b""), (0, b"omega", b"error"),
                    (0, b"\xffOCOUT", b""), SystemExit("timeout")]
        for results in ([[failure] for failure in failures] +
                        [[success, failure] for failure in failures + [(0, b"different", b"")]]):
            with self.subTest(results=results), tempfile.TemporaryDirectory() as scratch:
                directory = Path(scratch)
                with patch.object(self.gate, "run", side_effect=results), self.assertRaises(SystemExit):
                    self.gate.verify_fixed_point(directory, b"request", b"omega0", b"customer", 20, core=b"core")
                self.assertEqual(list(directory.iterdir()), [])


class RouteTests(unittest.TestCase):
    def test_compiled_controls_assemble_with_their_inputs(self):
        from independent.epsilon.composition import compiler_source, program_source
        from independent.epsilon.lexer_scan_test import public_scan_case

        compiler = compiler_source()
        self.assertTrue(compiler)
        for runtime in ("pure", "storage"):
            with self.subTest(runtime=runtime):
                self.assertIn(b"test_module", program_source(b"test_module", runtime=runtime))
        self.assertTrue(public_scan_case(ROOT))
        storage = omega_storage_program()
        self.assertIn(b"data SourceSet", storage)
        self.assertIn(b"data ConstructionInput", storage)
        self.assertIn(b"machine indexed_record_fields(", storage)

    def test_matrix_invocation_budget_is_opt_in(self):
        parser = argparse.ArgumentParser(exit_on_error=False)
        add_invocation_budget(parser)
        self.assertIsNone(parser.parse_args([]).seconds)
        self.assertEqual(parser.parse_args(["--seconds", "12"]).seconds, 12)
        for value in ("0", "-1", "invalid"):
            with self.subTest(value=value), self.assertRaises(argparse.ArgumentError):
                parser.parse_args(["--seconds", value])

    def test_shared_guest_and_reference_pass_the_selected_budget_to_the_process(self):
        finished = subprocess.CompletedProcess(["evaluator"], 0, b"*", b"")
        with patch("compiled.subprocess.run", return_value=finished) as run:
            for observe in (execute, reference):
                self.assertEqual(observe("evaluator", b"source"), (0, b"*"))
                self.assertIsNone(run.call_args.kwargs["timeout"])
                self.assertEqual(observe("evaluator", b"source", timeout=12), (0, b"*"))
                self.assertEqual(run.call_args.kwargs["timeout"], 12)

    def test_matrix_reuses_only_identical_producer_invocations_and_runs_each_guest(self):
        with tempfile.TemporaryDirectory() as temp, patch("route.invoke", return_value=b"output") as invoke:
            root = Path(temp)
            shared = {}

            def cell(name, image, source=b"compiler", payload=b"input", guest=False):
                work = root / name
                work.mkdir()
                executable, subject = work / "host", work / "source"
                executable.write_bytes(image)
                subject.write_bytes(source)
                route = Route(argparse.Namespace(seconds=1), work, shared)
                route.run("result", "run", Program(executable).bind(subject), lambda: payload, terminal=guest)
                route.steps[0][1]()
                return route.artifacts["result"]

            original = cell("one", b"host")
            copy = cell("two", b"host")
            self.assertEqual(copy["reused_from"], "one/result")
            for field in ("sha256", "bytes", "producer_sha256", "request_sha256"):
                self.assertEqual(copy[field], original[field])
            cell("other-host", b"other")
            cell("other-source", b"host", source=b"compile", payload=b"rinput")
            cell("other-input", b"host", payload=b"input2")
            for name in ("guest-one", "guest-two"):
                self.assertNotIn("reused_from", cell(name, b"host", guest=True))
            self.assertEqual(invoke.call_count, 6)
            (root / "one/result").write_bytes(b"damaged")
            with self.assertRaisesRegex(ValueError, "shared producer output changed"):
                cell("damaged", b"host")

    def test_interrupted_row_preserves_only_finished_intermediates_for_replay(self):
        args = argparse.Namespace(gamma="native", delta="native", epsilon="native",
                                  profile="conformance", seconds=None)
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            source = root / "old-matrix" / "native-native-native"
            r = Route(args, source)
            r.host = Program(Path(sys.executable))
            script = b'import sys; sys.stdout.buffer.write(b"stage\\n")'

            def check_start():
                checkpoint = json.loads((source / "result.json").read_text())
                self.assertEqual(checkpoint["stages"], [{"stage": "first", "completed": False}])
                self.assertEqual(prior_invocations([source.parent]), {})

            r.stage("first", check_start)
            r.run("module.out", "build", r.host, lambda: script)

            # A killed process cannot replace its last durable intermediate receipt.
            def interrupt():
                checkpoint = json.loads((source / "result.json").read_text())
                self.assertEqual(checkpoint["result"], "running")
                self.assertEqual(checkpoint["stages"][-1], {"stage": "interrupted", "completed": False})
                self.assertTrue(all(stage["completed"] for stage in checkpoint["stages"][:-1]))
                self.assertEqual(list(checkpoint["artifacts"]), ["module.out"])
                raise KeyboardInterrupt

            r.stage("interrupted", interrupt)
            with self.assertRaises(KeyboardInterrupt):
                execute_route(r, b"source", b"", None, verbose=False)

            cache = prior_invocations([source.parent])
            work = root / "other" / "fresh"
            work.mkdir(parents=True)
            replay = Route(args, work, cache)
            replay.run("module.out", "build", r.host, lambda: script)
            replay.run("guest.eeout", "run guest", r.host, lambda: script, terminal=True)
            with patch("route.invoke", return_value=b"fresh") as invoke:
                for _, action in replay.steps:
                    action()
                invoke.assert_called_once()
            self.assertEqual((work / "module.out").read_bytes(), b"stage\n")
            self.assertEqual((work / "guest.eeout").read_bytes(), b"fresh")
            self.assertEqual((work.parent / replay.artifacts["module.out"]["reused_from"]).resolve(),
                             (source / "module.out").resolve())
            # Historic receipts can contain terminal executions with exactly the same input.
            (work / "result.json").write_text(json.dumps({"artifacts": replay.artifacts}))
            self.assertEqual(prior_invocations([source, work]), cache)

    def test_omega_construction_requires_the_emitted_tape_to_exit_as_expected(self):
        # Call main, halt, then return the unsigned byte literal from main.
        def result(exit_code):
            main = bytes.fromhex("13 0b00000000000000 00 00 01 00")
            return bytes(5) + main + struct.pack("<Q", exit_code) + b"\x14"

        cases = (("named-42", None, result(42), True), ("named-wrong-exit", None, result(41), False),
                 ("no-tape", None, bytes(5), False), ("constructor-refused", None, bytes.fromhex("0002000000"), False),
                 ("custom-zero", 0, result(0), True), ("custom-255", 255, result(255), True),
                 ("custom-wrong-exit", 37, result(42), False))
        with tempfile.TemporaryDirectory() as temp:
            for name, requested_exit, output, matched in cases:
                with self.subTest(name=name):
                    work = Path(temp) / name
                    case = "omega-constructor" if requested_exit is None else None
                    args = argparse.Namespace(gamma="native", delta="native", epsilon="native",
                                              profile="construction", seconds=None, case=case,
                                              expect_omega_exit=requested_exit)
                    route = Route(args, work)
                    route.host = Program(Path(sys.executable))
                    route.file("guest.eeout", "Omega constructor output", lambda: output)
                    route.stage("check the emitted Omega program", route.check_omega_program)
                    status, report = execute_route(route, b"compiler", b"input", None, verbose=False)
                    expected = 42 if requested_exit is None else requested_exit
                    self.assertEqual(report["expected_omega_exit"], expected)
                    if matched:
                        self.assertEqual((status, report["result"]), (0, "matched"))
                        tape = output[5:]
                        self.assertEqual(report["artifacts"]["omega-program.tape"],
                                         {"bytes": len(tape), "sha256": sha256(tape).hexdigest(), "guest_exit": expected})
                    else:
                        self.assertEqual((status, report["result"]), (1, "failed"))
                        self.assertNotIn("omega-program.tape", report["artifacts"])

    def test_demanded_import_refusal_requires_the_exact_source_coordinate(self):
        from independent.cases.compiler_cases import fixture_rows

        suite = ROOT / "tests/fixtures/bootstrap/compiler_cases/import_demand"
        _, _, outcome, (status, offset) = next(row for row in fixture_rows(suite) if row[0] == "carrier-invalid")
        self.assertEqual(outcome, "refuse")
        expected = struct.pack("<BiI", 0, status, offset)
        args = argparse.Namespace(gamma="native", delta="native", epsilon="native",
                                  profile="construction", seconds=10)
        with tempfile.TemporaryDirectory() as temp:
            route = Route(args, Path(temp))
            observation = route.work / "guest.eeout"
            observation.write_bytes(expected)
            report = {}
            check_observation(route, expected, report)
            self.assertEqual((report["result"], report["guest_exit"]), ("matched", status))
            observation.write_bytes(struct.pack("<BiI", 0, status, offset + 1))
            with self.assertRaisesRegex(ValueError, "wrong observation"):
                check_observation(route, expected, {})

    def test_custom_omega_plan_checks_the_expected_host_status_and_constructor_observation(self):
        plan = [sys.executable, str(ROOT / "tests/bootstrap/route.py"), "--plan",
                "--gamma", "alpha", "--delta", "native", "--epsilon", "interpret"]
        with tempfile.TemporaryDirectory() as temp:
            source = ["--source", str(Path(temp) / "compiler.epsilon")]
            registered = subprocess.run([*plan, *source, "--expect-omega-exit", "37"], check=True,
                                        capture_output=True, text=True)
            self.assertTrue(registered.stdout.rstrip().endswith("on the Alpha seed and require exit 37"))
            oracle = Path(temp) / "expected"
            oracle.write_bytes(bytes((1, 5)))
            for args in (["--expect-omega-exit", "42"], [*source, "--expect-omega-exit", "256"],
                         [*source, "--expect-omega-exit", "-1"],
                         [*source, "--expect-omega-exit", "37", "--expect-observation", str(oracle)]):
                with self.subTest(args=args):
                    refused = subprocess.run([*plan, *args], capture_output=True, text=True)
                    self.assertEqual(refused.returncode, 2)
                    self.assertIn("--expect-omega-exit requires", refused.stderr)

    def test_native_storage_selects_the_same_backend_for_cold_and_mixed_routes(self):
        for host, live, target, options in (("native", True, "linux-live", ["--live-pairs"]),
                                            ("native", False, "linux", []),
                                            ("alpha", True, "alpha", ["--alpha"])):
            with self.subTest(host=host, live=live):
                args = argparse.Namespace(gamma=host, live_pairs=live, gamma_build=None, seconds=None)
                route = Route(args, Path("/unused"))
                route.prepare_gamma()
                with patch("route.invoke") as invoke:
                    route.steps[0][1]()
                self.assertEqual(invoke.call_args.args[0][1:-2], options)
                with patch("route.gamma_backend_source") as source:
                    route.gamma_source(host)
                    source.assert_called_once_with(target)
                    source.reset_mock()
                    route.gamma_source("native")
                    source.assert_called_once_with("linux-live" if live else "linux")

    def test_only_native_omega_publication_selects_the_large_image_compiler(self):
        for gamma, epsilon in product(MODES, repeat=2):
            for case, expected, profile in (("omega-constructor", None, "construction"),
                                            (None, 37, "construction"),
                                            ("omega-lexer", None, "construction"),
                                            (None, 37, "conformance")):
                with self.subTest(gamma=gamma, epsilon=epsilon, case=case, profile=profile):
                    args = argparse.Namespace(gamma=gamma, delta="native", epsilon=epsilon, case=case,
                                              expect_omega_exit=expected, profile=profile, gamma_build=None)
                    route = Route(args, Path("/unused"))
                    route.select()
                    stages = [name for name, _ in route.steps]
                    wide = (gamma == epsilon == "native" and profile == "construction"
                            and (case == "omega-constructor" or expected is not None))
                    published = [name for name in stages if "[gamma-image-compiler.elf]" in name]
                    self.assertEqual(len(published), int(wide))
                    if wide:
                        self.assertTrue(published[0].endswith("-> subject.elf"))
                        self.assertTrue(any("[gamma-compiler] -> epsilon-compiler.elf" in step for step in stages))
                        self.assertIn("run the constructed Omega program on the Alpha seed", stages[-1])

    def test_image_publisher_preserves_the_requested_storage_and_application_limits(self):
        for live in (True, False):
            with self.subTest(live=live), tempfile.TemporaryDirectory() as directory:
                work = Path(directory)
                route = Route(argparse.Namespace(live_pairs=live), work)
                route.host = Program(work / "gamma-compiler")
                route.native_image_compiler()
                # Inspect both actual sources without running a compiler in the unit test.
                for description, stage in route.steps:
                    if description.endswith(".gamma"):
                        stage()
                original = route.gamma_source("native")
                builder = (work / "publisher-builder.gamma").read_bytes()
                publisher = (work / "gamma-image-compiler.gamma").read_bytes()
                self.assertEqual(builder, original.replace(b"(def e_output_capacity () Int 134217728)",
                                                           b"(def e_output_capacity () Int 268435456)"))
                self.assertEqual(publisher, original.replace(b"(def i_limit () Int 134217513)",
                                                             b"(def i_limit () Int 268435241)"))

    def test_full_input_selects_only_the_compiled_construction_subject(self):
        for gamma, epsilon, profile in (("alpha", "native", "construction"), ("native", "interpret", "construction"),
                                        ("native", "native", "conformance")):
            command = [sys.executable, ROOT / "tests/bootstrap/route.py", "--plan", "--full-input",
                       "--gamma", gamma, "--delta", "native", "--epsilon", epsilon, "--profile", profile]
            result = subprocess.run(command, capture_output=True, timeout=15)
            self.assertEqual(result.returncode, 2)
            self.assertIn(b"--full-input requires", result.stderr)
        with tempfile.TemporaryDirectory() as directory:
            work = Path(directory)
            args = argparse.Namespace(gamma="native", delta="native", epsilon="native", gamma_build=None,
                                      full_input=True, profile="construction", live_pairs=True)
            route = Route(args, work)
            route.select()
            helper = (ROOT / "bootstrap/delta/compiler/support/construction.gamma").read_bytes()
            (work / "subject.gamma").write_bytes(helper)
            for description, stage in route.steps:
                if description.startswith("select the ") and description.endswith(".gamma"):
                    stage()
            for name in ("publisher-builder.gamma", "gamma-image-compiler.gamma"):
                self.assertIn(b"(def i_input_capacity () Int 201326592)", (work / name).read_bytes())
            self.assertEqual((work / "deployment.gamma").read_bytes(),
                             helper.replace(b"(lt 134217728 (input))", b"(lt 201326592 (input))"))
            self.assertEqual((work / "subject.gamma").read_bytes(), helper)
            stages = [description for description, _ in route.steps]
            self.assertTrue(any("[gamma-compiler] -> epsilon-compiler.elf" in step for step in stages))
            self.assertTrue(any("[gamma-image-compiler.elf] -> subject.elf" in step for step in stages))
            self.assertTrue(any("[delta-compiler.elf] -> epsilon-compiler.gamma" in step for step in stages))
            self.assertTrue(any("[packed-delta-compiler.elf] -> subject.gamma" in step for step in stages))
            args.full_input = False
            ordinary = Route(args, work)
            ordinary.select()
            self.assertFalse(any("packed-delta" in step for step, _ in ordinary.steps))
            self.assertTrue(any("[delta-compiler.elf] -> subject.gamma" in step for step, _ in ordinary.steps))

    def test_each_plan_executes_the_selected_epsilon_target(self):
        for gamma, delta, epsilon in product(MODES, repeat=3):
            with self.subTest(gamma=gamma, delta=delta, epsilon=epsilon):
                args = argparse.Namespace(gamma=gamma, delta=delta, epsilon=epsilon,
                                          gamma_build=None, profile="conformance", seconds=1, delta_interpreter="direct")
                route = Route(args, Path("/unused"))
                route.select()
                stages = [name for name, _ in route.steps]
                if epsilon == "interpret":
                    self.assertIn("interpret subject.epsilon", stages[-1])
                else:
                    target = "subject.vm" if epsilon == "alpha" else "subject.elf"
                    self.assertIn(f"[{target}]", stages[-1])
                    self.assertTrue(any("attach the runtime" in name for name in stages))
                self.assertEqual("assemble the direct Delta interpreter" in stages, delta == "interpret")
                self.assertEqual("rebuild Beta and the Gamma interpreter on Alpha" in stages,
                                 gamma == "interpret")

    def test_epsilon_compiler_can_feed_a_delta_interpreter_on_each_gamma_host(self):
        for gamma, delta, interpreter in product(MODES, MODES, ("direct", "gamma")):
            with self.subTest(gamma=gamma, delta=delta, interpreter=interpreter):
                args = argparse.Namespace(gamma=gamma, delta=delta, epsilon="interpret", gamma_build=None,
                                          profile="construction", delta_interpreter=interpreter,
                                          epsilon_interpreter="delta")
                route = Route(args, Path("/unused"))
                route.select()
                stages = [name for name, _ in route.steps]
                self.assertTrue(any(stage.endswith(" -> module.out") for stage in stages))
                self.assertTrue(any(stage.endswith(" -> subject.delta") for stage in stages))
                if interpreter == "direct":
                    self.assertEqual(stages.count("assemble the direct Delta interpreter"), 1)
                    self.assertIn(" -> subject.delta] -> guest.eeout", stages[-1])
                else:
                    self.assertIn("[reference -> subject.gamma] -> guest.eeout", stages[-1])

                refusal = Route(args, Path("/unused"), expect_rejection=True)
                refusal.select()
                self.assertTrue(refusal.steps[-1][0].endswith(" -> compiler.response"))

    def test_interpreting_generated_delta_stops_at_an_epsilon_compiler_refusal(self):
        args = argparse.Namespace(epsilon="interpret", epsilon_interpreter="delta")
        with tempfile.TemporaryDirectory() as temp:
            route = Route(args, Path(temp), expect_rejection=True)
            response = route.work / "compiler.response"
            response.write_bytes(b"rejected 18 2032")
            report = {}
            check_observation(route, struct.pack("<BBI", 2, 18, 2032), report)
            self.assertEqual(report["result"], "expected-rejection")
            self.assertFalse(report["guest_executed"])
            response.write_bytes(b"rejected 18 2033")
            with self.assertRaises(ValueError):
                check_observation(route, struct.pack("<BBI", 2, 18, 2032), {})

    def test_wrong_base_changes_one_argument_and_stops_at_the_frontend(self):
        original, payload, _ = byte_class_case(ROOT)
        source, stdin, expected = byte_class_wrong_base_case(ROOT)
        call = b'omega_digit_in_base(value, selected)'
        self.assertEqual(source, original.replace(call, b'omega_digit_in_base(value, value)'))
        self.assertEqual(stdin, payload)
        self.assertEqual(expected, struct.pack('<BBI', 2, 18, original.index(call)))
        for mode in MODES:
            args = argparse.Namespace(gamma="native", delta="native", epsilon=mode,
                                      gamma_build=None, profile="conformance", seconds=1)
            route = Route(args, Path("/unused"), expect_rejection=True)
            route.select()
            stages = [name for name, _ in route.steps]
            artifact = "guest.eeout" if mode == "interpret" else "compiler.response"
            self.assertTrue(stages[-1].endswith(" -> " + artifact))
            self.assertFalse(any("subject.delta" in stage for stage in stages))

    def test_rejection_matches_only_the_exact_successful_frontend_response(self):
        expected = struct.pack('<BBI', 2, 18, 123)
        for mode, output, exit_code, result in (
            ("interpret", expected, 0, "matched"),
            ("native", b"rejected 18 123", 0, "expected-rejection"),
            ("native", b"rejected 18 123", 1, "failed"),
            ("native", b"rejected 18 124", 0, "failed"),
            ("native", b"rejected 17 123", 0, "failed"),
            ("native", b"rejected 18 123\n", 0, "failed"),
            ("native", b"unsupported 123", 0, "failed"),
            ("native", b"compiled-storage\n(def example () Int 42)", 0, "failed"),
            ("interpret", struct.pack('<BBI', 2, 18, 124), 0, "failed"),
            ("interpret", expected + b'X', 0, "failed"),
        ):
            with self.subTest(mode=mode, output=output, exit_code=exit_code), tempfile.TemporaryDirectory() as temp:
                args = argparse.Namespace(gamma="native", delta="native", epsilon=mode,
                                          profile="conformance", seconds=30)
                work = Path(temp) / "row"
                route = Route(args, work, expect_rejection=True)
                route.host = Program(Path(sys.executable))
                artifact = "guest.eeout" if mode == "interpret" else "compiler.response"
                # A standalone producer lets the normal invocation check its status and stdout.
                script = f'import sys\nsys.stdout.buffer.write({output!r})\nsys.exit({exit_code})'.encode()
                route.run(artifact, "run test producer", route.host, lambda: script, terminal=True)
                status, report = execute_route(route, b"subject", b"", expected, verbose=False)
                self.assertEqual((status, report["result"]), (int(result == "failed"), result))
                if exit_code == 0:
                    self.assertEqual((work / artifact).read_bytes(), output)
                    receipt = report["artifacts"][artifact]
                    self.assertEqual(receipt["sha256"], sha256(output).hexdigest())
                    self.assertEqual(receipt["producer_sha256"], sha256(Path(sys.executable).read_bytes()).hexdigest())
                    self.assertEqual(receipt["request_sha256"], sha256(script).hexdigest())
                if status == 0:
                    self.assertEqual((report["rejection_code"], report["source_offset"]), (18, 123))
                    self.assertFalse(report["guest_executed"])

    def test_custom_oracle_selects_the_terminal_stage_before_construction(self):
        with tempfile.TemporaryDirectory() as temp:
            oracle = Path(temp) / "expected.eeout"
            command = [sys.executable, str(ROOT / "tests/bootstrap/route.py"), "--plan",
                       "--gamma", "native", "--delta", "native", "--epsilon", "alpha",
                       "--expect-observation", str(oracle)]
            oracle.write_bytes(struct.pack('<BBI', 2, 18, 123))
            result = subprocess.run(command, capture_output=True, text=True)
            self.assertEqual(result.returncode, 2)
            self.assertIn("--expect-observation requires --source", result.stderr)

            command.extend(["--source", str(Path(temp) / "subject.epsilon")])
            for observation, artifact in [(oracle.read_bytes(), "compiler.response"),
                                          (struct.pack('<Bi', 0, 42), "guest.eeout"),
                                          (bytes((1, 5)), "guest.eeout")]:
                oracle.write_bytes(observation)
                result = subprocess.run(command, capture_output=True, text=True, check=True)
                self.assertTrue(result.stdout.rstrip().endswith(" -> " + artifact))

            oracle.write_bytes(bytes((2, 18)))
            result = subprocess.run(command, capture_output=True, text=True)
            self.assertEqual(result.returncode, 2)
            self.assertIn("invalid Epsilon observation", result.stderr)

    def test_custom_refusal_and_timed_out_named_rejection_remain_failures(self):
        args = argparse.Namespace(gamma="native", delta="native", epsilon="alpha",
                                  profile="conformance", seconds=1)
        with tempfile.TemporaryDirectory() as temp:
            custom = Route(args, Path(temp) / "custom")
            custom.stage("attach runtime", lambda: linked_program(b"rejected 18 123"))
            status, report = execute_route(custom, b"subject", b"", None, verbose=False)
            self.assertEqual((status, report["result"]), (1, "compiler-refusal"))

            negative = Route(args, Path(temp) / "timeout", expect_rejection=True)
            negative.run("compiler.response", "check source", Program(Path(sys.executable)), bytes, terminal=True)
            with patch("route.invoke", side_effect=subprocess.TimeoutExpired("producer", 1)):
                status, report = execute_route(negative, b"subject", b"", b"\2\x12" + bytes(4), verbose=False)
            self.assertEqual((status, report["result"]), (124, "timeout"))
            self.assertNotIn("compiler.response", report["artifacts"])

    def test_delta_can_interpret_the_translators_actual_gamma_output(self):
        args = argparse.Namespace(gamma="native", delta="interpret", epsilon="interpret",
                                  gamma_build=None, profile="conformance", seconds=1, delta_interpreter="gamma")
        route = Route(args, Path("/unused"))
        route.select()
        stages = [name for name, _ in route.steps]
        self.assertTrue(any("translate evaluator.delta to Gamma" in name for name in stages))
        self.assertIn("[reference -> evaluator.gamma]", stages[-1])
        self.assertNotIn("assemble the direct Delta interpreter", stages)

    def test_interpreters_consume_only_their_own_source(self):
        with tempfile.TemporaryDirectory() as temp:
            outer, inner = (Path(temp) / name for name in ("outer", "inner"))
            outer.write_bytes(b"outer")
            inner.write_bytes(b"\x00in")
            guest = b"\x00\xff"
            invocation = Program(Path("vm")).bind(outer).bind(inner)
            self.assertEqual(invocation.input(guest),
                             struct.pack("<I", 5) + b"outer" + struct.pack("<I", 3) + b"\x00in" + guest)

    def test_only_canonical_epsilon_observations_count_as_completed(self):
        self.assertEqual(observation_kind(b"\x00\xff\xff\xff\xffexit"), "exit")
        self.assertEqual(observation_kind(b"\x01\x09prefix"), "trap")
        self.assertEqual(observation_kind(b"\x02\x1a\x03\x00\x00\x00"), "reject")
        for invalid in (b"", b"\x00\x00", b"\x01", b"\x01\x0a", b"\x02\x00" + bytes(4),
                        b"\x02\x08" + bytes(5), b"\xffEEOUT\x01\x00" + bytes(32)):
            with self.subTest(invalid=invalid), self.assertRaises(ValueError):
                observation_kind(invalid)


    def test_default_xtask_binary_prefers_executable_release_over_debug(self):
        import os
        import compiled as bootstrap_compiled
        name = "xtask.exe" if os.name == "nt" else "xtask"
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            debug = root / "target" / "debug" / name
            release = root / "target" / "release" / name
            debug.parent.mkdir(parents=True)
            debug.write_bytes(b"debug")
            debug.chmod(0o755)
            self.assertEqual(bootstrap_compiled.default_xtask_binary(root), str(debug))
            release.parent.mkdir(parents=True)
            release.write_bytes(b"release")
            release.chmod(0o755)
            self.assertEqual(bootstrap_compiled.default_xtask_binary(root), str(release))

    def test_omega_evaluator_path_prefers_profile_two_when_present(self):
        import compiled as bootstrap_compiled
        with tempfile.TemporaryDirectory() as temp:
            work = Path(temp)
            self.assertEqual(bootstrap_compiled.omega_evaluator_path(work), work / "epsilon")
            p2 = work / ("epsilon-p2" + bootstrap_compiled.native_extension())
            p2.write_bytes(b"elf")
            self.assertEqual(bootstrap_compiled.omega_evaluator_path(work), work / "epsilon-p2")


    def test_omega_constructor_defaults_to_live_pairs_and_allows_cumulative_override(self):
        import route as route_mod
        base = ["route.py", "--plan", "--gamma", "native", "--delta", "native", "--epsilon", "native"]
        for extra, expected_live in (
            (["--case", "omega-constructor"], True),
            (["--case", "omega-constructor", "--cumulative-pairs"], False),
            (["--case", "omega-lexer"], False),
            (["--case", "omega-lexer", "--live-pairs"], True),
        ):
            with (
                self.subTest(extra=extra),
                patch.object(sys, "argv", base + extra),
                patch.object(route_mod, "Route", wraps=route_mod.Route) as constructed,
                patch("builtins.print"),
            ):
                route_mod.main()
                self.assertEqual(constructed.call_args.args[0].live_pairs, expected_live)

if __name__ == "__main__":
    unittest.main()
