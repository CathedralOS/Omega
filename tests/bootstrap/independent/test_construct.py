"""Check the packet from the public whole-source adapter against actual files."""
import hashlib
import json
from pathlib import Path
import posixpath
import re
import subprocess
import tempfile
import struct
import unittest
from unittest.mock import patch

import construct
from replay_hosted_build import check_deployment, missing_import, selected_product_packet


class ConstructionInputTests(unittest.TestCase):
    def test_standalone_toolchain_matches_the_installed_core(self):
        library = construct.installed_library(construct.ROOT, None)
        rows = {}
        for path, data in construct.installed_core(library, b'core'):
            construct.add_snapshot_file(rows, path, data)
        pins = (construct.ROOT / 'source/application/execution/alpha_entry/installed_core.omg').read_text()
        for name, digest in (
            ('snapshot', construct.snapshot_identity(rows)),
            ('default_build', hashlib.sha256(rows[b'defaults/build.omg'][1]).digest()),
        ):
            with self.subTest(name=name):
                body = pins.split('public machine ' + name + '(', 1)[1].split('{', 1)[1].split('}', 1)[0]
                self.assertEqual(bytes(map(int, re.findall(r'(\d+)u8', body))), digest,
                                 f'Refresh the installed {name} revision to {list(digest)}')

    def test_alpha_and_hosted_deployments_request_the_bound_entry_file(self):
        alpha, manifest = construct.compiler_input(True, target='alpha_bootstrap')
        hosted, hosted_manifest = construct.compiler_input(True, target='linux_x86_64')
        # Both machines are called entry_start. Only the requested unit ordinal changes.
        self.assertEqual(memoryview(alpha)[:20], memoryview(hosted)[:20])
        self.assertEqual(memoryview(alpha)[24:], memoryview(hosted)[24:])
        for wire, capture, target, path in [
            (alpha, manifest, 'alpha_bootstrap', b'alpha_main.omg'),
            (hosted, hosted_manifest, 'linux_x86_64', b'main.omg'),
        ]:
            with self.subTest(target=target):
                _, _, packages, edges, _, entry, start, end, size, _ = struct.unpack_from('<10I', wire)
                self.assertEqual(capture['target'], target)
                self.assertEqual(entry, capture['entry_unit'])
                self.assertEqual(capture['units'][entry]['path'], 'source/application/' + path.decode())
                arena = memoryview(wire)[-size:]
                self.assertEqual(arena[start:end], b'entry_start')
                row = 40 + packages * 12 + edges * 16 + entry * 20
                owner, _, _, lo, hi = struct.unpack_from('<5I', wire, row)
                self.assertEqual((owner, arena[lo:hi]), (0, path))

                # Replay accepts just the installed core default. A test package
                # at the core root would shadow it with its own authored Build.
                core, = [i for i, package in enumerate(capture['packages']) if package['role'] == 1]
                builds = [row for row in capture['build_units'] if row['supplier'] == core]
                self.assertEqual([row['path'] for row in builds], ['defaults/build.omg'])
                self.assertEqual(dict(capture['build_entries'])[core], builds[0]['id'])

    def test_deployment_purposes_keep_the_same_guest_and_roots(self):
        import whole_request
        from independent.services.process_domain import epsilon_literal

        wire, manifest = construct.compiler_input(with_build_sources=True)
        roots = b''.join(row['root'].encode('ascii') + b'\0' for row in manifest['packages'])
        arguments = epsilon_literal(wire) + b', ' + epsilon_literal(roots) + b');'
        # Exercise the real embedding without requiring a built xtask for this adapter test.
        with patch.object(whole_request, 'pack', return_value=b''):
            for options, call in [
                ({}, b'self.construct_deployment('),
                ({'plan_target': 'macos_arm64'}, b'self.verify_plan("macos_arm64", '),
                ({'probe_target': 'macos_arm64'}, b'self.probe_deployment("macos_arm64", '),
            ]:
                with self.subTest(options=options):
                    source = whole_request.deployment_constructor(Path('.'), wire, manifest, **options)
                    self.assertEqual(source.count(call + arguments), 1)
            with self.assertRaises(ValueError):
                whole_request.deployment_constructor(Path('.'), wire, manifest,
                                                     plan_target='macos_arm64', probe_target='linux_arm64')

    def test_space_runs_preserve_literal_bytes_and_split_long_runs(self):
        from whole_request import pack_space_runs

        for plain, packed in [
            (b'', b''), (b'   ', b'   '), (b'    ', b'~#'),
            (b' ' * 94, b'~}'), (b' ' * 97, b'~}   '), (b' ' * 98, b'~}~#'),
            (b'ab~#    ~\n    ', b'ab~~#~#~~\n~#'),
            (bytes(range(256)), bytes(range(126)) + b'~' + bytes(range(126, 256))),
        ]:
            with self.subTest(plain=plain):
                self.assertEqual(pack_space_runs(plain), packed)

    def test_deployment_references_use_only_previous_bytes(self):
        from whole_request import pack_space_runs

        # Minimum and maximum length, including an overlapping copy.
        self.assertEqual(pack_space_runs(b'abcdefabcdef'), b'abcdef~!#(#')
        self.assertEqual(pack_space_runs(b'x' * 97), b'x~!##}')
        self.assertEqual(pack_space_runs(b'x' * 98), b'x~!##}x')
        self.assertEqual(pack_space_runs(b'abcdeabcde'), b'abcdeabcde')
        self.assertEqual(pack_space_runs(b'~!###'), b'~~!###')

        # Both distance digits are maximal at 91 squared. One byte more
        # must emit the literal instead of wrapping the displacement.
        for distance, tail in [(8281, b'~!}}#'), (8282, b'abcdef')]:
            prefix = b'abcdef' + b' ' * (distance - 6)
            self.assertEqual(pack_space_runs(prefix + b'abcdef'), pack_space_runs(prefix) + tail)

    def test_deployment_references_reuse_longer_and_interior_matches(self):
        from whole_request import pack_space_runs

        # Both previous spans begin with abcdef. The first matches X too.
        self.assertEqual(pack_space_runs(b'abcdefXabcdefYabcdefX'), b'abcdefX~!#)#Y~!#0$')
        # The second bcdefx begins inside a copy. Only that occurrence
        # extends through the following q, which was emitted as a literal.
        self.assertEqual(pack_space_runs(b'abcdefxyZabcdefxqbcdefxq'), b'abcdefxyZ~!#+$q~!#)$')

    def test_deployment_references_expire_older_matches(self):
        from whole_request import pack_space_runs

        # The longer match starts one byte outside the window. Its newer
        # sibling still supplies six bytes, followed by a literal X.
        prefix = b'abcdefX' + b' ' * (8282 - 14) + b'abcdefY'
        self.assertEqual(pack_space_runs(prefix + b'abcdefX'), pack_space_runs(prefix) + b'~!#)#X')

    def test_space_runs_encode_only_the_approved_packet(self):
        import whole_request
        from independent.services.process_domain import epsilon_literal

        packet = b'    ~\0\xff' + b' ' * 189
        roots = b'pkg/    ~\0'
        manifest = {'packages': [{'root': 'pkg/    ~'}]}
        arguments = epsilon_literal(b'~#~~\0\xff~}~} ') + b', ' + epsilon_literal(roots) + b');'
        with patch.object(whole_request, 'pack', return_value=b''):
            for options, call in [
                ({}, b'self.construct_packed_deployment('),
                ({'plan_target': 'linux_x86_64'}, b'self.verify_encoded_plan(DeploymentEncoding::SpaceRuns, "linux_x86_64", '),
                ({'probe_target': 'linux_x86_64'}, b'self.probe_encoded(DeploymentEncoding::SpaceRuns, "linux_x86_64", '),
            ]:
                with self.subTest(options=options):
                    source = whole_request.deployment_constructor(Path('.'), packet, manifest, pack_spaces=True, **options)
                    self.assertEqual(source.count(call + arguments), 1)

    def test_withheld_import_matches_exact_target_with_optional_binding(self):
        relative = 'nested/unit.omg'
        for target in (relative, relative + ' as unit_2'):
            message = f'no admitted logical file `{target}`'
            self.assertTrue(missing_import(message + ' SourceImportInvalid', relative))
            self.assertFalse(missing_import(message + ' SourceSyntaxInvalid', relative))
        for target in ('nested/unitXomg', relative + '.other', relative + ' as a b', 'other.omg'):
            message = f'no admitted logical file `{target}` SourceImportInvalid'
            self.assertFalse(missing_import(message, relative))

    def test_withheld_import_checks_the_qualifying_package(self):
        path = 'semantics/default_integer_layouts.omg'
        for suffix in ('', ' as dil'):
            message = f'no admitted logical file `{{compiler_psi}}/{path}{suffix}` SourceImportInvalid'
            self.assertTrue(missing_import(message, path, 'compiler_psi'))
            self.assertFalse(missing_import(message, path))
            self.assertFalse(missing_import(message, path, 'psi'))
            self.assertFalse(missing_import(message, 'default_integer_layouts.omg', 'compiler_psi'))

    def test_prepared_alpha_capture_stays_pinned_through_publication(self):
        revision = 'b' * 40
        wire = b'approved'
        manifest = {'units': [{'path': 'app/alpha_main.omg'}], 'entry_unit': 0, 'source_bytes': 8,
                    'input_sha256': construct.digest(wire), 'source_revision': revision}
        with tempfile.TemporaryDirectory() as temp:
            packet = Path(temp) / 'product.bin'
            metadata = packet.with_suffix('.json')
            result = packet.with_suffix('.result.json')
            producer = Path(temp) / 'constructor'
            tape = Path(temp) / 'omega.tape'
            producer.write_bytes(b'constructor')
            args = ['construct.py', '--prepared-revision', revision, '--input', str(packet),
                    '--epsilon-compiler', str(producer), '--output', str(tape)]
            captured = json.dumps(manifest, indent=2) + '\n'
            success = subprocess.CompletedProcess([], 0, b'\0' * 5 + b'tape', b'')

            def change_input(*args, **kwargs):
                self.assertEqual(kwargs['input'], wire)
                packet.write_bytes(b'changed')
                return success

            with patch('sys.argv', args), patch.object(construct, 'compiler_input', return_value=(wire, manifest)) as capture, \
                    patch('subprocess.run', side_effect=change_input) as run, patch('sys.stdout'), patch('sys.stderr'):
                for data, info in [(wire[:-1], captured), (wire, '{}')]:
                    packet.write_bytes(data)
                    metadata.write_text(info)
                    with self.assertRaises(SystemExit):
                        construct.main()
                    self.assertEqual((packet.read_bytes(), metadata.read_text()), (data, info))
                    run.assert_not_called()
                metadata.write_text(captured)
                self.assertEqual(construct.main(), 1)
                self.assertFalse(json.loads(result.read_text())['inputs_unchanged'])
                self.assertFalse(tape.exists())
                packet.write_bytes(wire)
                run.side_effect = None
                run.return_value = subprocess.CompletedProcess([], 0, success.stdout, b'unexpected diagnostic')
                self.assertEqual(construct.main(), 1)
                self.assertFalse(json.loads(result.read_text())['published'])
                self.assertFalse(tape.exists())
                for payload in (b'', b'\xffOCOUT\x01\x00' + bytes(32), bytes(construct.ALPHA_MAX_RAW_TAPE_SIZE + 1)):
                    run.return_value = subprocess.CompletedProcess([], 0, bytes(5) + payload, b'')
                    self.assertEqual(construct.main(), 1)
                    self.assertFalse(json.loads(result.read_text())['published'])
                    self.assertFalse(tape.exists())
                run.return_value = success
                self.assertEqual(construct.main(), 0)
                capture.assert_called_with(with_build_sources=True, ocreq=False, revision=revision,
                                           target='alpha_bootstrap')
                self.assertEqual(json.loads(result.read_text())['source_revision'], revision)
                self.assertEqual(tape.read_bytes(), b'tape')

    def test_guest_refusal_locations_include_builds_and_shared_product_boundaries(self):
        wire, manifest = construct.compiler_input(with_build_sources=True)

        def locations(offset):
            frame = b'\0' + struct.pack('<II', 2, offset)
            tape, report = construct.construction_observation(frame, wire, manifest)
            self.assertEqual((tape, report['epsilon_exit'], report['source_offset']), (b'', 2, offset))
            return report['reported_source_locations']

        first, second = manifest['units'][:2]
        self.assertEqual(first['end'], second['start'])
        previous_end, next_start = locations(second['start'])
        self.assertEqual((previous_end['path'], previous_end['end_of_file']), (first['path'], True))
        self.assertEqual((next_start['kind'], next_start['ordinal'], next_start['byte'],
                          next_start['line'], next_start['byte_column']), ('Product', second['id'], 0, 1, 1))
        build = manifest['build_units'][0]
        [site] = locations(build['source_start'])
        root = manifest['packages'][build['supplier']]['root']
        self.assertEqual((site['kind'], site['path'], site['sha256']), ('Build', root + '/' + build['path'], build['sha256']))
        pos = wire.index(b'\n', site['wire_offset']) - site['wire_offset'] + 1
        [next_line] = locations(build['source_start'] + pos)
        self.assertEqual((next_line['line'], next_line['byte_column']), (2, 1))
        self.assertEqual(locations(build['path_start'] + 1), [])
        self.assertEqual(construct.construction_observation(bytes(5) + b'tape', wire, manifest), (b'tape', {'epsilon_exit': 0}))

    def test_product_only_guest_location_and_short_refusal(self):
        from whole_request import entry_control
        wire, manifest = construct.compiler_input()
        self.assertNotIn(3, [package['role'] for package in manifest['packages']])
        control = entry_control(manifest)
        tables_end = 36 + 12 * len(manifest['packages']) + 16 * len(manifest['edges'])
        self.assertEqual(control[36:tables_end], wire[36:tables_end])
        unit = manifest['units'][0]
        observation = b'\0' + struct.pack('<II', 1, unit['start'] + 1)
        _, report = construct.construction_observation(observation, wire, manifest)
        [site] = report['reported_source_locations']
        self.assertEqual((site['kind'], site['path'], site['byte']), ('Product', unit['path'], 1))
        short = b'\0' + struct.pack('<I', 3)
        self.assertEqual(construct.construction_observation(short, wire, manifest), (b'', {'epsilon_exit': 3}))

    def test_alpha_request_preserves_scopes_without_an_entry_hint(self):
        # A captured Build can select any Product entry. There is no
        # main.omg or alpha_main.omg in this application.
        packages = (('app', 'app', 0), ('system', 'source/library/lib', 2), ('core', 'source/library/core', 1))
        dependencies = {'app': ('system',), ('app', 'build'): ('system',)}
        with tempfile.TemporaryDirectory() as directory:
            repo = Path(directory)
            register = (b'let dep: DependencyDescription = |dependency|::from_source('
                        b'Source::Bundled{name:"system"}); _ = |dependency|::add(builder, dep);')
            build = b'use {omega}/build/dependency.omg; machine build(builder:@mutable BuildPlan){' + register
            for path, data in {
                'app/build.omg': build + b'builder.product=BuildProduct::InterpretedBuild{entry:"choose.omg"};}',
                'app/choose.omg': (b'use run.omg; ' + build +
                                   b'builder.product=BuildProduct::Application{name:"app"};'
                                   b'Build::bind(builder,alpha_bootstrap::ProgramEntry,|run|::start);}'),
                'app/run.omg': b'public machine start() -> u8 { 47 }',
                'source/library/packages.tsv': b'system\tlib\n',
                'source/library/lib/api.omg': b'public machine service() {}',
                'source/library/lib/README': b'installed data',
                'source/library/core/defaults/build.omg': b'machine build(builder:@mutable BuildPlan) {}',
            }.items():
                file = repo / path
                file.parent.mkdir(parents=True, exist_ok=True)
                file.write_bytes(data)
            with patch.object(construct, 'CLI_PACKAGES', packages), patch.object(construct, 'CLI_DEPENDENCIES', dependencies):
                request, _ = construct.compiler_input(True, snapshot=repo, target='alpha_bootstrap', ocreq=True)
                self.assertEqual(construct.package_graph()[1], [(0, 1, 'system')])
        start = request.index(b'\x06\0\0\0system') + 10
        self.assertEqual(struct.unpack_from('<IB', request, start), (40, 5))
        self.assertEqual(request[start + 37:start + 44], b'\x03\0\0\0lib')
        self.assertIn(b'installed data', request)
        # Independently read the subject tail. Owner ordinals change with
        # snapshot content. The two scopes must target the same supplier.
        end = 16 + struct.unpack_from('<I', request, 8)[0]
        root, role = struct.unpack_from('<II', request, end - 8)
        self.assertEqual((struct.unpack_from('<I', request, 16)[0], role), (2, 2))
        self.assertIn(root, (0, 1))
        rows = [struct.pack('<III6sI', root, scope, 6, b'system', 1 - root) for scope in (1, 2)]
        self.assertTrue(request[16:end - 8].endswith(struct.pack('<I', 2) + b''.join(rows)))

    def test_bundled_capture_matches_omega_acquisition(self):
        # Independent acquisition vector from
        # source/application/project_build/entry/host/dependency_requests_test.omg.
        packages = [('app', 'app', 0), ('system', 'source/library/lib', 2), ('core', 'core', 1)]
        library = {b'lib': None, b'lib/build.omg': (False, b'abc'),
                   b'packages.tsv': (False, b'system\tlib\n')}

        def resolution(rows):
            request, _ = construct.alpha_capture(packages, [(0, 1, 'system')], [],
                                                 [(2, 'defaults/build.omg', b'default')], [], rows)
            cursor = request.index(b'\x06\0\0\0system') + 10
            fields = []
            for _ in range(5):
                length, = struct.unpack_from('<I', request, cursor)
                cursor += 4
                fields.append(request[cursor:cursor + length])
                cursor += length
            return fields

        lineage, revision, tree, content, member = resolution(library)
        digest = bytes.fromhex('13baf908e79cd3eefb552a9d30d36856f26aa9600e4c5992ad1704e18c4e1849')
        self.assertEqual(lineage, b'\x05' + digest + b'\x03\0\0\0lib')
        self.assertEqual((revision, member), (b'', b''))
        self.assertEqual(content.hex(), '472600433ff1fe834a3ef1965256ce049dc98b9d42c4db30f63c246ec2eaabef')
        changed = resolution({**library, b'other': (False, b'unselected')})
        self.assertNotEqual(changed[0], lineage)
        self.assertEqual(changed[2:4], [tree, content])
        executable = resolution({**library, b'lib/build.omg': (True, b'abc')})
        self.assertNotEqual(executable[0], lineage)
        self.assertNotEqual(executable[3], content)
        for invalid in (b'wrong\tlib\n', b'system\tother\n', b'system\t../lib\n',
                        b'system\tlib\nalias\tlib\n', b'system\tlib\nsystem\talt\n'):
            with self.subTest(invalid=invalid), self.assertRaisesRegex(ValueError, 'catalog'):
                resolution({**library, b'packages.tsv': (False, invalid)})

    def test_library_capture_rejects_symlinks(self):
        with tempfile.TemporaryDirectory() as directory:
            repo = Path(directory)
            root = repo / 'source/library'
            root.mkdir(parents=True)
            try:
                (root / 'link').symlink_to('target')
            except OSError as error:
                self.skipTest(str(error))
            with self.assertRaisesRegex(ValueError, 'unsupported installed library entry'):
                construct.installed_library(repo, None)

    def test_build_edges_participate_in_owner_selection_and_alias_order(self):
        packages = [('app', 'app', 0), ('core', 'core', 1), ('lib', 'lib', 0)]
        builds = [(1, 'defaults/build.omg', b'core default')]
        request = construct.alpha_request(packages, [(0, 2, 'z')], [], builds,
                                          build_dependencies=[(0, 1, 'a')])
        # Core is reachable only in Build scope. Its alias sorts first.
        self.assertEqual(struct.unpack_from('<I', request, 16)[0], 3)
        end = 16 + struct.unpack_from('<I', request, 8)[0]
        root, role = struct.unpack_from('<II', request, end - 8)
        count, = struct.unpack_from('<I', request, end - 8 - 2 * 17 - 4)
        self.assertEqual((count, role), (2, 2))
        first, second = struct.iter_unpack('<IIIcI', request[end - 8 - 2 * 17:end - 8])
        self.assertEqual(first[:4], (root, 2, 1, b'a'))
        self.assertEqual(second[:4], (root, 1, 1, b'z'))
        self.assertEqual({first[4], second[4], root}, {0, 1, 2})

    def test_hosted_graph_has_unique_registrations(self):
        names = [name for name, _, _ in construct.CLI_PACKAGES]
        self.assertCountEqual(names, set(names), 'duplicate hosted package')

        for owner, dependencies in construct.CLI_DEPENDENCIES.items():
            self.assertCountEqual(dependencies, set(dependencies), f'duplicate dependency of {owner}')

    def test_observed_product_rejects_invalid_registrations(self):
        app = b'application\tomega\n'
        edge = b'edge\tomega\tsystem\tsystem\n'
        root = b'package\tomega\tsource/application\n'
        system = b'package\tsystem\tinstalled/system\n'
        for invalid in (
            app + edge + edge + root + system,
            app + edge + root + root + system,
            app + edge + root + system.replace(b'installed/system', b'installed/other'),
            app + edge + root + system.replace(b'installed/system', b'source/system'),
            app + edge + root + system.replace(b'installed/system', b'source/application'),
            app + edge + root.replace(b'application', b'../application') + system,
            app + edge + root,
            app + edge.replace(b'omega', b'unknown') + root + system,
            app + edge.replace(b'system', b'alias', 1) + root + system,
            app + edge + system + root,
            app + root + system + b'source\tprivate.omg\n',
        ):
            with self.subTest(rows=invalid), self.assertRaises(ValueError):
                construct.observed_graph(invalid, construct.HOSTED_INPUTS)

    def test_compiler_input_uses_the_hosted_application_and_its_build(self):
        root = 'source/application'
        packet, manifest = construct.compiler_input(True)
        header = struct.unpack_from('<10I', packet)
        self.assertEqual(header[:2], (0, 2))
        _, _, packages, edges, units, entry, name_start, name_end, size, builds = header
        buffer = packet[len(packet) - size:]
        self.assertEqual(buffer[name_start:name_end], b'entry_start')
        self.assertEqual(manifest['units'][entry]['path'], root + '/main.omg')
        self.assertEqual(len(manifest['units']), units)
        members = {item['path'] for item in manifest['units']}
        self.assertEqual(len(members), units, 'each Product source must have one package owner')
        self.assertIn(root + '/main.omg', members)
        self.assertNotIn('source/application/ocreq/main.omg', members)
        self.assertIn('source/foundation/wire/codec.omg', members)
        self.check_hosted_path_edges(packet, manifest, buffer)
        self.assertNotIn('source/application/product.omg', members)
        # A nested build.omg would hide the command handlers from the CLI package.
        self.assertIn('source/application/project_build/project_build.omg', members)
        self.assertIn('source/application/commands/parse.omg', members)
        self.assertIn('source/application/commands/format.omg', members)
        self.assertIn((0, 'product.omg'), {
            (row['supplier'], row['path']) for row in manifest['build_units']
        })

        # Decode the wire rows independently of the metadata writer.
        offset = 40 + 4 * (3 * packages + 4 * edges)
        for i, item in enumerate(manifest['units']):
            owner, start, end, ps, pe = struct.unpack_from('<5I', packet, offset + 20 * i)
            package_root = manifest['packages'][owner]['root']
            path = construct.ROOT / package_root / buffer[ps:pe].decode()
            self.assertEqual(path, construct.ROOT / item['path'])
            self.assertEqual(buffer[start:end], path.read_bytes())
        self.assertEqual(builds, len(manifest['build_units']))
        self.assertEqual(len(manifest['build_entries']), packages)
        for requester, selection in manifest['build_entries']:
            row = manifest['build_units'][selection]
            path = row['path']
            supplier = manifest['packages'][row['supplier']]
            self.assertEqual(row['sha256'], hashlib.sha256(
                (construct.ROOT / supplier['root'] / path).read_bytes()).hexdigest())
            self.assertTrue((row['supplier'] == requester and path == 'build.omg') or
                            (supplier['role'] == 1 and path == 'defaults/build.omg'))

    def check_hosted_path_edges(self, packet, manifest, buffer):
        # The hosted graph is explicit. Check the literal registrations in
        # the captured Build files without evaluating a Build on the host.
        # Both direct registrations and descriptions with an explicit
        # service grant carry their local source through from_source.
        registration = re.compile(
            rb'(?m)^[ \t]*(?:'
            rb'(?:_|let\s+\w+\s*:\s*DependencyRegistration)\s*=\s*Build::dependency\(\s*builder,'
            rb'|let\s+\w+\s*:\s*DependencyDescription\s*=)'
            rb'\s*\|dependency\|::from_source\(\s*Source::Path\s*\{\s*location:\s*"([^"]+)"')
        packages = manifest['packages']
        roots = {package['root']: index for index, package in enumerate(packages)}
        package_count, edge_count = struct.unpack_from('<II', packet, 8)
        first = 40 + 12 * package_count
        rows = struct.iter_unpack('<4I', packet[first:first + 16 * edge_count])
        edges = {(owner, target, buffer[start:end].decode()) for owner, target, start, end in rows}
        bundled = re.compile(rb'Source::Bundled\s*\{\s*name:\s*"([^"]+)"')
        installed = {package['name']: i for i, package in enumerate(packages) if package['role'] in (2, 3)}
        _, _, build_edges = construct.scoped_graph()
        declared_product, declared_build = set(), set()
        for row in manifest['build_units']:
            owner = row['supplier']
            root = packages[owner]['root']
            source = buffer[row['source_start']:row['source_end']]
            preparing = b'BuildProduct::InterpretedBuild' in source
            declared = declared_build if preparing else declared_product
            available = build_edges if preparing else edges
            for literal in bundled.findall(source):
                name = literal.decode()
                with self.subTest(requester=root, bundled=name):
                    self.assertIn(name, installed)
                    target = installed[name]
                    self.assertEqual(packages[target]['role'], 2 if name == 'system' else 3)
                    declared.add((owner, target, name))
                    self.assertIn((owner, target, name), available)
            for location in registration.findall(source):
                path = posixpath.normpath(posixpath.join(root, location.decode()))
                with self.subTest(requester=root, dependency=path):
                    self.assertTrue(path in roots, f'{root} missing dependency package {path}')
                    target = roots[path]
                    name = packages[target]['name']
                    declared.add((owner, target, name))
                    self.assertTrue((owner, target, name) in available, f'{root} missing direct edge to {name}')
        self.assertCountEqual(build_edges, declared_build)
        for owner, target, name in sorted(edges - declared_product):
            root = packages[owner]['root']
            with self.subTest(requester=root, dependency=name):
                self.fail(f'{root} has an undeclared direct edge to {name}')

    def test_replay_checks_the_encoded_package_and_edge_rows(self):
        packet, manifest = construct.compiler_input(True)
        packages, edges = construct.package_graph()
        plan = [('package', name, f'installed/{name}' if role in (2, 3) else root)
                for name, root, role in packages if role != 1]
        plan.extend(('edge', packages[owner][0], alias, packages[target][0])
                    for owner, target, alias in edges)
        check_deployment(plan, packet, manifest)

        # Leave the plan, manifest and source arena intact. A packet with
        # a different requester, supplier or binding must fail on its own.
        first_edge = 40 + 12 * len(packages)
        for offset in (8, 12, 40, 44, 48, first_edge, first_edge + 4, first_edge + 8, first_edge + 12):
            with self.subTest(offset=offset):
                changed = bytearray(packet)
                changed[offset] ^= 1
                with self.assertRaises(ValueError):
                    check_deployment(plan, changed, manifest)

    def test_selected_product_preserves_source_identity_and_remaps_entry(self):
        packet, manifest = construct.compiler_input(True)
        entry = manifest['units'][manifest['entry_unit']]
        self.assertGreater(entry['id'], 0)
        package = manifest['packages'][entry['package']]['name']
        source = ('source', entry['path'], package, 'Product', entry['sha256'])
        selected, count, length = selected_product_packet([source], packet, manifest)
        header = struct.unpack_from('<10I', selected)
        self.assertEqual((header[4], header[5], count, length), (1, 0, 1, entry['end'] - entry['start']))
        self.assertEqual(header[9], len(manifest['build_units']))
        arena = selected[-header[8]:]
        owner, start, end, lo, hi = struct.unpack_from('<5I', selected, 40 + header[2]*12 + header[3]*16)
        self.assertEqual((owner, arena[lo:hi]), (entry['package'], b'main.omg'))
        self.assertEqual(hashlib.sha256(arena[start:end]).hexdigest(), source[-1])
        for plan in ([], [source, source], [(*source[:2], 'foreign', *source[3:])],
                     [(*source[:-1], '0' * 64)]):
            with self.subTest(plan=plan), self.assertRaises(ValueError):
                selected_product_packet(plan, packet, manifest)

    def test_named_import_reaches_one_file_below_an_independent_build(self):
        from pathlib import PurePosixPath
        with tempfile.TemporaryDirectory() as directory:
            repo = Path(directory)
            package = PurePosixPath('source/test')
            child = repo / package / 'child'
            child.mkdir(parents=True)
            for name in ('build.omg', 'selected.omg', 'unused.omg'):
                (child / name).write_bytes(b'machine f() {}')
            (repo / package / 'main.omg').write_bytes(b'use child/selected.omg;')
            subprocess.run(['git', 'init', '-q', repo], check=True)
            subprocess.run(['git', '-C', repo, 'add', '.'], check=True)
            subprocess.run(['git', '-C', repo, '-c', 'user.name=Bootstrap',
                            '-c', 'user.email=bootstrap@example.invalid', 'commit', '-qm', 'inputs'], check=True)
            revision = subprocess.check_output(['git', '-C', repo, 'rev-parse', 'HEAD']).decode().strip()
            imported = {b'child/selected.omg'}
            working = list(construct.working_sources(repo, package, imported))
            pinned = list(construct.committed_sources(repo, revision, package, imported))
            self.assertEqual(working, pinned)
            self.assertEqual([str(path) for path, _ in pinned], ['child/selected.omg', 'main.omg'])
            self.assertEqual([str(path) for path, _ in construct.committed_sources(repo, revision, package)],
                             ['main.omg'])

    def test_hosted_packages_are_reachable_from_the_application(self):
        packages, edges = construct.package_graph()
        application = next(index for index, (name, _, _) in enumerate(packages) if name == 'omega')
        reached = set()
        pending = [application]
        while pending:
            owner = pending.pop()
            if owner not in reached:
                reached.add(owner)
                pending.extend(target for requester, target, _ in edges if requester == owner)
        # Core is implicit. Every bundled dependency still needs an edge.
        self.assertEqual([name for index, (name, _, role) in enumerate(packages)
                          if role != 1 and index not in reached], [])

    def test_pinned_hosted_package_graph_uses_declarations_from_that_revision(self):
        with tempfile.TemporaryDirectory() as directory:
            repo = Path(directory)
            path = repo / 'tests/bootstrap/independent/construct.py'
            path.parent.mkdir(parents=True)
            def git(*args):
                return subprocess.check_output(['git', '-C', str(repo), *args])

            git('init', '-q')
            def commit(graph):
                path.write_text(graph)
                git('add', '.')
                git('-c', 'user.name=Bootstrap', '-c', 'user.email=bootstrap@example.invalid',
                    'commit', '-qm', 'hosted package declarations')
                return git('rev-parse', 'HEAD').decode().strip()

            # Looking up literals must not execute other historical Python.
            declarations = "raise RuntimeError('historical adapter executed')\n"
            first = commit(declarations + "CLI_PACKAGES = (('app','app',0),)\nCLI_DEPENDENCIES = {}\n")
            second = commit(declarations + "CLI_PACKAGES = (('app','app',0),('psi','psi',0))\n"
                            "CLI_DEPENDENCIES = {'app': ('psi',)}\n")
            self.assertEqual(construct.package_graph(snapshot=repo, revision=first),
                             ((('app', 'app', 0),), []))
            self.assertEqual(construct.package_graph(snapshot=repo, revision=second),
                             ((('app', 'app', 0), ('psi', 'psi', 0)), [(0, 1, 'psi')]))
            scoped = commit(declarations + "CLI_PACKAGES = (('app','app',0),('psi','psi',0))\n"
                            "CLI_DEPENDENCIES = {('app', 'build'): ('psi',)}\n")
            self.assertEqual(construct.scoped_graph(snapshot=repo, revision=scoped)[1:], ([], [(0, 1, 'psi')]))
            self.assertEqual(construct.scoped_graph(snapshot=repo, revision=second)[2], [])
            # A pinned plan owns the package paths and Product edges. Its
            # preparing inputs still come from the matching deployment.
            plan = repo / construct.PRODUCT_ROWS
            observed = declarations + "HOSTED_INPUTS = " + repr(construct.HOSTED_INPUTS) + "\n"
            plan.write_bytes(b'application\tomega\nedge\tomega\tsystem\tsystem\n'
                             b'package\tomega\tsource/application\npackage\tsystem\tinstalled/system\n')
            pinned = commit(observed)
            plan.unlink()
            missing = commit(observed)
            packages, product, build = construct.scoped_graph(snapshot=repo, revision=pinned)
            self.assertEqual(packages, (('omega', 'source/application', 0), ('system', 'source/library/system', 2),
                                        ('omega_language_core', 'source/library/core', 1)))
            self.assertEqual(product, [(0, 1, 'system')])
            self.assertEqual(build, [(0, 1, 'system')])
            with self.assertRaisesRegex(ValueError, 'missing hosted Product'):
                construct.scoped_graph(snapshot=repo, revision=missing)

            dynamic = commit("CLI_PACKAGES = list()\nCLI_DEPENDENCIES = {}\n")
            with self.assertRaises(ValueError):
                construct.package_graph(snapshot=repo, revision=dynamic)

    def test_deployment_uses_immutable_package_sources(self):
        with tempfile.TemporaryDirectory() as directory:
            repo = Path(directory)
            def git(*args, data=None):
                return subprocess.check_output(['git', '-C', str(repo), *args], input=data)

            git('init', '-q')
            packages = (('omega', 'source/application', 0), ('omega_language_core', 'source/library/core', 1))
            graph = repo / 'tests/bootstrap/independent/construct.py'
            graph.parent.mkdir(parents=True)
            graph.write_text(f'CLI_PACKAGES = {packages!r}\nCLI_DEPENDENCIES = {{}}\n')
            for _, root, role in packages:
                package = repo / root
                package.mkdir(parents=True)
                (package / 'main.omg').write_bytes(b'machine entry_start() {}')
                build = package / ('defaults/build.omg' if role == 1 else 'build.omg')
                build.parent.mkdir(exist_ok=True)
                build.write_bytes(b'machine build() {}')

            root = repo / packages[0][1]
            for subdir in ('independent', 'build'):
                nested = root / subdir
                nested.mkdir()
                (nested / 'main.omg').write_bytes(b'not an input')
            (root / 'independent/build.omg').write_bytes(b'')
            (root / 'product.omg').write_bytes(b'machine build() {}')
            git('add', '.')
            git('-c', 'user.name=Bootstrap', '-c', 'user.email=bootstrap@example.invalid',
                'commit', '-qm', 'frozen source')
            revision = git('rev-parse', 'HEAD').decode().strip()
            canonical, manifest = construct.compiler_input(True, snapshot=repo, revision=revision)
            self.assertEqual(manifest['packages'][0]['root'], 'source/application')
            self.assertEqual(len(manifest['units']), 2)
            self.assertEqual(len(manifest['build_units']), 3)
            self.assertNotIn(b'not an input', canonical)
            with patch.object(construct, 'CLI_PACKAGES', packages), patch.object(construct, 'CLI_DEPENDENCIES', {}):
                self.assertEqual(canonical, construct.compiler_input(True, snapshot=repo)[0])

            (root / 'main.omg').write_bytes(b'changed after approval')
            (root / 'alpha_main.omg').touch()
            # Replaying an older revision must ignore the checkout's newer Alpha entry.
            historical, _ = construct.compiler_input(True, snapshot=repo, revision=revision, target='alpha_bootstrap')
            self.assertEqual(historical, canonical)
            self.assertEqual(canonical, construct.compiler_input(True, snapshot=repo, revision=revision)[0])
            with patch.object(construct, 'CLI_PACKAGES', packages), patch.object(construct, 'CLI_DEPENDENCIES', {}):
                self.assertNotEqual(canonical, construct.compiler_input(True, snapshot=repo)[0])
            with self.assertRaises(ValueError):
                construct.compiler_input(True, snapshot=repo, revision='HEAD')

            blob = git('hash-object', '-w', '--stdin', data=b'../outside').decode().strip()
            git('update-index', '--add', '--cacheinfo', f'120000,{blob},{packages[0][1]}/link.omg')
            git('-c', 'user.name=Bootstrap', '-c', 'user.email=bootstrap@example.invalid',
                'commit', '-qm', 'linked file')
            with self.assertRaisesRegex(ValueError, 'unsupported package entry mode'):
                construct.compiler_input(True, snapshot=repo, revision=git('rev-parse', 'HEAD').decode().strip())


if __name__ == "__main__":
    unittest.main()
