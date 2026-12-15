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
    def test_deployment_purposes_keep_the_same_guest_and_roots(self):
        import whole_request
        from independent.process_domain import epsilon_literal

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
        from independent.process_domain import epsilon_literal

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
        wire, manifest = construct.compiler_input()
        unit = manifest['units'][0]
        observation = b'\0' + struct.pack('<II', 1, unit['start'] + 1)
        _, report = construct.construction_observation(observation, wire, manifest)
        [site] = report['reported_source_locations']
        self.assertEqual((site['kind'], site['path'], site['byte']), ('Product', unit['path'], 1))
        short = b'\0' + struct.pack('<I', 3)
        self.assertEqual(construct.construction_observation(short, wire, manifest), (b'', {'epsilon_exit': 3}))

    def test_each_entry_receives_its_own_sources_and_builds(self):
        for product_cli, root in ((False, 'bootstrap/omega/construction'),
                                  (True, 'source/application')):
            with self.subTest(root=root):
                packet, manifest = construct.compiler_input(True, product_cli=product_cli)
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
                self.assertEqual('bootstrap/omega/construction/main.omg' in members, not product_cli)
                self.assertNotIn('source/application/ocreq/main.omg', members)
                self.assertEqual('source/foundation/wire/codec.omg' in members, product_cli)
                if product_cli:
                    self.check_hosted_path_edges(packet, manifest, buffer)
                    self.assertNotIn('source/application/product.omg', members)
                    # A nested build.omg would hide the command handlers from the CLI package.
                    self.assertIn('source/application/commands/build_command.omg', members)
                    self.assertIn('source/application/commands/source.omg', members)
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
        registration = re.compile(
            rb'(?m)^[ \t]*(?:_|let\s+\w+\s*:\s*DependencyRegistration)\s*=\s*'
            rb'Build::dependency\(\s*builder,\s*\|dependency\|::from_source\(\s*'
            rb'Source::Path\s*\{\s*location:\s*"([^"]+)"')
        packages = manifest['packages']
        roots = {package['root']: index for index, package in enumerate(packages)}
        package_count, edge_count = struct.unpack_from('<II', packet, 8)
        first = 40 + 12 * package_count
        rows = struct.iter_unpack('<4I', packet[first:first + 16 * edge_count])
        edges = {(owner, target, buffer[start:end].decode()) for owner, target, start, end in rows}
        for row in manifest['build_units']:
            owner = row['supplier']
            root = packages[owner]['root']
            source = buffer[row['source_start']:row['source_end']]
            for location in registration.findall(source):
                path = posixpath.normpath(posixpath.join(root, location.decode()))
                with self.subTest(requester=root, dependency=path):
                    self.assertTrue(path in roots, f'{root} missing dependency package {path}')
                    target = roots[path]
                    name = packages[target]['name']
                    self.assertTrue((owner, target, name) in edges, f'{root} missing direct edge to {name}')

    def test_replay_checks_the_encoded_package_and_edge_rows(self):
        packet, manifest = construct.compiler_input(True)
        packages, edges = construct.package_graph(False)
        plan = [('package', name, 'installed/system' if role == 2 else root)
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
        packet, manifest = construct.compiler_input(True, product_cli=True)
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
        packages, edges = construct.package_graph(True)
        application = next(index for index, (name, _, _) in enumerate(packages) if name == 'omega')
        reached = set()
        pending = [application]
        while pending:
            owner = pending.pop()
            if owner not in reached:
                reached.add(owner)
                pending.extend(target for requester, target, _ in edges if requester == owner)
        # Core is supplied implicitly. The bundled system library still needs an edge.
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
            self.assertEqual(construct.package_graph(True, snapshot=repo, revision=first),
                             ((('app', 'app', 0),), []))
            self.assertEqual(construct.package_graph(True, snapshot=repo, revision=second),
                             ((('app', 'app', 0), ('psi', 'psi', 0)), [(0, 1, 'psi')]))
            dynamic = commit("CLI_PACKAGES = list()\nCLI_DEPENDENCIES = {}\n")
            with self.assertRaises(ValueError):
                construct.package_graph(True, snapshot=repo, revision=dynamic)

    def test_deployment_uses_immutable_package_sources(self):
        with tempfile.TemporaryDirectory() as directory:
            repo = Path(directory)
            def git(*args, data=None):
                return subprocess.check_output(['git', '-C', str(repo), *args], input=data)

            git('init', '-q')
            for _, root, role in construct.CONSTRUCTION_PACKAGES:
                package = repo / root
                package.mkdir(parents=True)
                (package / 'main.omg').write_bytes(b'machine entry_start() {}')
                build = package / ('defaults/build.omg' if role == 1 else 'build.omg')
                build.parent.mkdir(exist_ok=True)
                build.write_bytes(b'machine build() {}')

            root = repo / construct.CONSTRUCTION_PACKAGES[0][1]
            for subdir in ('independent', 'build'):
                nested = root / subdir
                nested.mkdir()
                (nested / 'main.omg').write_bytes(b'not an input')
            (root / 'independent/build.omg').write_bytes(b'')
            old = repo / 'source/application/construction'
            old.parent.mkdir(parents=True)
            root.rename(old)
            git('add', '.')
            git('-c', 'user.name=Bootstrap', '-c', 'user.email=bootstrap@example.invalid',
                'commit', '-qm', 'before constructor move')
            previous = git('rev-parse', 'HEAD').decode().strip()
            git('mv', str(old), str(root))
            git('-c', 'user.name=Bootstrap', '-c', 'user.email=bootstrap@example.invalid',
                'commit', '-qm', 'frozen source')
            revision = git('rev-parse', 'HEAD').decode().strip()
            canonical, manifest = construct.compiler_input(True, snapshot=repo, revision=revision)
            replay, historical = construct.compiler_input(True, snapshot=repo, revision=previous)
            self.assertEqual(historical['packages'][0]['root'], 'source/application/construction')
            self.assertEqual(manifest['packages'][0]['root'], 'bootstrap/omega/construction')
            self.assertEqual(replay, canonical)
            self.assertEqual(canonical, construct.compiler_input(True, snapshot=repo)[0])
            self.assertEqual(len(manifest['units']), 4)
            self.assertEqual(len(manifest['build_units']), 4)
            self.assertNotIn(b'not an input', canonical)

            graph = repo / construct.CONSTRUCTION_DEPENDENCIES
            graph.parent.mkdir(parents=True)
            graph.write_bytes((construct.ROOT / construct.CONSTRUCTION_DEPENDENCIES).read_bytes())
            changed, current = construct.compiler_input(True, snapshot=repo)
            self.assertEqual([row['name'] for row in current['packages']],
                             ['omega_construction', 'system', 'omega_language_core'])
            self.assertNotEqual(changed, canonical)

            (root / 'main.omg').write_bytes(b'changed after approval')
            (root / 'extra.omg').touch()
            self.assertEqual(canonical, construct.compiler_input(True, snapshot=repo, revision=revision)[0])
            self.assertNotEqual(canonical, construct.compiler_input(True, snapshot=repo)[0])
            with self.assertRaises(ValueError):
                construct.compiler_input(True, snapshot=repo, revision='HEAD')

            blob = git('hash-object', '-w', '--stdin', data=b'../outside').decode().strip()
            git('update-index', '--add', '--cacheinfo', f'120000,{blob},{construct.CONSTRUCTION_PACKAGES[0][1]}/link.omg')
            git('-c', 'user.name=Bootstrap', '-c', 'user.email=bootstrap@example.invalid',
                'commit', '-qm', 'linked file')
            with self.assertRaisesRegex(ValueError, 'unsupported package entry mode'):
                construct.compiler_input(True, snapshot=repo, revision=git('rev-parse', 'HEAD').decode().strip())


class GenerationBehaviorTests(unittest.TestCase):
    def test_previous_compiler_requires_a_reproduced_tape_and_both_self_builds(self):
        import whole_rebuild as rebuild

        first, fixed = b'first tape', b'reproduced tape'
        packet = construct.digest(b'earlier packet')

        def signed(name, tape):
            return b'seed:' + name.encode() + b':' + tape

        builds = [
            dict(stage=f'omega-{number}-self-build', runner_sha256=construct.digest(signed(f'omega-{number}', tape)),
                 input_sha256=packet, exit=0, stdout_bytes=len(fixed), stdout_sha256=construct.digest(fixed),
                 stderr_bytes=0, stderr_sha256=construct.digest(b''))
            for number, tape in enumerate((first, fixed), 1)
        ]
        prior = dict(verified=True, input_sha256=packet, first_tape_sha256=construct.digest(first),
                     reproduced_tape_sha256=construct.digest(fixed), stages=builds)

        def stamp(tape, path):
            path.write_bytes(signed(path.name, tape.read_bytes()))

        with tempfile.TemporaryDirectory() as temp, patch.dict(rebuild.constructor, stamp_constructor=stamp):
            root = Path(temp)
            previous = root / 'previous'
            previous.mkdir()

            def load(report, tapes=(first, fixed, fixed)):
                (previous / 'result.json').write_text(json.dumps(report))
                for number, tape in enumerate(tapes, 1):
                    (previous / f'omega-{number}.tape').write_bytes(tape)
                return rebuild.previous_compiler(previous, root)

            runner, identity = load(prior)
            self.assertEqual(runner.read_bytes(), signed('omega-2', fixed))
            self.assertEqual(runner.with_suffix('.tape').read_bytes(), fixed)
            for name in ('omega-1', 'omega-2'):
                self.assertFalse((root / name).exists())
                self.assertFalse((root / (name + '.tape')).exists())
            self.assertEqual(identity['runner_sha256'], builds[1]['runner_sha256'])
            self.assertEqual(identity['previous_report_sha256'], construct.digest((previous / 'result.json').read_bytes()))
            self.assertEqual(identity['previous_input_sha256'], packet)
            self.assertEqual(identity['previous_tape_sha256'], construct.digest(fixed))

            for field, value in (
                ('verified', 1), ('verified', False), ('first_tape_sha256', packet),
                ('reproduced_tape_sha256', packet), ('input_sha256', None), ('input_sha256', 'g' * 64),
                ('stages', [None]), ('stages', builds[1:]), ('stages', builds[::-1]),
                ('stages', builds + [builds[1]]), ('stages', builds + [dict(stage='extra')]),
            ):
                with self.subTest(field=field, value=value), self.assertRaises(ValueError):
                    load({**prior, field: value})
            for number in (0, 1):
                for field, value in (
                    ('runner_sha256', packet), ('input_sha256', construct.digest(b'other')),
                    ('exit', 1), ('exit', False), ('stdout_bytes', 0), ('stdout_sha256', packet),
                    ('stderr_bytes', 1), ('stderr_sha256', packet),
                ):
                    changed = builds.copy()
                    changed[number] = {**changed[number], field: value}
                    with self.subTest(number=number, field=field), self.assertRaises(ValueError):
                        load({**prior, 'stages': changed})
            for tapes in ((fixed, fixed, fixed), (first, first, fixed), (first, fixed, first),
                          (first, first, first), (b'', fixed, fixed), (first, b'', b'')):
                with self.subTest(tapes=tapes), self.assertRaises(ValueError):
                    load(prior, tapes)

    def test_replay_binds_the_original_native_constructor_observation(self):
        import whole_rebuild as rebuild

        tape = b'first tape'
        packet = construct.digest(b'input')
        runner = construct.digest(b'constructor')
        report = dict(input_sha256=packet, source_revision='a' * 40, closed_set_version=2,
                      units=3, build_units=1, epsilon_compiler_sha256=runner,
                      first_generation=dict(route='constructor', runner_sha256=runner))
        stage = dict(stage='build-omega-1', runner_sha256=runner, input_sha256=packet,
                     exit=0, epsilon_exit=0, stdout_bytes=5 + len(tape),
                     stdout_sha256=construct.digest(bytes(5) + tape),
                     stderr_bytes=0, stderr_sha256=construct.digest(b''))
        prior = dict(report, verified=True, first_tape_sha256=construct.digest(tape), stages=[stage])
        rebuild.verify_rebuild(prior, report, tape)
        for field, replacement in (
            ('verified', 1), ('verified', False), ('input_sha256', runner),
            ('first_generation', dict(route='direct-delta', runner_sha256=runner)),
            ('epsilon_compiler_sha256', packet), ('source_revision', 'b' * 40),
            ('units', 4), ('build_units', True), ('closed_set_version', 1),
            ('first_tape_sha256', packet), ('stages', []), ('stages', [None]),
        ):
            with self.subTest(field=field), self.assertRaises(ValueError):
                rebuild.verify_rebuild({**prior, field: replacement}, report, tape)
        for field, replacement in (
            ('stage', 'omega-1-return-42'), ('runner_sha256', packet), ('input_sha256', runner),
            ('exit', False), ('exit', 1), ('epsilon_exit', 2), ('stdout_bytes', len(tape)),
            ('stdout_sha256', construct.digest(tape)), ('stderr_bytes', 1), ('stderr_sha256', runner),
        ):
            with self.subTest(stage=field), self.assertRaises(ValueError):
                changed = dict(prior, stages=[{**stage, field: replacement}])
                rebuild.verify_rebuild(changed, report, tape)
        with self.assertRaises(ValueError):
            rebuild.verify_rebuild(prior, report, tape + b'changed')

    def test_individually_valid_refusals_must_agree(self):
        import whole_rebuild as rebuild

        cases = [case for case in rebuild.compiler_cases([]) if case[0] == 'wrong-return-type']
        self.assertEqual(len(cases), 1)
        first = rebuild.check_compiler(None, Path('omega-1'), lambda *_: (247, b''), cases)
        for status, output, message in (
            (249, b'', 'differs from generation one'),
            (247, b'partial', 'wrote 7 bytes'),
            (253, b'', 'exited 253'),
        ):
            with self.subTest(status=status, output=output), self.assertRaisesRegex(ValueError, message):
                rebuild.check_compiler(None, Path('omega-2'), lambda *_: (status, output), cases, first)

    def test_equal_program_results_do_not_hide_different_compiler_outputs(self):
        from unittest.mock import patch
        import whole_rebuild as rebuild

        cases = rebuild.compiler_cases([])[:1]

        def run(runner, packet, label):
            return (42, b'') if label.endswith('-run') else (0, runner.name.encode())

        with patch.object(rebuild, 'executable', return_value=Path('program')):
            first = rebuild.check_compiler(None, Path('omega-1'), run, cases)
            with self.assertRaisesRegex(ValueError, 'return-42.*differs from generation one'):
                rebuild.check_compiler(None, Path('omega-2'), run, cases, first)

    def test_shared_cases_require_construction_status_and_execution(self):
        from unittest.mock import patch
        import whole_rebuild as rebuild

        cases = rebuild.compiler_cases(list(rebuild.CONSTRUCTION_REFUSALS))
        entries = {row[0]: row for row in cases}
        self.assertEqual(len(entries), len(cases))
        self.assertEqual(entries['cast_operands-unit'][3], (249,))
        self.assertEqual(entries['boolean_values-zero'][3], (249,))
        self.assertEqual(entries['boolean_arguments-zero'][3], (249,))
        self.assertEqual(entries['byte_arguments-literal-over'][3], (249,))
        self.assertEqual(entries['scalar_constants-word-byte-cast'][3], (249,))
        self.assertEqual(entries['byte_literals-over-local'][3], (249,))
        self.assertEqual(entries['word_literal_overflow-over-word'][3], (246,))
        self.assertEqual(entries['blocking_calls-direct-missing'][3], (247,))
        self.assertEqual(entries['construction_codegen-subject-needs-console'][3], (247,))
        self.assertEqual(entries['directory_aliases-repeated-alias-in-second-file'][3], (248,))
        self.assertEqual(entries['directory_aliases-same-alias-independent-files'][2], 42)
        program = next(row for row in cases if row[0].startswith('byte_literals-') and row[2] is not None)

        def run(runner, packet, label):
            return (program[2], b'extra') if label.endswith('-run') else (0, b'tape')

        with patch.object(rebuild, 'executable', return_value=Path('program')):
            with self.assertRaisesRegex(ValueError, 'silently'):
                rebuild.check_compiler(None, Path('omega-1'), run, [program])
