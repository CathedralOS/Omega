"""Check the packet from the public whole-source adapter against actual files."""
import hashlib
from pathlib import Path
import subprocess
import tempfile
import struct
import unittest

import construct
from replay_hosted_build import selected_product_packet


class ConstructionInputTests(unittest.TestCase):
    def test_each_entry_receives_its_own_sources_and_builds(self):
        for product_cli, root in ((False, 'source/application/construction'),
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
                self.assertIn(root + '/main.omg', members)
                self.assertEqual('source/application/construction/main.omg' in members, not product_cli)
                self.assertNotIn('source/application/ocreq/main.omg', members)
                self.assertEqual('source/foundation/wire/codec.omg' in members, product_cli)
                if product_cli:
                    self.assertNotIn('source/application/product.omg', members)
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
            git('add', '.')
            git('-c', 'user.name=Bootstrap', '-c', 'user.email=bootstrap@example.invalid',
                'commit', '-qm', 'frozen source')
            revision = git('rev-parse', 'HEAD').decode().strip()
            canonical, manifest = construct.compiler_input(True, snapshot=repo, revision=revision)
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
