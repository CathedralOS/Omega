"""Check the packet from the public whole-source adapter against actual files."""
import hashlib
import struct
import unittest

import construct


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
                self.assertNotIn('source/application/selfhost/main.omg', members)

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
