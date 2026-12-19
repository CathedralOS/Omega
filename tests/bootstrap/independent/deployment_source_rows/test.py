"""Exercise the hosted deployment verifier against a private immutable Git tree."""

from pathlib import Path
import struct
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from construct import encode
from deployment_origins import blob_reader, verify


def main(reader):
    main_source = b'// source larger than 64 KiB\n' + b'// comment\n' * 7000 + b'machine main() {}\n'
    build = b'machine build(builder: @mutable BuildPlan) {}\n'
    lib = b'public machine f() -> u32 { 42u32 }\n'

    def request(paths=('main.omg', 'lib.omg'), units=None, builds=None):
        products = units if units is not None else [(0, main_source), (1, lib)]
        sources = builds if builds is not None else [(0, 'build.omg', build), (1, 'build.omg', build)]
        return encode([('app', 0), ('dep', 0)], [(0, 1, 'dep')], products, 0, b'main',
                      paths=paths, build_sources=sources, build_entries=[(0, 0), (1, 1)])[0]

    wire = request()
    assert len(wire) > 65536
    with tempfile.TemporaryDirectory() as temporary:
        repo = Path(temporary)

        def git(*args, data=None):
            return subprocess.check_output(['git', '-C', str(repo), *args], input=data)

        git('init', '-q')
        git('config', 'user.name', 'Deployment test')
        git('config', 'user.email', 'deployment-test@example.invalid')
        for name, content in [('app/main.omg', main_source), ('dep/lib.omg', lib),
                              ('app/build.omg', build), ('dep/build.omg', build), ('dep/README', b'notes'),
                              ('app/subpkg/build.omg', build), ('app/subpkg/main.omg', lib),
                              ('app/build/generated.omg', lib),
                              ('source/library/core/build.omg', build),
                              ('source/library/core/defaults/build.omg', build),
                              ('source/library/core/core.omg', lib)]:
            file = repo / name
            file.parent.mkdir(parents=True, exist_ok=True)
            file.write_bytes(content)
        git('add', '.')
        git('update-index', '--chmod=+x', 'dep/lib.omg')
        git('commit', '-qm', 'snapshot')
        commit = git('rev-parse', 'HEAD').decode().strip()
        binary = b'\0\n' + b'f' * 40 + b' blob 2\nab\n\xff'
        objects = [(git('hash-object', '-w', '--stdin', data=body).strip(), body)
                   for body in (main_source, b'', binary, binary, build)]
        with blob_reader(repo) as read:
            for oid, body in objects:
                assert read(oid) == body
        for invalid in (commit.encode(), b'0' * len(commit), b'HEAD'):
            try:
                with blob_reader(repo) as read:
                    read(invalid)
            except ValueError:
                continue
            raise AssertionError(f'accepted non-blob or invalid ID {invalid!r}')

        (repo / 'app/main.omg').write_bytes(b'dirty working tree')
        assert verify(repo, commit, ['app', 'dep'], wire, reader=reader) == b'app\0dep\0'

        # Core owns its selectable defaults/build.omg even though it is a nested Build file.
        core_wire = encode([('core', 1)], [], [(0, lib)], 0, b'main', paths=('core.omg',),
                           build_sources=[(0, 'build.omg', build), (0, 'defaults/build.omg', build)],
                           build_entries=[(0, 0)])[0]
        assert verify(repo, commit, ['source/library/core'], core_wire, reader=reader) == b'source/library/core\0'

        def reject(data=wire, roots=('app', 'dep'), revision=commit):
            try:
                verify(repo, revision, roots, data, reader=reader)
            except ValueError:
                return
            raise AssertionError(f'accepted invalid deployment, roots={roots}, revision={revision}')

        core_without_default = encode([('core', 1)], [], [(0, lib)], 0, b'main', paths=('core.omg',),
                                      build_sources=[(0, 'build.omg', build)], build_entries=[(0, 0)])[0]
        reject(core_without_default, roots=('source/library/core',))
        # A root Build that the pinned Git tree owns cannot disappear into the
        # Product table even when all source bytes and names still match.
        disguised = encode([('app', 0), ('core', 1)], [], [(0, main_source), (0, build), (1, lib)],
                           0, b'main', paths=['main.omg', 'build.omg', 'core.omg'],
                           build_sources=[(1, 'build.omg', build), (1, 'defaults/build.omg', build)],
                           build_entries=[(0, 1), (1, 0)])[0]
        reject(disguised, roots=('app', 'source/library/core'))

        # A nested independent package or build/ output directory is never owned by its parent.
        reject(request(paths=('main.omg', 'subpkg/main.omg', 'lib.omg'),
                       units=[(0, main_source), (0, lib), (1, lib)]))
        reject(request(paths=('main.omg', 'build/generated.omg', 'lib.omg'),
                       units=[(0, main_source), (0, lib), (1, lib)]))

        reject(request(units=[(0, main_source + b'x'), (1, lib)]))
        reject(request(builds=[(0, 'build.omg', build + b'x'), (1, 'build.omg', build)]))
        damaged = repo / 'request.bin'
        damaged.write_bytes(wire[:-1])
        roots_out, embedding_out = repo / 'roots.bin', repo / 'embedding.epsilon'
        refused = subprocess.run([sys.executable, str(Path(__file__).resolve().parents[1] / 'deployment_origins.py'),
                                  str(repo), commit, str(damaged), str(roots_out), 'app', 'dep',
                                  '--reader', str(reader), '--embedding', str(embedding_out)], capture_output=True)
        assert refused.returncode == 1 and not refused.stdout and not roots_out.exists() and not embedding_out.exists()
        reject(request(paths=('build.omg', 'lib.omg')))
        reject(request(paths=('../f.omg', 'lib.omg')))
        for roots in [('dep', 'app'), ('app',), ('app', 'app'), ('app', 'app/child'), ('../app', 'dep')]:
            reject(roots=roots)
        reject(revision='HEAD')
        reject(revision=git('rev-parse', 'HEAD:app/main.omg').decode().strip())
        (repo / 'dep/extra.omg').write_bytes(b'public machine extra() {}')
        git('add', 'dep/extra.omg')
        git('commit', '-qm', 'extra source')
        reject(revision=git('rev-parse', 'HEAD').decode().strip())
        git('rm', '-q', 'dep/extra.omg')
        # A subdirectory without its own build.omg still belongs to the parent package.
        (repo / 'dep/sub').mkdir()
        (repo / 'dep/sub/helper.omg').write_bytes(lib)
        git('add', 'dep/sub/helper.omg')
        git('commit', '-qm', 'nested source without build')
        sub_commit = git('rev-parse', 'HEAD').decode().strip()
        reject(revision=sub_commit)
        with_sub = request(paths=('main.omg', 'lib.omg', 'sub/helper.omg'),
                           units=[(0, main_source), (1, lib), (1, lib)])
        assert verify(repo, sub_commit, ['app', 'dep'], with_sub, reader=reader) == b'app\0dep\0'
        git('rm', '-q', 'dep/sub/helper.omg')
        blob = git('hash-object', '-w', '--stdin', data=b'somewhere').decode().strip()
        git('update-index', '--add', '--cacheinfo', f'120000,{blob},dep/link')
        git('commit', '-qm', 'symlink')
        reject(revision=git('rev-parse', 'HEAD').decode().strip())

    # Preserve fallback to the unique core default only when a local root
    # Build is absent. Exercise arc endpoints using the exact same wire bytes.
    fallback = encode([('app', 0), ('core', 1)], [], [(0, b'x')], 0, b'main', paths=['main.omg'],
                      build_sources=[(1, 'defaults/build.omg', build)], build_entries=[(0, 0), (1, 0)])[0]
    assert subprocess.run([reader], input=fallback, capture_output=True).returncode == 0

    # The last Product row and the last Build row both survive publication.
    names = [f'unit{i}.omg' for i in range(14336)]
    builds = [(0, f'helper{i}.omg', b'') for i in range(2047)] + [(0, 'build.omg', b'')]
    full = encode([('app', 0)], [], [(0, b'')] * len(names), 0, b'main', paths=names,
                  build_sources=builds, build_entries=[(0, len(builds) - 1)])[0]
    observation = subprocess.run([reader], input=full, capture_output=True, check=True)
    assert observation.stdout[:4] == b'DRW2'
    owners, size = struct.unpack_from('<II', observation.stdout, 4)
    assert owners == 1 and observation.stderr == b''
    arena = full[len(full) - size:]
    sources = list(struct.iter_unpack('<5I', observation.stdout[12:]))
    assert [arena[lo:hi].decode() for _, _, _, lo, hi in sources] == names + [name for _, name, _ in builds]

    # A host must never see plausible source spans from a refused frame.
    # Add a complete extra Product row to the boundary packet. The later
    # Build entries and arena still occupy their declared spans.
    unit_end = 40 + 12 + 20 * len(names)
    over = bytearray(full[:unit_end] + full[unit_end - 20:unit_end] + full[unit_end:])
    struct.pack_into('<I', over, 16, len(names) + 1)
    bad_packets = [wire[:39], wire[:-1], wire + b'x', over]
    def replacing(offset, value):
        damaged = bytearray(wire)
        struct.pack_into('<I', damaged, offset, value)
        bad_packets.append(damaged)

    for offset, value in [(0, 1), (4, 1), (8, 0), (8, 2049), (12, 4097),
                          (16, 0), (16, 16385), (32, 0xffffffff), (36, 0), (36, 2049)]:
        replacing(offset, value)
    unit_table = 40 + 2 * 12 + 16
    build_table = unit_table + 2 * 20 + 2 * 8
    size, = struct.unpack_from('<I', wire, 32)
    for start in (unit_table, build_table):
        for offset, value in [(0, 2), (4, size), (8, size + 1), (12, size), (16, size + 1)]:
            replacing(start + offset, value)
    selections = unit_table + 2 * 20
    for offset, value in [(selections, 1), (selections + 4, 2), (selections + 4, 1),
                          (40 + 8, 4)]:
        replacing(offset, value)
    bad_packets.extend([wire.replace(b'build.omg', b'build.omx', 1),
                        fallback.replace(b'defaults/build.omg', b'defaults/build.omx')])

    def changed(packet, offset, value):
        result = bytearray(packet)
        struct.pack_into('<I', result, offset, value)
        return result

    # A valid selection at the end of the Build table cannot be replaced
    # by the first helper or a one-past-the-end index. Also exceed only
    # the Build limit by reclassifying one Product as a Build descriptor.
    bad_packets.extend([changed(full, unit_end + 4, 0),
                        changed(full, unit_end + 4, len(builds))])
    extra_build = bytearray(full[:unit_end - 20] + full[unit_end:unit_end + 8] +
                            full[unit_end - 20:unit_end] + full[unit_end + 8:])
    struct.pack_into('<I', extra_build, 16, len(names) - 1)
    struct.pack_into('<I', extra_build, 36, len(builds) + 1)
    struct.pack_into('<I', extra_build, unit_end - 16, len(builds))
    bad_packets.append(extra_build)

    # Alter only the supplier's role, introduce a second core, or select the
    # core default in a package with its own root Build.
    bad_packets.extend([changed(fallback, 40 + 12 + 8, 0), changed(fallback, 40 + 8, 1)])
    local = encode([('app', 0), ('core', 1)], [], [(0, b'x')], 0, b'main', paths=['main.omg'],
                   build_sources=[(0, 'build.omg', build), (1, 'defaults/build.omg', build)],
                   build_entries=[(0, 0), (1, 1)])[0]
    bad_packets.append(changed(local, 40 + 2 * 12 + 20 + 4, 1))

    # An installed dependency can satisfy Bundled without holding the
    # unique system role. Higher role values remain outside the format.
    ordinary = changed(wire, 40 + 12 + 8, 3)
    subprocess.run([reader], input=ordinary, capture_output=True, check=True)
    bad_packets.append(changed(ordinary, 40 + 12 + 8, 4))

    # The reader skips the edge table before reading source descriptors.
    # A complete frame at the limit must preserve their source coordinates.
    def many_edges(count):
        edges = [(0, 1, f'alias{i}') for i in range(count)]
        return encode([('app', 0), ('dep', 0)], edges, [(0, lib)], 0, b'main',
                      paths=['main.omg'], build_sources=[(0, 'build.omg', build), (1, 'build.omg', build)],
                      build_entries=[(0, 0), (1, 1)])[0]

    for count in (256, 257, 512, 513, 1024, 1025, 2048, 2049, 4096):
        packet = many_edges(count)
        accepted = subprocess.run([reader], input=packet, capture_output=True, check=True)
        assert accepted.stdout[:8] == b'DRW2' + struct.pack('<I', 2) and not accepted.stderr
        rows = list(struct.iter_unpack('<5I', accepted.stdout[12:]))
        assert [row[0] for row in rows] == [0, 0, 1]
        arena = packet[-struct.unpack_from('<I', packet, 32)[0]:]
        assert arena[rows[0][1]:rows[0][2]] == lib

    try:
        many_edges(4097)
    except ValueError as error:
        assert 'capacity exceeded' in str(error)
    else:
        raise AssertionError('captured 4097 dependencies')
    oversized = subprocess.run([reader], input=changed(packet, 12, 4097), capture_output=True)
    assert oversized.returncode == 1 and not oversized.stdout and b'unsupported deployment header' in oversized.stderr

    # The final package supplies both the Product and a local Build. Every
    # other requester uses the unique core default, including requesters beyond the old 1024-package limit.
    def many_packages(count):
        packages = [('core', 1)] + [(f'dep{index}', 0) for index in range(1, count)]
        return encode(packages, [], [(count - 1, lib)], 0, b'main', paths=['main.omg'],
                      build_sources=[(0, 'defaults/build.omg', build), (count - 1, 'build.omg', build)],
                      build_entries=[(index, 0) for index in range(count - 1)] + [(count - 1, 1)])[0]

    for count in (64, 65, 128, 129, 512, 513, 1024, 1025, 2048):
        packet = many_packages(count)
        accepted = subprocess.run([reader], input=packet, capture_output=True, check=True)
        assert accepted.stdout[:8] == b'DRW2' + struct.pack('<I', count) and not accepted.stderr
        rows = list(struct.iter_unpack('<5I', accepted.stdout[12:]))
        assert [row[0] for row in rows] == [count - 1, 0, count - 1]
        last_selection = 40 + count * 12 + 20 + (count - 1) * 8
        bad_packets.extend([changed(packet, last_selection, 0),
                            changed(packet, last_selection + 4, 0),
                            changed(packet, last_selection + 4, 2)])

    try:
        many_packages(2049)
    except ValueError as error:
        assert 'capacity exceeded' in str(error)
    else:
        raise AssertionError('captured 2049 packages')
    oversized = subprocess.run([reader], input=changed(packet, 8, 2049), capture_output=True)
    assert oversized.returncode == 1 and not oversized.stdout and b'unsupported deployment header' in oversized.stderr

    for packet in bad_packets:
        result = subprocess.run([reader], input=packet, capture_output=True)
        assert result.returncode == 1 and result.stdout == b'' and result.stderr, result
    print(f'immutable Git bytes and inventories checked; {len(bad_packets)} malformed frames refused without source spans')


if __name__ == '__main__':
    main(Path(sys.argv[1]).resolve())
