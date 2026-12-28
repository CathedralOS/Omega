// Unit tests for `private_filesystem` covering file I/O, directory enumeration,
// permissions, symlink canonicalization, and Darwin LP64 record layouts.
use super::{KernelOperand as K, LinuxFilesystemOperation as Op, PrivateLinuxFilesystem};
use crate::host_filesystem::LINUX_AT_FDCWD;
use std::ffi::CString;

fn path(text: &str) -> CString {
    CString::new(text).expect("test paths have no NUL")
}

fn open(fs: &mut PrivateLinuxFilesystem, name: &str, flags: i64) -> i64 {
    let name = path(name);
    fs.call(
        Op::Openat,
        &mut [
            K::Directory(LINUX_AT_FDCWD),
            K::Path(&name),
            K::Value(flags),
            K::Value(0o644),
        ],
    )
}

#[test]
fn written_bytes_read_back_and_state_starts_empty() {
    let mut fs = PrivateLinuxFilesystem::new();
    assert_eq!(open(&mut fs, "/notes.txt", 0), -2);
    let fd = open(&mut fs, "/notes.txt", 0o1101);
    assert_eq!(fd, 3, "the lowest descriptor after the modeled streams");
    assert_eq!(fs.write(fd as i32, b"hello"), 5);
    assert_eq!(fs.close(fd as i32), 0);
    let fd = open(&mut fs, "notes.txt", 0);
    let mut buffer = [0u8; 16];
    assert_eq!(fs.read(fd as i32, &mut buffer), 5);
    assert_eq!(&buffer[..5], b"hello");
    assert_eq!(PrivateLinuxFilesystem::new().nodes.len(), 1);
}

#[test]
fn directories_enumerate_and_refuse_removal_while_populated() {
    let mut fs = PrivateLinuxFilesystem::new();
    let dir = path("/data");
    assert_eq!(
        fs.call(
            Op::Mkdirat,
            &mut [K::Directory(LINUX_AT_FDCWD), K::Path(&dir), K::Value(0o777)]
        ),
        0
    );
    let fd = open(&mut fs, "/data/a", 0o101);
    fs.close(fd as i32);
    assert_eq!(
        fs.call(
            Op::Unlinkat,
            &mut [K::Directory(LINUX_AT_FDCWD), K::Path(&dir), K::Value(0x200)]
        ),
        -39
    );
    let fd = open(&mut fs, "/data", 0o200000);
    let mut buffer = [0u8; 256];
    let written = fs.call(
        Op::Getdents64,
        &mut [K::Descriptor(fd as i32), K::OutputView(&mut buffer)],
    );
    assert_eq!(written, 72, "`.`, `..` and `a`, 24 bytes each");
    assert_eq!(&buffer[67..68], b"a");
    let mut stat = [0u8; 144];
    assert_eq!(
        fs.call(
            Op::Fstat,
            &mut [K::Descriptor(fd as i32), K::Output(&mut stat)]
        ),
        0
    );
    assert_eq!(
        u32::from_le_bytes(stat[24..28].try_into().unwrap()),
        0o040755
    );
    assert_eq!(fs.close(fd as i32), 0);
    assert!(
        open(&mut fs, "/data/a", 0) >= 0,
        "closing a listing keeps its directory"
    );
}

#[test]
fn nested_file_metadata_reports_its_length() {
    let mut fs = PrivateLinuxFilesystem::new();
    for directory in ["/notes", "/notes/current"] {
        let directory = path(directory);
        assert_eq!(
            fs.call(
                Op::Mkdirat,
                &mut [
                    K::Directory(LINUX_AT_FDCWD),
                    K::Path(&directory),
                    K::Value(0o755)
                ]
            ),
            0
        );
    }
    let fd = open(&mut fs, "/notes/current/a.txt", 0o1101 | 0o2000000);
    assert_eq!(fs.write(fd as i32, b"alpha"), 5);
    assert_eq!(fs.close(fd as i32), 0);
    let file = path("/notes/current/a.txt");
    let mut stat = [0u8; 144];
    assert_eq!(
        fs.call(
            Op::Newfstatat,
            &mut [
                K::Directory(LINUX_AT_FDCWD),
                K::Path(&file),
                K::Output(&mut stat),
                K::Value(0)
            ]
        ),
        0
    );
    assert_eq!(i64::from_le_bytes(stat[48..56].try_into().unwrap()), 5);
}

#[test]
fn readonly_files_refuse_writing_opens() {
    let mut fs = PrivateLinuxFilesystem::new();
    let fd = open(&mut fs, "/locked", 0o101);
    assert_eq!(
        fs.call(Op::Fchmod, &mut [K::Descriptor(fd as i32), K::Value(0o444)]),
        0
    );
    fs.close(fd as i32);
    assert_eq!(open(&mut fs, "/locked", 1), -13);
}

#[test]
fn realpath_resolves_dots_symlinks_and_errors() {
    let mut fs = PrivateLinuxFilesystem::new();
    let dir = path("/sub");
    assert_eq!(
        fs.call(
            Op::Mkdirat,
            &mut [K::Directory(LINUX_AT_FDCWD), K::Path(&dir), K::Value(0o755)]
        ),
        0
    );
    let fd = open(&mut fs, "/sub/note.txt", 0o101);
    assert_eq!(fs.close(fd as i32), 0);
    let target = path("sub/note.txt");
    let link = path("/alias");
    assert_eq!(
        fs.call(
            Op::Symlinkat,
            &mut [
                K::Path(&target),
                K::Directory(LINUX_AT_FDCWD),
                K::Path(&link),
            ]
        ),
        0
    );
    assert_eq!(
        fs.realpath(b"/sub/../sub/./note.txt"),
        Ok(b"/sub/note.txt".to_vec())
    );
    assert_eq!(fs.realpath(b"alias"), Ok(b"/sub/note.txt".to_vec()));
    assert_eq!(fs.realpath(b"/"), Ok(b"/".to_vec()));
    assert_eq!(fs.realpath(b"/missing"), Err(super::ENOENT));
    assert_eq!(fs.realpath(b"/sub/note.txt/"), Err(super::ENOTDIR));

    let loop_a = path("/loop_a");
    let loop_b = path("/loop_b");
    assert_eq!(
        fs.call(
            Op::Symlinkat,
            &mut [
                K::Path(&loop_b),
                K::Directory(LINUX_AT_FDCWD),
                K::Path(&loop_a)
            ]
        ),
        0
    );
    assert_eq!(
        fs.call(
            Op::Symlinkat,
            &mut [
                K::Path(&loop_a),
                K::Directory(LINUX_AT_FDCWD),
                K::Path(&loop_b)
            ]
        ),
        0
    );
    assert_eq!(fs.realpath(b"/loop_a"), Err(super::ELOOP));
}

#[test]
fn darwin_stat_and_getdirentries64_encode_lp64_layouts() {
    let mut fs = PrivateLinuxFilesystem::new();
    fs.select_darwin();
    let fd = open(&mut fs, "/hello.txt", 0o101);
    assert_eq!(fs.write(fd as i32, b"omega"), 5);
    let mut stat = [0u8; 144];
    assert_eq!(
        fs.call(
            Op::Fstat,
            &mut [K::Descriptor(fd as i32), K::Output(&mut stat)]
        ),
        0
    );
    assert_eq!(i64::from_le_bytes(stat[96..104].try_into().unwrap()), 5);
    assert_eq!(
        u16::from_le_bytes(stat[4..6].try_into().unwrap()) & 0o170000,
        0o100000
    );
    assert_eq!(fs.close(fd as i32), 0);

    let dir_fd = open(&mut fs, "/", 0);
    let mut entries = [0u8; 256];
    let (written, next_pos) = fs.getdirentries64(dir_fd as i32, &mut entries).unwrap();
    assert!(written > 0);
    assert_eq!(next_pos, 3); // `.`, `..`, `hello.txt`
    assert_eq!(fs.close(dir_fd as i32), 0);
}

#[test]
fn resize_symlink_and_directory_offset_bounds_reject_overflow_and_oversized_inputs() {
    let mut fs = PrivateLinuxFilesystem::new();
    let seed_fd = open(&mut fs, "/seed.txt", 0o101) as i32;
    assert_eq!(fs.write(seed_fd, b"12345678"), 8);
    assert_eq!(fs.close(seed_fd), 0);

    let target_fd = open(&mut fs, "/target.txt", 0o101) as i32;
    // Extreme ftruncate and pwrite64 lengths must return EFBIG without overflowing `stored`.
    assert_eq!(
        fs.call(
            Op::Ftruncate,
            &mut [K::Descriptor(target_fd), K::Value(i64::MAX)]
        ),
        -super::EFBIG
    );
    assert_eq!(
        fs.call(
            Op::Pwrite64,
            &mut [
                K::Descriptor(target_fd),
                K::InputView(b"x"),
                K::Value(i64::MAX - 1)
            ]
        ),
        -super::EFBIG
    );
    assert_eq!(fs.close(target_fd), 0);

    // Oversized symlink targets (>= PATH_MAX) must fail with ENAMETOOLONG.
    let huge_target = CString::new(vec![b'a'; super::PATH_MAX]).unwrap();
    let link_name = path("/too_long");
    assert_eq!(
        fs.call(
            Op::Symlinkat,
            &mut [
                K::Path(&huge_target),
                K::Directory(LINUX_AT_FDCWD),
                K::Path(&link_name)
            ]
        ),
        -super::ENAMETOOLONG
    );

    // Seeking a directory to `i64::MAX` must cleanly report EOF without overflowing position.
    let dir_fd = open(&mut fs, "/", 0) as i32;
    assert_eq!(
        fs.call(
            Op::Lseek,
            &mut [K::Descriptor(dir_fd), K::Value(i64::MAX), K::Value(0)]
        ),
        i64::MAX
    );
    let mut entries = [0u8; 128];
    assert_eq!(
        fs.call(
            Op::Getdents64,
            &mut [K::Descriptor(dir_fd), K::OutputView(&mut entries)]
        ),
        0
    );
    assert_eq!(fs.getdirentries64(dir_fd, &mut entries), Ok((0, i64::MAX)));
    assert_eq!(fs.close(dir_fd), 0);
}

#[test]
fn trailing_slash_symlink_mutations_preserve_directory_tree_and_refuse_dangling_creation() {
    let mut fs = PrivateLinuxFilesystem::new();
    for directory in ["/sub", "/sub/target_dir", "/src_dir"] {
        let directory = path(directory);
        assert_eq!(
            fs.call(
                Op::Mkdirat,
                &mut [
                    K::Directory(LINUX_AT_FDCWD),
                    K::Path(&directory),
                    K::Value(0o755),
                ],
            ),
            0
        );
    }
    let dir_target = path("/sub/target_dir");
    let dir_link = path("/dir_link");
    assert_eq!(
        fs.call(
            Op::Symlinkat,
            &mut [
                K::Path(&dir_target),
                K::Directory(LINUX_AT_FDCWD),
                K::Path(&dir_link),
            ],
        ),
        0
    );

    // `unlinkat` and `renameat` with a trailing slash on a symlink to a
    // directory must fail with ENOTDIR instead of unlinking the symlink and
    // freeing or aliasing the target directory.
    let dir_link_slash = path("/dir_link/");
    let destination = path("/dest");
    let source_dir = path("/src_dir");
    assert_eq!(
        fs.call(
            Op::Unlinkat,
            &mut [
                K::Directory(LINUX_AT_FDCWD),
                K::Path(&dir_link_slash),
                K::Value(super::AT_REMOVEDIR),
            ],
        ),
        -super::ENOTDIR
    );
    assert_eq!(
        fs.call(
            Op::Renameat,
            &mut [
                K::Directory(LINUX_AT_FDCWD),
                K::Path(&dir_link_slash),
                K::Directory(LINUX_AT_FDCWD),
                K::Path(&destination),
            ],
        ),
        -super::ENOTDIR
    );
    assert_eq!(
        fs.call(
            Op::Renameat,
            &mut [
                K::Directory(LINUX_AT_FDCWD),
                K::Path(&source_dir),
                K::Directory(LINUX_AT_FDCWD),
                K::Path(&dir_link_slash),
            ],
        ),
        -super::ENOTDIR
    );

    // Both the symlink and the target directory must remain intact, and
    // `newfstatat("dir_link/", AT_SYMLINK_NOFOLLOW)` must still resolve to
    // the directory while `openat("dir_link/", O_NOFOLLOW)` fails with ELOOP.
    let mut link_target_buffer = [0u8; 64];
    let link_len = fs.call(
        Op::Readlinkat,
        &mut [
            K::Directory(LINUX_AT_FDCWD),
            K::Path(&dir_link),
            K::OutputView(&mut link_target_buffer),
        ],
    );
    assert_eq!(link_len, dir_target.to_bytes().len() as i64);
    let mut stat = [0u8; 144];
    assert_eq!(
        fs.call(
            Op::Newfstatat,
            &mut [
                K::Directory(LINUX_AT_FDCWD),
                K::Path(&dir_link_slash),
                K::Output(&mut stat),
                K::Value(super::AT_SYMLINK_NOFOLLOW),
            ],
        ),
        0
    );
    assert_eq!(
        u32::from_le_bytes(stat[24..28].try_into().unwrap()) & 0o170000,
        super::S_IFDIR
    );
    assert_eq!(open(&mut fs, "/dir_link/", 0o400000), -super::ELOOP);
    assert_eq!(
        open(&mut fs, "/sub/target_dir", super::O_TRUNC),
        -super::EISDIR
    );

    // Positive controls on real directories with trailing slashes.
    let source_dir_slash = path("/src_dir/");
    let moved_dir_slash = path("/moved_dir/");
    assert_eq!(
        fs.call(
            Op::Renameat,
            &mut [
                K::Directory(LINUX_AT_FDCWD),
                K::Path(&source_dir_slash),
                K::Directory(LINUX_AT_FDCWD),
                K::Path(&moved_dir_slash),
            ],
        ),
        0
    );
    assert_eq!(
        fs.call(
            Op::Unlinkat,
            &mut [
                K::Directory(LINUX_AT_FDCWD),
                K::Path(&moved_dir_slash),
                K::Value(super::AT_REMOVEDIR),
            ],
        ),
        0
    );

    // Dangling symlink with trailing slash must not create its target.
    let seed_fd = open(&mut fs, "/seed", super::O_CREAT | super::O_WRONLY) as i32;
    assert_eq!(fs.close(seed_fd), 0);
    let seed = path("/seed");
    let missing_target = path("/missing");
    let dangling = path("/dangling");
    let dangling_slash = path("/dangling/");
    assert_eq!(
        fs.call(
            Op::Symlinkat,
            &mut [
                K::Path(&missing_target),
                K::Directory(LINUX_AT_FDCWD),
                K::Path(&dangling),
            ],
        ),
        0
    );
    assert_eq!(
        open(&mut fs, "/dangling/", super::O_CREAT | super::O_WRONLY),
        -super::EISDIR
    );
    assert_eq!(
        open(
            &mut fs,
            "/dangling/",
            super::O_CREAT | super::O_EXCL | super::O_WRONLY
        ),
        -super::EEXIST
    );
    assert_eq!(
        fs.call(
            Op::Mkdirat,
            &mut [
                K::Directory(LINUX_AT_FDCWD),
                K::Path(&dangling_slash),
                K::Value(0o755),
            ],
        ),
        -super::EEXIST
    );
    assert_eq!(
        fs.call(
            Op::Linkat,
            &mut [
                K::Directory(LINUX_AT_FDCWD),
                K::Path(&seed),
                K::Directory(LINUX_AT_FDCWD),
                K::Path(&dangling_slash),
                K::Value(0),
            ],
        ),
        -super::ENOTDIR
    );
    assert_eq!(
        fs.call(
            Op::Symlinkat,
            &mut [
                K::Path(&seed),
                K::Directory(LINUX_AT_FDCWD),
                K::Path(&dangling_slash),
            ],
        ),
        -super::ENOTDIR
    );
    assert_eq!(open(&mut fs, "/missing", 0), -super::ENOENT);

    // Non-existent destinations with trailing slashes must be refused by
    // `linkat` and `symlinkat`, and `openat` on a file with `O_NOFOLLOW` and a
    // trailing slash must fail with ENOTDIR.
    let new_link_slash = path("/new_link/");
    assert_eq!(
        fs.call(
            Op::Linkat,
            &mut [
                K::Directory(LINUX_AT_FDCWD),
                K::Path(&seed),
                K::Directory(LINUX_AT_FDCWD),
                K::Path(&new_link_slash),
                K::Value(0),
            ],
        ),
        -super::ENOENT
    );
    assert_eq!(
        fs.call(
            Op::Symlinkat,
            &mut [
                K::Path(&seed),
                K::Directory(LINUX_AT_FDCWD),
                K::Path(&new_link_slash),
            ],
        ),
        -super::ENOENT
    );
    assert_eq!(open(&mut fs, "/seed/", 0o400000), -super::ENOTDIR);

    // Positive control: `O_CREAT` through a dangling symlink without a trailing
    // slash still creates the target file.
    let created = open(&mut fs, "/dangling", super::O_CREAT | super::O_WRONLY) as i32;
    assert!(created >= 3);
    assert_eq!(fs.write(created, b"ok"), 2);
    assert_eq!(fs.close(created), 0);
    assert_eq!(
        fs.file_bytes(b"/missing", 16).unwrap(),
        Some(b"ok".to_vec())
    );
}

#[test]
fn unlinked_open_directory_refuses_new_entries_and_prevents_capacity_leaks() {
    let mut fs = PrivateLinuxFilesystem::new();
    let ephemeral = path("/ephemeral");
    assert_eq!(
        fs.call(
            Op::Mkdirat,
            &mut [
                K::Directory(LINUX_AT_FDCWD),
                K::Path(&ephemeral),
                K::Value(0o755),
            ],
        ),
        0
    );
    let seed_fd = open(&mut fs, "/seed", super::O_CREAT | super::O_WRONLY) as i32;
    assert_eq!(fs.write(seed_fd, b"payload"), 7);
    assert_eq!(fs.close(seed_fd), 0);

    let dir_fd = open(&mut fs, "/ephemeral", 0o200000) as i32;
    assert!(dir_fd >= 3);
    assert_eq!(
        fs.call(
            Op::Unlinkat,
            &mut [
                K::Directory(LINUX_AT_FDCWD),
                K::Path(&ephemeral),
                K::Value(super::AT_REMOVEDIR),
            ],
        ),
        0
    );

    let child = path("child");
    let seed = path("/seed");
    assert_eq!(
        fs.call(
            Op::Openat,
            &mut [
                K::Directory(dir_fd),
                K::Path(&child),
                K::Value(super::O_CREAT | super::O_WRONLY),
                K::Value(0o644),
            ],
        ),
        -super::ENOENT
    );
    assert_eq!(
        fs.call(
            Op::Mkdirat,
            &mut [K::Directory(dir_fd), K::Path(&child), K::Value(0o755)],
        ),
        -super::ENOENT
    );
    assert_eq!(
        fs.call(
            Op::Symlinkat,
            &mut [K::Path(&seed), K::Directory(dir_fd), K::Path(&child)],
        ),
        -super::ENOENT
    );
    assert_eq!(
        fs.call(
            Op::Linkat,
            &mut [
                K::Directory(LINUX_AT_FDCWD),
                K::Path(&seed),
                K::Directory(dir_fd),
                K::Path(&child),
                K::Value(0),
            ],
        ),
        -super::ENOENT
    );
    assert_eq!(
        fs.call(
            Op::Renameat,
            &mut [
                K::Directory(LINUX_AT_FDCWD),
                K::Path(&seed),
                K::Directory(dir_fd),
                K::Path(&child),
            ],
        ),
        -super::ENOENT
    );

    assert_eq!(fs.close(dir_fd), 0);
    assert_eq!(
        fs.call(
            Op::Unlinkat,
            &mut [K::Directory(LINUX_AT_FDCWD), K::Path(&seed), K::Value(0)],
        ),
        0
    );
    assert_eq!(fs.stored, 0);
}

#[test]
fn open_create_directory_and_unknown_at_flags_are_refused() {
    let mut fs = PrivateLinuxFilesystem::new();
    // `O_CREAT | O_DIRECTORY` on a nonexistent path must fail with ENOTDIR without creating a file.
    assert_eq!(
        open(
            &mut fs,
            "/not_a_dir",
            super::O_CREAT | super::O_WRONLY | 0o200000
        ),
        -super::ENOTDIR
    );
    assert_eq!(open(&mut fs, "/not_a_dir", 0), -super::ENOENT);

    let fd = open(&mut fs, "/file", super::O_CREAT | super::O_WRONLY) as i32;
    assert!(fd >= 3);
    assert_eq!(fs.close(fd), 0);

    let file = path("/file");
    let link = path("/link");
    let mut stat = [0u8; 144];

    assert_eq!(
        fs.call(
            Op::Unlinkat,
            &mut [
                K::Directory(LINUX_AT_FDCWD),
                K::Path(&file),
                K::Value(0x1000),
            ],
        ),
        -super::EINVAL
    );
    assert_eq!(
        fs.call(
            Op::Linkat,
            &mut [
                K::Directory(LINUX_AT_FDCWD),
                K::Path(&file),
                K::Directory(LINUX_AT_FDCWD),
                K::Path(&link),
                K::Value(super::AT_SYMLINK_NOFOLLOW),
            ],
        ),
        -super::EINVAL
    );
    assert_eq!(
        fs.call(
            Op::Newfstatat,
            &mut [
                K::Directory(LINUX_AT_FDCWD),
                K::Path(&file),
                K::Output(&mut stat),
                K::Value(0x8000),
            ],
        ),
        -super::EINVAL
    );
    assert_eq!(
        fs.call(
            Op::Fchownat,
            &mut [
                K::Directory(LINUX_AT_FDCWD),
                K::Path(&file),
                K::Value(0),
                K::Value(0),
                K::Value(super::AT_EMPTY_PATH),
            ],
        ),
        -super::EINVAL
    );

    // Valid flags still succeed and the original file was not unlinked.
    assert_eq!(
        fs.call(
            Op::Linkat,
            &mut [
                K::Directory(LINUX_AT_FDCWD),
                K::Path(&file),
                K::Directory(LINUX_AT_FDCWD),
                K::Path(&link),
                K::Value(super::AT_SYMLINK_FOLLOW),
            ],
        ),
        0
    );
    assert_eq!(
        fs.call(
            Op::Newfstatat,
            &mut [
                K::Directory(LINUX_AT_FDCWD),
                K::Path(&link),
                K::Output(&mut stat),
                K::Value(super::AT_SYMLINK_NOFOLLOW),
            ],
        ),
        0
    );
    assert_eq!(
        fs.call(
            Op::Fchownat,
            &mut [
                K::Directory(LINUX_AT_FDCWD),
                K::Path(&link),
                K::Value(-1),
                K::Value(-1),
                K::Value(super::AT_SYMLINK_NOFOLLOW),
            ],
        ),
        0
    );
}

#[test]
fn openat_emfile_is_atomic_for_creation_and_truncation() {
    let mut fs = PrivateLinuxFilesystem::new();
    let existing = open(&mut fs, "/keep.txt", super::O_CREAT | super::O_WRONLY) as i32;
    assert_eq!(fs.write(existing, b"preserved"), 9);
    assert_eq!(fs.close(existing), 0);

    // Exhaust all remaining guest descriptor slots.
    let mut opened = Vec::new();
    loop {
        let fd = open(&mut fs, "/keep.txt", 0);
        if fd < 0 {
            assert_eq!(fd, -super::EMFILE);
            break;
        }
        opened.push(fd as i32);
    }
    assert_eq!(opened.len(), super::DESCRIPTOR_LIMIT - 3);

    // O_CREAT under EMFILE must fail without creating a stray file.
    assert_eq!(
        open(&mut fs, "/stray.txt", super::O_CREAT | super::O_WRONLY),
        -super::EMFILE
    );
    // O_TRUNC under EMFILE must fail without truncating the existing file.
    assert_eq!(
        open(&mut fs, "/keep.txt", super::O_WRONLY | super::O_TRUNC),
        -super::EMFILE
    );

    assert_eq!(fs.close(opened.pop().unwrap()), 0);
    assert_eq!(open(&mut fs, "/stray.txt", 0), -super::ENOENT);
    assert_eq!(
        fs.file_bytes(b"/keep.txt", 32).unwrap(),
        Some(b"preserved".to_vec())
    );
}

#[test]
fn symlink_storage_node_link_and_utimensat_limits_are_enforced() {
    let mut fs = PrivateLinuxFilesystem::new();
    let target = path("/some/target/path");
    let link = path("/sym");
    assert_eq!(
        fs.call(
            Op::Symlinkat,
            &mut [
                K::Path(&target),
                K::Directory(LINUX_AT_FDCWD),
                K::Path(&link),
            ],
        ),
        0
    );
    assert_eq!(fs.stored, target.to_bytes().len());

    // Symlink creation must fail with ENOSPC when remaining CAPACITY is insufficient.
    fs.stored = super::CAPACITY - 4;
    let second_link = path("/sym2");
    assert_eq!(
        fs.call(
            Op::Symlinkat,
            &mut [
                K::Path(&target),
                K::Directory(LINUX_AT_FDCWD),
                K::Path(&second_link),
            ],
        ),
        -super::ENOSPC
    );
    assert_eq!(fs.stored, super::CAPACITY - 4);
    assert_eq!(open(&mut fs, "/sym2", 0), -super::ENOENT);

    // Unlinking a symlink reclaims its target bytes from `stored`.
    fs.stored = target.to_bytes().len();
    assert_eq!(
        fs.call(
            Op::Unlinkat,
            &mut [K::Directory(LINUX_AT_FDCWD), K::Path(&link), K::Value(0)],
        ),
        0
    );
    assert_eq!(fs.stored, 0);

    // Hard link limit prevents `u16` truncation on Darwin LP64 and returns EMLINK.
    let fd = open(&mut fs, "/base", super::O_CREAT | super::O_WRONLY) as i32;
    assert!(fd >= 3);
    let base_node = fs.node_of(fd).unwrap();
    fs.node_mut(base_node).unwrap().links = super::LINK_LIMIT;
    let base = path("/base");
    let extra_link = path("/extra_link");
    assert_eq!(
        fs.call(
            Op::Linkat,
            &mut [
                K::Directory(LINUX_AT_FDCWD),
                K::Path(&base),
                K::Directory(LINUX_AT_FDCWD),
                K::Path(&extra_link),
                K::Value(0),
            ],
        ),
        -super::EMLINK
    );
    assert_eq!(open(&mut fs, "/extra_link", 0), -super::ENOENT);
    fs.node_mut(base_node).unwrap().links = 1;

    // Utimensat rejects non-null path or nonzero flags, and accepts (0, 0).
    let mut times = [0u8; 32];
    times[8..16].copy_from_slice(&super::UTIME_NOW.to_le_bytes());
    times[24..32].copy_from_slice(&super::UTIME_OMIT.to_le_bytes());
    assert_eq!(
        fs.call(
            Op::Utimensat,
            &mut [
                K::Descriptor(fd),
                K::Value(1),
                K::Input(&times),
                K::Value(0),
            ],
        ),
        -super::EINVAL
    );
    assert_eq!(
        fs.call(
            Op::Utimensat,
            &mut [
                K::Descriptor(fd),
                K::Value(0),
                K::Input(&times),
                K::Value(super::AT_SYMLINK_NOFOLLOW),
            ],
        ),
        -super::EINVAL
    );
    assert_eq!(
        fs.call(
            Op::Utimensat,
            &mut [
                K::Descriptor(fd),
                K::Value(0),
                K::Input(&times),
                K::Value(0),
            ],
        ),
        0
    );
    assert_eq!(fs.close(fd), 0);

    // Unreadable directory descriptions are refused by `getdents64` and `getdirentries64`.
    let dir_fd = open(&mut fs, "/", 0) as i32;
    let description = fs.description_of(dir_fd).unwrap();
    fs.description_mut(description).unwrap().readable = false;
    let mut dir_buf = [0u8; 128];
    assert_eq!(
        fs.call(
            Op::Getdents64,
            &mut [K::Descriptor(dir_fd), K::OutputView(&mut dir_buf)],
        ),
        -super::EBADF
    );
    assert_eq!(fs.getdirentries64(dir_fd, &mut dir_buf), Err(super::EBADF));
    assert_eq!(fs.close(dir_fd), 0);

    // Rename across directories into a full destination fails atomically with ENOSPC.
    let full_dir = path("/full");
    assert_eq!(
        fs.call(
            Op::Mkdirat,
            &mut [
                K::Directory(LINUX_AT_FDCWD),
                K::Path(&full_dir),
                K::Value(0o755),
            ],
        ),
        0
    );
    let full_node = fs.existing(LINUX_AT_FDCWD, b"/full", false).unwrap();
    if let super::Contents::Directory { entries, .. } =
        &mut fs.node_mut(full_node).unwrap().contents
    {
        for index in 0..super::DIRECTORY_ENTRY_LIMIT {
            entries.push((format!("e{index:05}").into_bytes(), base_node));
        }
    }
    let destination_in_full = path("/full/moved");
    assert_eq!(
        fs.call(
            Op::Renameat,
            &mut [
                K::Directory(LINUX_AT_FDCWD),
                K::Path(&base),
                K::Directory(LINUX_AT_FDCWD),
                K::Path(&destination_in_full),
            ],
        ),
        -super::ENOSPC
    );
    // Source file must remain intact after failed rename.
    assert!(fs.existing(LINUX_AT_FDCWD, b"/base", false).is_ok());
}

#[test]
fn darwin_at_flags_preserves_unknown_bits_as_einval() {
    assert_eq!(PrivateLinuxFilesystem::darwin_at_flags(0), 0);
    assert_eq!(
        PrivateLinuxFilesystem::darwin_at_flags(0x0020),
        super::AT_SYMLINK_NOFOLLOW
    );
    assert_eq!(
        PrivateLinuxFilesystem::darwin_at_flags(0x0080),
        super::AT_REMOVEDIR
    );

    let mut fs = PrivateLinuxFilesystem::new();
    fs.select_darwin();
    let fd = open(&mut fs, "/keep", super::O_CREAT | super::O_WRONLY) as i32;
    assert!(fd >= 3);
    assert_eq!(fs.close(fd), 0);

    let keep = path("/keep");
    let mut stat_buf = [0u8; 144];
    for invalid_flag in [0x0001, 0x0040, 0x1000, -1] {
        let translated = PrivateLinuxFilesystem::darwin_at_flags(invalid_flag);
        assert_eq!(
            fs.call(
                Op::Unlinkat,
                &mut [
                    K::Directory(LINUX_AT_FDCWD),
                    K::Path(&keep),
                    K::Value(translated),
                ],
            ),
            -super::EINVAL
        );
        assert_eq!(
            fs.call(
                Op::Newfstatat,
                &mut [
                    K::Directory(LINUX_AT_FDCWD),
                    K::Path(&keep),
                    K::Output(&mut stat_buf),
                    K::Value(translated),
                ],
            ),
            -super::EINVAL
        );
    }
    // AT_SYMLINK_NOFOLLOW is invalid for unlinkat; AT_REMOVEDIR is invalid for fstatat.
    assert_eq!(
        fs.call(
            Op::Unlinkat,
            &mut [
                K::Directory(LINUX_AT_FDCWD),
                K::Path(&keep),
                K::Value(PrivateLinuxFilesystem::darwin_at_flags(0x0020)),
            ],
        ),
        -super::EINVAL
    );
    assert_eq!(
        fs.call(
            Op::Newfstatat,
            &mut [
                K::Directory(LINUX_AT_FDCWD),
                K::Path(&keep),
                K::Output(&mut stat_buf),
                K::Value(PrivateLinuxFilesystem::darwin_at_flags(0x0080)),
            ],
        ),
        -super::EINVAL
    );
    // File must remain untouched after rejected unlinkat calls.
    assert_eq!(
        fs.call(
            Op::Newfstatat,
            &mut [
                K::Directory(LINUX_AT_FDCWD),
                K::Path(&keep),
                K::Output(&mut stat_buf),
                K::Value(PrivateLinuxFilesystem::darwin_at_flags(0)),
            ],
        ),
        0
    );
}
