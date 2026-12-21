// Shared by process libc admission, private namespaces and mapped filesystems.
use semantic_vocabulary::IntegerSign;
use target::{ForeignLocatorCandidate, NormalizedForeignLocator, TargetProfile};
use terminal_psi::StructuralAccess::{MutableBorrow, SharedBorrow};

use super::super::{DescriptorEffect, Formal};
use Formal::{ByteView, IntegerReference, Signed, Unsigned, UnsignedArray};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(in super::super) enum Route {
    Process,
    Private,
    Mapped,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Operation {
    Errno,
    Realpath { darwin: bool },
    File(FileOperation),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum OpenCall {
    Open,
    OpenWithMode,
    Create,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum FileOperation {
    Open(OpenCall),
    OpenAt,
    Close,
    Dup,
    Lseek,
    Pread,
    Pwrite,
    Unlink,
    Rmdir,
    UnlinkAt,
    Mkdir,
    Rename,
    Link,
    Symlink,
    Readlink,
    Fstat,
    FstatAt,
    Chmod,
    Fchmod,
    Chown { follow: bool },
    Fchown,
    Ftruncate,
    Futimens,
    Fsync,
    Fdatasync,
    Flock,
    Getdirentries64,
}

pub(in super::super) struct Contract {
    pub(super) operation: Operation,
    pub(in super::super) parameters: &'static [Formal],
    // Errno is the only reference result. All file operations return an integer.
    pub(in super::super) result: Option<Formal>,
    pub(in super::super) descriptor: DescriptorEffect,
}

const PATH: Formal = UnsignedArray(4096, 8, SharedBorrow);
const OUT_PATH: Formal = UnsignedArray(4096, 8, MutableBorrow);
const METADATA: Formal = UnsignedArray(144, 8, MutableBorrow);
const TIMES: Formal = Formal::SignedRecordArray {
    records: 2,
    words: 2,
    bits: 64,
    alignment: 8,
    access: SharedBorrow,
};
const DESCRIPTOR: DescriptorEffect = DescriptorEffect::Use {
    scalar: 0,
    current_directory: false,
};
const DIRECTORY: DescriptorEffect = DescriptorEffect::Use {
    scalar: 0,
    current_directory: true,
};

impl Contract {
    fn errno() -> Self {
        Self {
            operation: Operation::Errno,
            parameters: &[],
            result: None,
            descriptor: DescriptorEffect::None,
        }
    }

    fn realpath(darwin: bool) -> Self {
        Self {
            operation: Operation::Realpath { darwin },
            parameters: &[PATH, OUT_PATH],
            result: Some(Unsigned(64)),
            descriptor: DescriptorEffect::None,
        }
    }

    pub(super) fn structural(&self) -> impl Iterator<Item = (usize, Formal)> {
        self.parameters
            .iter()
            .copied()
            .filter(|formal| !matches!(formal, Signed(_) | Unsigned(_)))
            .enumerate()
    }

    pub(in super::super) fn paths(&self) -> Vec<usize> {
        self.structural()
            .filter_map(|(index, formal)| {
                matches!(formal, UnsignedArray(4096, 8, SharedBorrow)).then_some(index)
            })
            .collect()
    }

    pub(in super::super) fn flags_without_mode(&self) -> Option<usize> {
        match self.operation {
            Operation::File(FileOperation::Open(OpenCall::Open)) => Some(0),
            Operation::File(FileOperation::OpenAt) => Some(1),
            Operation::Errno | Operation::Realpath { .. } | Operation::File(_) => None,
        }
    }

    pub(super) fn output_buffers(&self) -> usize {
        self.structural()
            .filter(|(_, formal)| matches!(formal, ByteView(MutableBorrow)))
            .count()
    }
}

pub(in super::super) fn select(
    locator: &NormalizedForeignLocator,
    route: Route,
) -> Option<Contract> {
    let target = locator.target();
    if route != Route::Private && Some(target) != TargetProfile::host_if_supported() {
        return None;
    }
    match (target, locator.locator()) {
        (
            TargetProfile::LinuxX64 | TargetProfile::LinuxArm64,
            ForeignLocatorCandidate::ElfVersioned {
                object,
                symbol,
                version,
            },
        ) if object.as_slice() == b"libc.so.6" => {
            let arm = target == TargetProfile::LinuxArm64;
            match (symbol.as_slice(), version.as_slice()) {
                (b"realpath", b"GLIBC_2.3") if !arm => Some(Contract::realpath(false)),
                (b"realpath", b"GLIBC_2.17") if arm => Some(Contract::realpath(false)),
                (b"__errno_location", b"GLIBC_2.2.5") if !arm && route != Route::Process => {
                    Some(Contract::errno())
                }
                (b"__errno_location", b"GLIBC_2.17") if arm && route != Route::Process => {
                    Some(Contract::errno())
                }
                _ => None,
            }
        }
        (
            TargetProfile::MacosArm64 | TargetProfile::MacosX64,
            ForeignLocatorCandidate::MachODylibSymbol {
                install_name,
                symbol,
            },
        ) if install_name.as_slice() == b"/usr/lib/libSystem.B.dylib" => {
            darwin(symbol.strip_prefix(b"_")?, route)
        }
        _ => None,
    }
}

fn darwin(symbol: &[u8], route: Route) -> Option<Contract> {
    use DescriptorEffect::{Acquire, None as NoDescriptor};
    use FileOperation::*;
    let (operation, parameters, result, descriptor): (
        FileOperation,
        &'static [Formal],
        Formal,
        DescriptorEffect,
    ) = match symbol {
        b"__error" if route != Route::Process => return Some(Contract::errno()),
        b"realpath" => return Some(Contract::realpath(true)),
        b"open" => (
            Open(OpenCall::Open),
            &[PATH, Signed(32)],
            Signed(32),
            Acquire,
        ),
        b"__open" => (
            Open(OpenCall::OpenWithMode),
            &[PATH, Signed(32), Unsigned(16)],
            Signed(32),
            Acquire,
        ),
        b"creat" => (
            Open(OpenCall::Create),
            &[PATH, Unsigned(16)],
            Signed(32),
            Acquire,
        ),
        b"openat" => (
            OpenAt,
            &[Signed(32), PATH, Signed(32)],
            Signed(32),
            DescriptorEffect::OpenAt,
        ),
        b"close" => (Close, &[Signed(32)], Signed(32), DescriptorEffect::Close),
        b"dup" => (Dup, &[Signed(32)], Signed(32), DescriptorEffect::Duplicate),
        b"lseek" => (
            Lseek,
            &[Signed(32), Signed(64), Signed(32)],
            Signed(64),
            DESCRIPTOR,
        ),
        b"pread" => (
            Pread,
            &[Signed(32), ByteView(MutableBorrow), Signed(64)],
            Signed(64),
            DESCRIPTOR,
        ),
        b"pwrite" => (
            Pwrite,
            &[Signed(32), ByteView(SharedBorrow), Signed(64)],
            Signed(64),
            DESCRIPTOR,
        ),
        b"unlink" => (Unlink, &[PATH], Signed(32), NoDescriptor),
        b"rmdir" => (Rmdir, &[PATH], Signed(32), NoDescriptor),
        b"unlinkat" => (
            UnlinkAt,
            &[Signed(32), PATH, Signed(32)],
            Signed(32),
            DIRECTORY,
        ),
        b"mkdir" => (Mkdir, &[PATH, Unsigned(16)], Signed(32), NoDescriptor),
        b"rename" => (Rename, &[PATH, PATH], Signed(32), NoDescriptor),
        b"link" => (Link, &[PATH, PATH], Signed(32), NoDescriptor),
        b"symlink" => (Symlink, &[PATH, PATH], Signed(32), NoDescriptor),
        b"readlink" if route != Route::Process => (
            Readlink,
            &[PATH, ByteView(MutableBorrow)],
            Signed(64),
            NoDescriptor,
        ),
        b"fstat$INODE64" | b"fstatat$INODE64" if route == Route::Private => return None,
        b"fstat" | b"fstat$INODE64" => (Fstat, &[Signed(32), METADATA], Signed(32), DESCRIPTOR),
        b"fstatat" | b"fstatat$INODE64" => (
            FstatAt,
            &[Signed(32), PATH, METADATA, Signed(32)],
            Signed(32),
            DIRECTORY,
        ),
        b"chmod" => (Chmod, &[PATH, Unsigned(16)], Signed(32), NoDescriptor),
        b"fchmod" => (Fchmod, &[Signed(32), Unsigned(16)], Signed(32), DESCRIPTOR),
        b"chown" | b"lchown" => (
            Chown {
                follow: symbol == b"chown",
            },
            &[PATH, Unsigned(32), Unsigned(32)],
            Signed(32),
            NoDescriptor,
        ),
        b"fchown" => (
            Fchown,
            &[Signed(32), Unsigned(32), Unsigned(32)],
            Signed(32),
            DESCRIPTOR,
        ),
        b"ftruncate" => (Ftruncate, &[Signed(32), Signed(64)], Signed(32), DESCRIPTOR),
        b"futimens" => (Futimens, &[Signed(32), TIMES], Signed(32), DESCRIPTOR),
        b"fsync" => (Fsync, &[Signed(32)], Signed(32), DESCRIPTOR),
        b"fdatasync" => (Fdatasync, &[Signed(32)], Signed(32), DESCRIPTOR),
        b"flock" => (Flock, &[Signed(32), Signed(32)], Signed(32), DESCRIPTOR),
        b"__getdirentries64" => (
            Getdirentries64,
            &[
                Signed(32),
                ByteView(MutableBorrow),
                IntegerReference(IntegerSign::Signed, 64, MutableBorrow),
            ],
            Signed(64),
            DESCRIPTOR,
        ),
        _ => return None,
    };
    Some(Contract {
        operation: Operation::File(operation),
        parameters,
        result: Some(result),
        descriptor,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn structural_positions_and_open_modes_come_from_the_same_contract() {
        let call = |name: &[u8]| darwin(name, Route::Process).unwrap();
        assert_eq!(call(b"rename").paths(), [0, 1]);
        assert_eq!(call(b"realpath").paths(), [0]);
        assert_eq!(call(b"fstatat").paths(), [0]);
        assert!(call(b"fstat").paths().is_empty());
        assert_eq!(call(b"open").flags_without_mode(), Some(0));
        assert_eq!(call(b"openat").flags_without_mode(), Some(1));
        assert_eq!(call(b"__open").flags_without_mode(), None);
        assert_eq!(call(b"creat").flags_without_mode(), None);
    }

    #[test]
    fn mutable_byte_views_determine_the_invocation_buffers() {
        for route in [Route::Private, Route::Mapped] {
            for symbol in [b"pread".as_slice(), b"readlink", b"__getdirentries64"] {
                assert_eq!(darwin(symbol, route).unwrap().output_buffers(), 1);
            }
            for symbol in [
                b"pwrite".as_slice(),
                b"__error",
                b"close",
                b"realpath",
                b"fstatat",
            ] {
                assert_eq!(darwin(symbol, route).unwrap().output_buffers(), 0);
            }
        }
    }

    #[test]
    fn darwin_routes_preserve_their_platform_and_namespace_rules() {
        for route in [Route::Mapped, Route::Process] {
            for (base, alias) in [
                (b"fstat".as_slice(), b"fstat$INODE64".as_slice()),
                (b"fstatat", b"fstatat$INODE64"),
            ] {
                assert_eq!(
                    darwin(base, route).unwrap().operation,
                    darwin(alias, route).unwrap().operation
                );
                assert!(darwin(alias, Route::Private).is_none());
            }
        }
        for symbol in [b"__error".as_slice(), b"readlink"] {
            assert!(darwin(symbol, Route::Process).is_none());
            assert!(darwin(symbol, Route::Mapped).is_some());
            assert!(darwin(symbol, Route::Private).is_some());
        }
        assert!(matches!(
            darwin(b"pread", Route::Process).unwrap().descriptor,
            DescriptorEffect::Use {
                scalar: 0,
                current_directory: false
            }
        ));
        assert!(darwin(b"read", Route::Process).is_none());
        assert!(darwin(b"write", Route::Process).is_none());
    }

    #[test]
    fn private_selection_uses_exact_target_coordinates_even_on_another_host() {
        for target in [TargetProfile::MacosX64, TargetProfile::MacosArm64] {
            let locate = |library: &[u8], symbol: &[u8]| {
                target::normalize_foreign_locator(
                    ForeignLocatorCandidate::MachODylibSymbol {
                        install_name: library.to_vec(),
                        symbol: symbol.to_vec(),
                    },
                    target,
                )
                .unwrap()
            };
            let library = b"/usr/lib/libSystem.B.dylib";
            let open = locate(library, b"_open");
            assert!(matches!(
                select(&open, Route::Private).unwrap().operation,
                Operation::File(FileOperation::Open(OpenCall::Open))
            ));
            assert!(select(&locate(library, b"open"), Route::Private).is_none());
            assert!(
                select(
                    &locate(b"/usr/lib/libSystem.dylib", b"_open"),
                    Route::Private
                )
                .is_none()
            );
            assert_eq!(
                select(&open, Route::Mapped).is_some(),
                TargetProfile::host_if_supported() == Some(target)
            );
        }
        for (target, path_version, errno_version) in [
            (
                TargetProfile::LinuxX64,
                b"GLIBC_2.3".as_slice(),
                b"GLIBC_2.2.5".as_slice(),
            ),
            (TargetProfile::LinuxArm64, b"GLIBC_2.17", b"GLIBC_2.17"),
        ] {
            let locate = |symbol: &[u8], version: &[u8]| {
                target::normalize_foreign_locator(
                    ForeignLocatorCandidate::ElfVersioned {
                        object: b"libc.so.6".to_vec(),
                        symbol: symbol.to_vec(),
                        version: version.to_vec(),
                    },
                    target,
                )
                .unwrap()
            };
            let errno = locate(b"__errno_location", errno_version);
            assert_eq!(
                select(&errno, Route::Private).unwrap().operation,
                Operation::Errno
            );
            assert!(select(&errno, Route::Process).is_none());
            assert_eq!(
                select(&locate(b"realpath", path_version), Route::Private)
                    .unwrap()
                    .operation,
                Operation::Realpath { darwin: false }
            );
            assert!(select(&locate(b"realpath", b"GLIBC_2.4"), Route::Private).is_none());
        }
    }
}
