//! Reserved toolchain entry identities. Only source resolution of an
//! authenticated system declaration can issue one of these coordinates.
use crate::type_identity::encoding::{CoordinateTag, atom, bare, compound};
use crate::type_identity::vocabulary::{NameForm, OwnerForm};

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SystemBoundary {
    LinuxX64Openat,
    LinuxX64Read,
    LinuxX64Close,
    LinuxArm64Openat,
    LinuxArm64Read,
    LinuxArm64Close,
    MacosGetpid,
    MacosSysctl,
    TopologyOpen,
    TopologyRead,
    TopologyClose,
    TopologySysconf,
}

impl SystemBoundary {
    pub fn entry(self) -> String {
        let path = match self {
            Self::LinuxX64Openat => "system::LinuxX64Openat::entry",
            Self::LinuxX64Read => "system::LinuxX64Read::entry",
            Self::LinuxX64Close => "system::LinuxX64Close::entry",
            Self::LinuxArm64Openat => "system::LinuxArm64Openat::entry",
            Self::LinuxArm64Read => "system::LinuxArm64Read::entry",
            Self::LinuxArm64Close => "system::LinuxArm64Close::entry",
            Self::MacosGetpid => "system::MacosGetpid::entry",
            Self::MacosSysctl => "system::MacosSysctl::entry",
            Self::TopologyOpen => "system::TopologyOpen::entry",
            Self::TopologyRead => "system::TopologyRead::entry",
            Self::TopologyClose => "system::TopologyClose::entry",
            Self::TopologySysconf => "system::TopologySysconf::entry",
        };
        compound(
            NameForm::Nominal,
            [bare(OwnerForm::Toolchain), atom(CoordinateTag::Path, path)],
        )
    }
}
