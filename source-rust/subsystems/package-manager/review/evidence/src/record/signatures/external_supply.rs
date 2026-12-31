// Foreign executable locators (PE, ELF, Mach-O, Wasm) and external callable parameter records.

use crate::record::PackageReviewTypeIdentity;
use crate::record::accessors::field_projection_accessors;

// Raw byte vectors preserve exact OS library and symbol names without forcing UTF-8 lossiness.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum PackageReviewForeignLocator {
    PeByName {
        library: Vec<u8>,
        export: Vec<u8>,
    },
    PeByOrdinal {
        library: Vec<u8>,
        ordinal: u16,
    },
    ElfVersioned {
        object: Vec<u8>,
        symbol: Vec<u8>,
        version: Vec<u8>,
    },
    MachODylibSymbol {
        install_name: Vec<u8>,
        symbol: Vec<u8>,
    },
    WasmImport {
        module: Vec<u8>,
        name: Vec<u8>,
    },
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct PackageReviewExternalCallableParameter {
    pub(crate) type_identity: PackageReviewTypeIdentity,
    pub(crate) is_const: bool,
    pub(crate) is_mutable: bool,
}

impl PackageReviewExternalCallableParameter {
    pub fn new(type_identity: PackageReviewTypeIdentity, is_const: bool, is_mutable: bool) -> Self {
        Self {
            type_identity,
            is_const,
            is_mutable,
        }
    }

    field_projection_accessors!(borrowed type_identity: &PackageReviewTypeIdentity);
    field_projection_accessors!(copied is_const: bool, is_mutable: bool);
}
