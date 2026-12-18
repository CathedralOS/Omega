// We define retained declaration-contract identities: external binding mechanisms
// and identities (`Syscall` and `CompilerIntrinsic`), zero-sentinel `u32` table
// coordinates (`SemanticDomainId`, `ServiceReachId`, `ServiceReachRowId`,
// `ExternalBindingId`, `RankingViewId`), and the built-in `RankingViewId` catalog.

// `RankingViewId` canonical path round-trip tests live in `ranking_tests.rs`.

pub(crate) mod callable;

#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub enum ExternalBindingMechanism {
    Syscall,
    CompilerIntrinsic,
}

impl ExternalBindingMechanism {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Syscall => "syscall",
            Self::CompilerIntrinsic => "compiler_intrinsic",
        }
    }

    // @Volatile: tags start at 2 (`Syscall => 2`, `CompilerIntrinsic => 3`) because
    // 0 and 1 are reserved in downstream external-binding identity encodings.
    pub const fn identity_tag(self) -> u8 {
        match self {
            Self::Syscall => 2,
            Self::CompilerIntrinsic => 3,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub enum ExternalBindingIdentity {
    Syscall { number: i64 },
    CompilerIntrinsic,
}

impl ExternalBindingIdentity {
    pub const fn mechanism(&self) -> ExternalBindingMechanism {
        match self {
            Self::Syscall { .. } => ExternalBindingMechanism::Syscall,
            Self::CompilerIntrinsic => ExternalBindingMechanism::CompilerIntrinsic,
        }
    }
}

macro_rules! semantic_id {
    ($(#[$doc:meta])* $name:ident) => {
        $(#[$doc])*
        #[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default, record_storage::Record)]
        pub struct $name(pub u32);

        impl $name {
            pub const NULL: Self = Self(0);

            pub fn is_valid(self) -> bool {
                self.0 != 0
            }
        }
    };
}

semantic_id!(SemanticDomainId);
semantic_id!(ServiceReachId);
semantic_id!(ServiceReachRowId);
semantic_id!(ExternalBindingId);
semantic_id!(RankingViewId);

pub const RANKING_VIEW_CORE_SOURCE: &str = "math/nat.omg";

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct RankingViewDeclaration {
    pub view: RankingViewId,
    pub source: &'static str,
    pub namespace: &'static str,
    pub name: &'static str,
    pub parameter: &'static str,
    pub subject_count: usize,
    pub result: &'static str,
}

impl RankingViewDeclaration {
    pub fn path(&self) -> String {
        format!("{}::{}", self.namespace, self.name)
    }
}

impl RankingViewId {
    pub const NAT_DESCENDING: Self = Self(1);
    pub const NAT_BOUNDED_DISTANCE: Self = Self(2);
    pub const SLICE_LENGTH: Self = Self(3);
    pub const NAT_INCREASING_TO: Self = Self(4);

    pub fn canonical(path: &str) -> Option<Self> {
        match path {
            "Nat::Descending" => Some(Self::NAT_DESCENDING),
            "Nat::BoundedDistance" => Some(Self::NAT_BOUNDED_DISTANCE),
            "Slice::Length" => Some(Self::SLICE_LENGTH),
            "Nat::IncreasingTo" => Some(Self::NAT_INCREASING_TO),
            _ => None,
        }
    }

    pub fn canonical_path(self) -> Option<&'static str> {
        match self {
            Self::NAT_DESCENDING => Some("Nat::Descending"),
            Self::NAT_BOUNDED_DISTANCE => Some("Nat::BoundedDistance"),
            Self::SLICE_LENGTH => Some("Slice::Length"),
            Self::NAT_INCREASING_TO => Some("Nat::IncreasingTo"),
            _ => None,
        }
    }

    pub fn catalog_declaration(self) -> Option<RankingViewDeclaration> {
        // `SLICE_LENGTH` has a canonical path for round-tripping but is not a `Nat`
        // catalog declaration, so we intentionally return `None` for it.
        let (name, subject_count) = match self {
            Self::NAT_DESCENDING => ("Descending", 1),
            Self::NAT_BOUNDED_DISTANCE => ("BoundedDistance", 2),
            Self::NAT_INCREASING_TO => ("IncreasingTo", 2),
            _ => return None,
        };
        Some(RankingViewDeclaration {
            view: self,
            source: RANKING_VIEW_CORE_SOURCE,
            namespace: "Nat",
            name,
            parameter: "u64",
            subject_count,
            result: "u64",
        })
    }

    pub fn from_catalog_declaration(namespace: &str, name: &str) -> Option<RankingViewDeclaration> {
        if namespace != "Nat" {
            return None;
        }
        let id = match name {
            "Descending" => Self::NAT_DESCENDING,
            "BoundedDistance" => Self::NAT_BOUNDED_DISTANCE,
            "IncreasingTo" => Self::NAT_INCREASING_TO,
            _ => return None,
        };
        id.catalog_declaration()
    }
}

#[cfg(test)]
mod ranking_tests;
