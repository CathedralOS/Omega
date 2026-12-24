// Custody, effect summaries, and package-edge authority requests for
// declarations evaluated at build time.

use crate::PackageKeyIdentity;
use std::sync::Arc;

#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub enum DeclarationCustody {
    Package(PackageKeyIdentity),
    Toolchain,
    UnownedUser,
    Missing,
    // Issued contract closure, never an ambient package-selection exemption.
    ToolchainContract,
}

impl DeclarationCustody {
    pub fn package_identity(self) -> Option<PackageKeyIdentity> {
        match self {
            Self::Package(owner) => Some(owner),
            Self::Toolchain | Self::UnownedUser | Self::Missing | Self::ToolchainContract => None,
        }
    }
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct CompilerEvaluationEffects {
    pub services: Vec<Arc<str>>,
    pub may_suspend: bool,
    pub may_block: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct CompilerEvaluationDeclaration {
    pub name: Arc<str>,
    pub custody: DeclarationCustody,
    pub effects: CompilerEvaluationEffects,
    pub local_terminates: bool,
    pub entry_requires: bool,
    pub linear_carrier: Option<Arc<str>>,
    pub invocation_refusal: Option<Arc<str>>,
    // `Err` carries the refusal reason when selection provenance could not be reconciled.
    pub selections: Result<Vec<DeclarationAuthorityRequest>, Arc<str>>,
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct DeclarationAuthorityRequest {
    pub requester: crate::PackageKeyIdentity,
    pub owner: crate::PackageKeyIdentity,
}

/// Decide whether a declaration selection needs a package edge. The
/// caller still checks any returned request against its actual authority;
/// neither a source origin nor a recorded request proves that edge.
pub fn declaration_authority_request(
    requester: DeclarationCustody,
    owner: DeclarationCustody,
) -> Result<Option<DeclarationAuthorityRequest>, &'static str> {
    // Missing or unreconciled user provenance fails closed. `ToolchainContract`
    // stays sealed against user `Package` edges so an issued contract closure
    // cannot smuggle a package selection; only `Toolchain` is ambiently reachable.
    match (requester, owner) {
        (DeclarationCustody::Missing, _) | (_, DeclarationCustody::Missing) => {
            Err("build-time invocation lacks compiler-owned source/package provenance")
        }
        (DeclarationCustody::UnownedUser, _) | (_, DeclarationCustody::UnownedUser) => {
            Err("build-time invocation has user source without reconciled package custody")
        }
        (DeclarationCustody::ToolchainContract, DeclarationCustody::Package(_))
        | (DeclarationCustody::Package(_), DeclarationCustody::ToolchainContract) => {
            Err("build-time invocation crosses closed-contract/package custody")
        }
        (DeclarationCustody::ToolchainContract, DeclarationCustody::ToolchainContract)
        | (DeclarationCustody::Toolchain, _)
        | (_, DeclarationCustody::Toolchain) => Ok(None),
        (DeclarationCustody::Package(requester), DeclarationCustody::Package(owner)) => {
            Ok(Some(DeclarationAuthorityRequest { requester, owner }))
        }
    }
}
