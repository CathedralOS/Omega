//! Select the implementations and native bindings this program needs on one target.
//!
//! - [`supply`]: target supply plans, precedence and selection authority.
//! - [`validation`]: explicit Build requirement roots, numeric requirements and unplanned checks.
//! - [`demand`]: checked target provider demand publication.
//! - [`package_review`]: package review numeric-requirement publication.

mod demand;
mod package_review;
mod supply;
#[cfg(test)]
mod tests;
mod validation;

use crate::DeclaredBoundaryRequirement as ReachedBoundaryRequirement;
pub use demand::SourceProviderFacts;
use psi_provider_selections::logical_reach::ClosedLogicalProviderReach;
pub use source_provider_publication::{PublishedTargetProviders, SourceProviderDemand};
use source_provider_publication::{SourceNativeBinding, SourcePackageReviewRequirements};
pub use supply::{
    PreparedTargetSupply, ProviderSupply, SupplyAuthority, SupplyPurpose, SupplySelection,
    TargetSupplyRequest, UnchosenSupply, choose_supply,
};
use terminal_check_tables::program::SuppliedRequirement as JudgedProvider;
use validation::explicit_build_requirements;
pub(crate) use validation::{is_direct_compiler_primitive, is_generated_accessor_boundary};
