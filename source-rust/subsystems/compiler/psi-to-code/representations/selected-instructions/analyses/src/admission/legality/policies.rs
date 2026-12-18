// Translates each `AllocatorAvailabilityRequirement` into a concrete
// `AllocatorAvailabilityPolicy` and materializes it against the target register
// environment.

use crate::{ValidatedAllocatorAvailability, materialize_allocator_availability};
use register_homes::AllocatorAvailabilityPolicy;
use target_aarch64::aarch64_preservation_convention_for_target;
use target_x86_64::x86_64_preservation_convention_for_target;

use crate::StagedOptimizedLiveRanges;

use super::OptimizedAllocationLegalityCustodyError;

pub(super) fn all_environment_allocatable_views(
    ranges: &StagedOptimizedLiveRanges,
) -> Result<ValidatedAllocatorAvailability, OptimizedAllocationLegalityCustodyError> {
    let environment = ranges.register_environment();
    let needs_owner = ranges.selected().plan().functions.iter().any(|function| {
        function
            .normalized_foreign_calls
            .iter()
            .any(|row| row.call.binding.fixed_activation().is_some())
    });
    // When any function has a fixed-activation foreign call, withhold the
    // architecture's activation-owner register (`r12` on x86-64, `x19` on
    // AArch64) and any view overlapping its units from unconstrained allocation
    // so `fixed_views::pinned_execution_owner` can keep the owner pinned without
    // cross-register copies.
    let policy = if needs_owner {
        let model = environment.physical().model();
        let owner_name = match environment.target().architecture {
            target::Architecture::X86_64 => "r12",
            target::Architecture::Aarch64 => "x19",
            target::Architecture::Riscv64
            | target::Architecture::Alpha
            | target::Architecture::Wasm32
            | target::Architecture::Wasm64 => {
                return Err(
                    OptimizedAllocationLegalityCustodyError::MissingFixedActivationOwnerRegister,
                );
            }
        };
        let owner = model
            .view_named(owner_name)
            .ok_or(OptimizedAllocationLegalityCustodyError::MissingFixedActivationOwnerRegister)?;
        let reserved = environment.reservations().reserved_units();
        let views = model
            .views
            .iter()
            .filter(|view| {
                view.allocatable
                    && view.units.iter().chain(&view.write_units).all(|unit| {
                        reserved.binary_search(unit).is_err() && !owner.units.contains(unit)
                    })
            })
            .map(|view| view.id)
            .collect();
        AllocatorAvailabilityPolicy::ExplicitUnconstrainedViewAllowlistV1 { views }
    } else {
        AllocatorAvailabilityPolicy::AllEnvironmentAllocatableViewsV1
    };
    materialize_allocator_availability(
        environment.identity(),
        environment.target(),
        environment.physical(),
        environment.constraints(),
        environment.reservations(),
        &environment.allocation_constraint_keys(),
        policy,
    )
    .map_err(OptimizedAllocationLegalityCustodyError::Availability)
}

pub(super) fn frameless_leaf_caller_saved_views(
    ranges: &StagedOptimizedLiveRanges,
) -> Result<ValidatedAllocatorAvailability, OptimizedAllocationLegalityCustodyError> {
    let environment = ranges.register_environment();
    let convention = match environment.target().architecture {
        target::Architecture::X86_64 => {
            x86_64_preservation_convention_for_target(environment.physical(), environment.target())
        }
        target::Architecture::Aarch64 => {
            aarch64_preservation_convention_for_target(environment.physical(), environment.target())
        }
        target::Architecture::Riscv64
        | target::Architecture::Alpha
        | target::Architecture::Wasm32
        | target::Architecture::Wasm64 => None,
    }
    .ok_or(OptimizedAllocationLegalityCustodyError::UnsupportedFramelessLeafConvention)?;
    // Pack caller-saved unit IDs < 128 into a `u128` bitmask for O(1) testing,
    // spilling any higher unit IDs into a sorted overflow vec.
    let mut caller_saved_mask = 0u128;
    let mut high_caller_saved = Vec::new();
    for &unit in &convention.caller_saved {
        if unit.0 < 128 {
            caller_saved_mask |= 1u128 << unit.0;
        } else {
            high_caller_saved.push(unit);
        }
    }
    if high_caller_saved.len() > 1 {
        high_caller_saved.sort_unstable();
        high_caller_saved.dedup();
    }
    let is_caller_saved = |unit: &register_model::RegisterUnitId| {
        if unit.0 < 128 {
            (caller_saved_mask & (1u128 << unit.0)) != 0
        } else {
            high_caller_saved.binary_search(unit).is_ok()
        }
    };
    let views = environment
        .physical()
        .model()
        .views
        .iter()
        .filter(|view| {
            view.allocatable
                && view
                    .units
                    .iter()
                    .chain(&view.write_units)
                    .all(is_caller_saved)
        })
        .map(|view| view.id)
        .collect::<Vec<_>>();
    materialize_allocator_availability(
        environment.identity(),
        environment.target(),
        environment.physical(),
        environment.constraints(),
        environment.reservations(),
        &environment.allocation_constraint_keys(),
        AllocatorAvailabilityPolicy::ExplicitUnconstrainedViewAllowlistV1 { views },
    )
    .map_err(OptimizedAllocationLegalityCustodyError::Availability)
}

pub(super) fn active_resident_immediate_u64_multi_use_rematerialization_v1(
    ranges: &StagedOptimizedLiveRanges,
) -> Result<ValidatedAllocatorAvailability, OptimizedAllocationLegalityCustodyError> {
    let environment = ranges.register_environment();
    let views = active_resident_immediate_u64_multi_use_rematerialization_v1_views(
        environment.target().architecture,
        environment.physical().model(),
    )?;
    materialize_allocator_availability(
        environment.identity(),
        environment.target(),
        environment.physical(),
        environment.constraints(),
        environment.reservations(),
        &environment.allocation_constraint_keys(),
        AllocatorAvailabilityPolicy::ExplicitUnconstrainedViewAllowlistV1 { views },
    )
    .map_err(OptimizedAllocationLegalityCustodyError::Availability)
}

fn active_resident_immediate_u64_multi_use_rematerialization_v1_views(
    architecture: target::Architecture,
    model: &register_model::PhysicalRegisterModel,
) -> Result<Vec<register_model::RegisterViewId>, OptimizedAllocationLegalityCustodyError> {
    let names = match architecture {
        target::Architecture::X86_64 => ["rax", "rcx"],
        target::Architecture::Aarch64 => ["x0", "x1"],
        target::Architecture::Riscv64
        | target::Architecture::Alpha
        | target::Architecture::Wasm32
        | target::Architecture::Wasm64 => {
            return Err(
                OptimizedAllocationLegalityCustodyError::UnsupportedFramelessLeafConvention,
            );
        }
    };
    names
        .into_iter()
        .map(|name| {
            model
                .view_named(name)
                .map(|view| view.id)
                .ok_or(
                    OptimizedAllocationLegalityCustodyError::MissingRequiredActiveResidentRematerializationView(
                        name,
                    ),
                )
        })
        .collect()
}
