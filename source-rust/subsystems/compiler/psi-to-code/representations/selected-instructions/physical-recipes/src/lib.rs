#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

// Origin-sealed physical instruction recipes shared between target planners and downstream
// encoders (`callable_entry`, `fixed_activation`, `frame_protocol`, `hosted_entry`,
// `hosted_program`, `imports`, `native_entry_bridge`, `native_foreign_bridge`,
// `physical_entry`, `physical_stack_switch`, `windows_internet`).
//
// Each recipe wraps its instruction payload in `PhysicalRecipe<Origin, Instructions>`. Only
// the owning planner can call `from_planner` because `Origin` is a private zero-sized type
// consumed by value and held only as `PhantomData<fn(Origin) -> Origin>` (invariant in
// `Origin`). Reading or cloning a recipe therefore never yields the `Origin` token needed to
// mint a modified recipe.
//
// Scope boundary: this crate defines the recipe data structures, contracts, and lightweight
// structural validators only. Instruction selection, machine-code byte emission, and
// object-file placement live in the target ISA and image-builder crates.

pub mod callable_entry;
pub mod fixed_activation;
pub mod frame_protocol;
pub mod hosted_entry;
pub mod hosted_program;
pub mod imports;
pub mod native_entry_bridge;
pub mod native_foreign_bridge;
pub mod physical_entry;
pub mod physical_stack_switch;
pub mod windows_internet;

/// Only the producer can construct a recipe with its own private origin.
/// The origin is consumed once. Reading or cloning a recipe never yields the
/// origin needed to issue another one with different instructions.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PhysicalRecipe<Origin, Instructions> {
    instructions: Instructions,
    origin: std::marker::PhantomData<fn(Origin) -> Origin>, // Invariant marker tying this recipe to its private planner origin.
}

impl<Origin, Instructions> PhysicalRecipe<Origin, Instructions> {
    pub fn from_planner(_origin: Origin, instructions: Instructions) -> Self {
        Self {
            instructions,
            origin: std::marker::PhantomData,
        }
    }
}
