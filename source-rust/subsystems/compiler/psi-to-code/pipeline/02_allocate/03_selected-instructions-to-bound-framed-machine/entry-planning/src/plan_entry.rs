// Crate anchor for Stage 09 (`entry-planning`): drives function-body preparation,
// entry/adapter recipe planning, installed-handler measurement, and final
// installation binding before Stage 11 encoding.
//
// Callers interact exclusively through the sealed `plan(request)` function so
// every Stage 09 artifact carries the private `PhysicalRecipeOrigin` marker (and,
// once bound, `bound_framed_machine::issuer::BINDER`). A typical lifecycle runs:
// `FunctionBodyPlanning` on each Stage 07 `FramedNativeBody`, then entry/adapter
// planning (`HostedProgramEntryPlanning`, `PhysicalEntryPlanning`,
// `CallableEntryTransportPlanning`, `PrivateFunctionEntryPlanning`,
// `ForeignAdapterPlanning`), then `InstalledHandlerMeasurement` for retained
// interrupt handlers, and finally `FunctionBodyBinding` and `*EntryBinding` to
// hand sealed artifacts to Stage 11.
//
// Internal planning submodules and Stage 07 frame types stay private behind this
// facade; the `compile_fail` doc-tests below enforce that callers cannot bypass
// `FramedNativeBody`, forge `PhysicalRecipeOrigin`, or submit unsealed requests.
//
//! Stage 09 entry planning and installation binding: plan function frames,
//! imports, hosted/physical/callable/foreign entries, measure retained
//! installed interrupt handlers, and close installation bindings for Stage 11.
//!
//! Callers enter through the single sealed [`plan`] entry point. Foreign
//! representations and internal stage modules stay behind this boundary:
//!
//! Foreign types from Stage 09 frame planning are not re-exported:
//! ```compile_fail,E0432
//! use entry_planning::PhysicalFrameProgram;
//! ```
//!
//! Internal stage modules are private:
//! ```compile_fail,E0603
//! use entry_planning::imports;
//! ```
//! ```compile_fail,E0603
//! use entry_planning::installation_binding;
//! ```
//! ```compile_fail,E0603
//! use entry_planning::hosted_entry;
//! ```
//! ```compile_fail,E0603
//! use entry_planning::native_entry_bridge;
//! ```
//! ```compile_fail,E0603
//! use entry_planning::windows_internet;
//! ```
//! ```compile_fail,E0603
//! use entry_planning::body_cpu;
//! ```
//!
//! Unsealed requests cannot enter Stage 09:
//! ```compile_fail,E0277
//! let _ = entry_planning::plan(());
//! ```
//!
//! Body planning requires a `FramedNativeBody` issued by Stage 07:
//! ```compile_fail,E0308
//! fn bypass(bare: post_allocation_machine::PostAllocationMachineProgram) {
//!     let _ = entry_planning::plan(entry_planning::FunctionBodyPlanning(bare));
//! }
//! ```
//!
//! Installation binding requires a recipe issued by this planner:
//! ```compile_fail,E0308
//! fn bind(adapter: physical_recipes::native_foreign_bridge::ForeignAdapterPlan<()>) {
//!     let _ = entry_planning::plan(entry_planning::ForeignAdapterBinding(adapter));
//! }
//! ```
#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

mod body_cpu;
mod callback_stack;
pub use callback_stack::{CallbackStackEntry, CallbackStackError, derive_callback_stack};
#[path = "bridges/bridge_values.rs"]
mod bridge_values;
mod callable_entry;
#[path = "fixed_activation/fixed_activation.rs"]
mod fixed_activation;
#[path = "hosted/hosted_entry/hosted_entry.rs"]
mod hosted_entry;
#[path = "hosted/hosted_program/hosted_program.rs"]
mod hosted_program;
mod imports;
#[path = "installation_binding/installation_binding.rs"]
mod installation_binding;
#[path = "bridges/native_entry_bridge/native_entry_bridge.rs"]
mod native_entry_bridge;
#[path = "bridges/native_foreign_bridge.rs"]
mod native_foreign_bridge;
#[path = "physical/physical_entry.rs"]
mod physical_entry;
#[path = "physical/physical_stack_switch.rs"]
mod physical_stack_switch;
#[cfg(feature = "test-support")]
mod retained_call;
#[path = "hosted/windows_internet.rs"]
mod windows_internet;

/// Identifies recipes produced by physical planning. Its constructor stays
/// private to the planner; the encoder retains the identity on executable bridges.
///
/// An existing recipe cannot be reused as the key to issue different instructions.
///
/// ```compile_fail,E0308
/// use physical_recipes::native_foreign_bridge::{
///     NativeForeignBridgePlan, NativeForeignInstructions,
/// };
/// fn replace(
///     original: NativeForeignBridgePlan<entry_planning::PhysicalRecipeOrigin>,
///     other: NativeForeignInstructions,
/// ) -> NativeForeignBridgePlan<entry_planning::PhysicalRecipeOrigin> {
///     NativeForeignBridgePlan::from_planner(original.clone(), other)
/// }
/// ```
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PhysicalRecipeOrigin(());

pub use callable_entry::{CallableEntryError, PlannedCallableEntryTransport, PlannedPrivateEntry};
pub use hosted_program::{HostedProgramEntryRequest, PlannedHostedProgramEntry};
pub use imports::{BodyPreparationError, PreparedFunctionBody};
pub use installation_binding::installed_handlers::{
    Error as InstalledHandlerError, MeasuredInstalledHandler,
};
pub use installation_binding::{
    BoundBodyPublication, BoundFunctionBody, RetainedHandlerMeasurements,
};
pub use native_foreign_bridge::PlannedForeignAdapter;
pub use physical_entry::{
    PhysicalEntryPlanningRequest, PlannedPhysicalEntry, PrivatePhysicalEntry,
};

mod sealed {
    pub trait PlanningRequestSealed {
        type Output;

        fn execute(self) -> Self::Output;
    }
}

/// Sealed Stage 09 planning and installation-binding requests accepted by [`plan`].
pub trait PlanningRequest: sealed::PlanningRequestSealed {}

/// Execute one Stage 09 entry-planning or installation-binding request.
pub fn plan<R: PlanningRequest>(request: R) -> R::Output {
    request.execute()
}

/// Plan the private references, import recipes, and emission facts for one
/// Stage 07 framed body before cross-body handler measurement.
pub struct FunctionBodyPlanning(pub frame_planning::FramedNativeBody);

impl sealed::PlanningRequestSealed for FunctionBodyPlanning {
    type Output = Result<PreparedFunctionBody, BodyPreparationError>;

    fn execute(self) -> Self::Output {
        imports::plan_function_body(self.0)
    }
}

impl PlanningRequest for FunctionBodyPlanning {}

/// Plan the hosted executable entry after reachable physical frames have closed.
pub struct HostedProgramEntryPlanning<'a>(pub HostedProgramEntryRequest<'a>);

impl sealed::PlanningRequestSealed for HostedProgramEntryPlanning<'_> {
    type Output = Result<PlannedHostedProgramEntry, diagnostics::Diagnostic>;

    fn execute(self) -> Self::Output {
        hosted_program::plan_hosted_program_entry(self.0)
    }
}

impl PlanningRequest for HostedProgramEntryPlanning<'_> {}

/// Plan one cohort test's hosted executable entry sharing the compiled program's frames.
pub struct HostedCohortEntryPlanning<'a> {
    pub request: HostedProgramEntryRequest<'a>,
    pub entry: semantic_vocabulary::MachineId,
}

impl sealed::PlanningRequestSealed for HostedCohortEntryPlanning<'_> {
    type Output = Result<PlannedHostedProgramEntry, diagnostics::Diagnostic>;

    fn execute(self) -> Self::Output {
        hosted_program::plan_hosted_program_entry_for_machine(self.request, Some(self.entry))
    }
}

impl PlanningRequest for HostedCohortEntryPlanning<'_> {}

/// Plan the physical UEFI arrival entry, bridge, retained stack, and CPU scopes.
pub struct PhysicalEntryPlanning<'a>(pub PhysicalEntryPlanningRequest<'a>);

impl sealed::PlanningRequestSealed for PhysicalEntryPlanning<'_> {
    type Output = Result<PlannedPhysicalEntry, diagnostics::Diagnostic>;

    fn execute(self) -> Self::Output {
        physical_entry::plan_physical_entry(self.0)
    }
}

impl PlanningRequest for PhysicalEntryPlanning<'_> {}

/// Plan inbound ABI transport for one component or exported callable entry.
pub struct CallableEntryTransportPlanning<'a> {
    pub frame: &'a frame_planning::PhysicalFrameProgram,
    pub installations: installation_admission::EntryInstallationResources<'a>,
    pub inbound: &'a calling_conventions::BoundaryEntryPlan,
    pub inbound_ordinals: &'a [u32],
}

impl sealed::PlanningRequestSealed for CallableEntryTransportPlanning<'_> {
    type Output = Result<PlannedCallableEntryTransport, CallableEntryError>;

    fn execute(self) -> Self::Output {
        callable_entry::plan_callable_entry_transport(
            self.frame,
            self.installations,
            self.inbound,
            self.inbound_ordinals,
        )
    }
}

impl PlanningRequest for CallableEntryTransportPlanning<'_> {}

/// Plan inbound ABI transport for one compiler-private callback or handler entry.
pub struct PrivateFunctionEntryPlanning<'a> {
    pub identity: function_identity::MachineFunctionIdentity,
    pub frame: &'a frame_planning::PhysicalFrameProgram,
    pub installations: installation_admission::EntryInstallationResources<'a>,
    pub inbound: &'a calling_conventions::BoundaryEntryPlan,
    pub inbound_ordinals: &'a [u32],
    pub installed_plan: Option<physical_recipes::native_entry_bridge::InstalledInterruptEntryPlan>,
}

impl sealed::PlanningRequestSealed for PrivateFunctionEntryPlanning<'_> {
    type Output = Result<PlannedPrivateEntry, CallableEntryError>;

    fn execute(self) -> Self::Output {
        callable_entry::plan_private_function_entry(
            self.identity,
            self.frame,
            self.installations,
            self.inbound,
            self.inbound_ordinals,
            self.installed_plan,
        )
    }
}

impl PlanningRequest for PrivateFunctionEntryPlanning<'_> {}

/// Plan one runtime foreign-call adapter from its ABI bridge and import locator.
pub struct ForeignAdapterPlanning {
    pub request: calling_conventions::NativeForeignBridgeRequest,
    pub locator: target::NormalizedForeignLocator,
    pub application: [u8; 32],
}

impl sealed::PlanningRequestSealed for ForeignAdapterPlanning {
    type Output = Result<PlannedForeignAdapter, String>;

    fn execute(self) -> Self::Output {
        native_foreign_bridge::plan_foreign_adapter(self.request, self.locator, self.application)
    }
}

impl PlanningRequest for ForeignAdapterPlanning {}

/// Measure one retained installed interrupt handler before cross-body binding.
pub struct InstalledHandlerMeasurement<'a> {
    pub identity: function_identity::MachineFunctionIdentity,
    pub body: &'a PreparedFunctionBody,
    pub entry: &'a PlannedPrivateEntry,
}

impl sealed::PlanningRequestSealed for InstalledHandlerMeasurement<'_> {
    type Output = Result<MeasuredInstalledHandler, InstalledHandlerError>;

    fn execute(self) -> Self::Output {
        let bridge = self.entry.bridge().ok_or(InstalledHandlerError::Mismatch(
            "installed handler has no arrival bridge",
        ))?;
        installation_binding::installed_handlers::measure_installed_handler(
            self.identity,
            &self.body.program().frame,
            self.body.facts(),
            self.body.installations(),
            bridge,
            self.entry.cpu_state(),
        )
    }
}

impl PlanningRequest for InstalledHandlerMeasurement<'_> {}

/// Bind one prepared function body against retained handler measurements and
/// an optional physical stack root, issuing a Stage 11-ready [`BoundFunctionBody`].
pub struct FunctionBodyBinding<'a> {
    pub body: PreparedFunctionBody,
    pub handlers: &'a RetainedHandlerMeasurements,
    pub root: Option<installation_conditions::InstalledPhysicalStackRoot>,
}

impl sealed::PlanningRequestSealed for FunctionBodyBinding<'_> {
    type Output = Result<BoundFunctionBody, &'static str>;

    fn execute(self) -> Self::Output {
        installation_binding::bind_function_body(self.body, self.handlers, self.root)
    }
}

impl PlanningRequest for FunctionBodyBinding<'_> {}

/// Bind one planned hosted program entry for Stage 11 encoding.
pub struct HostedEntryBinding(pub PlannedHostedProgramEntry);

impl sealed::PlanningRequestSealed for HostedEntryBinding {
    type Output = bound_framed_machine::entries::BoundHostedEntry<
        PhysicalRecipeOrigin,
        physical_recipes::hosted_program::HostedProgramContext<
            program_entry_contracts::hosted_receiver::AdmittedHostedReceiver,
        >,
    >;

    fn execute(self) -> Self::Output {
        installation_binding::entries::bind_hosted_entry(self.0)
    }
}

impl PlanningRequest for HostedEntryBinding {}

/// Bind one planned physical program entry for Stage 11 encoding.
pub struct PhysicalEntryBinding(pub PlannedPhysicalEntry);

impl sealed::PlanningRequestSealed for PhysicalEntryBinding {
    type Output = bound_framed_machine::entries::BoundPhysicalEntry<
        PhysicalRecipeOrigin,
        physical_recipes::physical_entry::PhysicalEntryContext<
            program_entry_contracts::AdmittedPhysicalEntry,
            program_entry_contracts::ProgramEntryPhysicalContractPlan,
        >,
    >;

    fn execute(self) -> Self::Output {
        installation_binding::entries::bind_physical_entry(self.0)
    }
}

impl PlanningRequest for PhysicalEntryBinding {}

/// Bind one planned exported callable entry for Stage 11 encoding.
pub struct CallableEntryBinding(pub PlannedCallableEntryTransport);

impl sealed::PlanningRequestSealed for CallableEntryBinding {
    type Output = bound_framed_machine::entries::BoundCallableEntry<PhysicalRecipeOrigin>;

    fn execute(self) -> Self::Output {
        installation_binding::entries::bind_callable_entry(self.0)
    }
}

impl PlanningRequest for CallableEntryBinding {}

/// Bind one planned compiler-private entry for Stage 11 encoding.
pub struct PrivateEntryBinding(pub PlannedPrivateEntry);

impl sealed::PlanningRequestSealed for PrivateEntryBinding {
    type Output = bound_framed_machine::entries::BoundPrivateEntry<PhysicalRecipeOrigin>;

    fn execute(self) -> Self::Output {
        installation_binding::entries::bind_private_entry(self.0)
    }
}

impl PlanningRequest for PrivateEntryBinding {}

/// Bind one planned foreign runtime adapter for Stage 11 encoding.
pub struct ForeignAdapterBinding(pub PlannedForeignAdapter);

impl sealed::PlanningRequestSealed for ForeignAdapterBinding {
    type Output = bound_framed_machine::entries::BoundForeignAdapter<PhysicalRecipeOrigin>;

    fn execute(self) -> Self::Output {
        installation_binding::entries::bind_foreign_adapter(self.0)
    }
}

impl PlanningRequest for ForeignAdapterBinding {}

/// Internal recipe planners exposed only for integration and encoding tests.
#[cfg(feature = "test-support")]
pub mod test_support {
    pub mod body_cpu {
        pub use crate::body_cpu::plan;
    }
    pub mod fixed_activation {
        pub use crate::fixed_activation::plan_transfer;
    }
    pub mod hosted_entry {
        pub use crate::hosted_entry::{ReceiverStorage, plan_hosted_entry};
    }
    pub use crate::imports::plan_import_program;
    pub mod native_entry_bridge {
        pub use crate::native_entry_bridge::{
            NativeEntryBridgeError, NativeEntryBridgeRequest, NativeEntryParameter,
            plan_installed_interrupt_entry_bridge, plan_native_entry_bridge,
        };
    }
    pub mod native_foreign_bridge {
        pub use crate::native_foreign_bridge::{
            NativeForeignBridgeError, NativeForeignBridgeRequest, plan_native_foreign_bridge,
        };
    }
    pub mod physical_stack_switch {
        pub use crate::physical_stack_switch::plan;
    }
    pub mod retained_call {
        pub use crate::retained_call::plan_returning_job_bridge;
    }
    pub mod windows_internet {
        pub use crate::windows_internet::plan_windows_internet_provider;
    }
}
