/*
We hold the register-home staging `stage_register_allocation` runs: baseline
home custody (`baseline`), the three allocation procedures a selected recovery
catalog entry chooses among (`recovery`), iterative physical victim spilling
and splitting (`runtime_spill`), and the `PostAllocationOptimizationManifest`
every procedure publishes (`post_allocation_manifest`). The program's Omega 04
history arrives in its legality stage's `SelectedOptimizationRecord` and enters
the manifest as evidence; no procedure branches on it.
*/

macro_rules! assignment_context_accessors {
    () => {
        pub const fn homes(&self) -> &crate::allocation::AssignedRegisterHomes {
            &self.homes
        }
        pub const fn post_allocation_manifest(
            &self,
        ) -> &crate::allocation::ValidatedPostAllocationOptimizationManifest {
            &self.manifest
        }
    };
}

macro_rules! admitted_stage_accessors {
    (const $vis:vis, $stage:ident $(. $step:ident())*) => {
        admitted_stage_accessors!(const $vis, $stage $(. $step())*, selections $stage $(. $step())*);
    };
    (const $vis:vis, $stage:ident $(. $step:ident())*, selections $selections:ident $(. $selection_step:ident())*) => {
        $vis const fn register_environment(
            &self,
        ) -> &register_environment::ValidatedTargetRegisterEnvironment {
            self.$stage$(.$step())*.register_environment()
        }
        $vis fn selections(&self) -> &optimization_core::OptimizationSelections {
            self.$selections$(.$selection_step())*.selections()
        }
        $vis fn budget_per_pass(&self) -> optimization_core::OptimizationWorkBudget {
            self.$stage$(.$step())*.budget_per_pass()
        }
    };
    (fn $vis:vis, $method:ident) => {
        $vis fn register_environment(
            &self,
        ) -> &register_environment::ValidatedTargetRegisterEnvironment {
            self.$method().register_environment()
        }
        $vis fn selections(&self) -> &optimization_core::OptimizationSelections {
            self.$method().selections()
        }
        $vis fn budget_per_pass(&self) -> optimization_core::OptimizationWorkBudget {
            self.$method().budget_per_pass()
        }
    };
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PostHomeCustodyReceipt<Source> {
    source: Source,
    function_count: usize,
    assignment_count: usize,
}

impl<Source> PostHomeCustodyReceipt<Source> {
    pub(crate) fn new(source: Source, homes: crate::allocation::RegisterHomeReceipt) -> Self {
        Self {
            source,
            function_count: homes.function_count(),
            assignment_count: homes.assignment_count(),
        }
    }

    receipt_accessor_rows!(borrow PostHomeCustodyReceipt {
        source: &Source,
    });
    receipt_accessor_rows!(ref PostHomeCustodyReceipt {
        function_count: usize,
        assignment_count: usize,
    });
}

#[path = "assignment/baseline/baseline.rs"]
pub(crate) mod baseline;
pub(super) use crate::allocation::home_assignment;
#[path = "assignment/post_allocation_manifest/post_allocation_manifest.rs"]
pub(crate) mod post_allocation_manifest;
pub(crate) mod recovery;
#[path = "assignment/runtime_spill/runtime_spill.rs"]
pub(crate) mod runtime_spill;
pub(crate) mod same_home;
