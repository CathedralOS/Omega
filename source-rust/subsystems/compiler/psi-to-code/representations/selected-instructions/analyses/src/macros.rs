// Support macros that stamp out receipt structs, `Validated*` plan carriers,
// forwarding accessors, and sealed-analysis trait impls across this crate,
// stage 06, and stage 07.

//! Shared receipt, plan-carrier, and sealed-analysis macros exported at the
//! crate root for `selected-instruction-analyses`, stage 06, and stage 07.

#[macro_export]
macro_rules! shared_analysis_identity_accessors {
    ($visibility:vis) => {
        $visibility const fn register_environment(
            self,
        ) -> TargetRegisterEnvironmentIdentity {
            self.register_environment
        }
        $visibility const fn allocator_availability(
            self,
        ) -> AllocatorAvailabilityIdentity {
            self.allocator_availability
        }
        $visibility const fn optimization_unit(self) -> OptimizationUnitIdentity {
            self.optimization_unit
        }
        $visibility const fn work_schedule(self) -> WorkScheduleIdentity {
            self.work_schedule
        }
    };
}

#[macro_export]
macro_rules! receipt_accessor_rows {
    (ref $name:ident { $( $(#[$meta:meta])* $field:ident : $ty:ty ),* $(,)? }) => {
        $( $(#[$meta])* pub const fn $field(&self) -> $ty { self.$field } )*
    };
    (borrow $name:ident { $( $(#[$meta:meta])* $field:ident : $ty:ty ),* $(,)? }) => {
        $( $(#[$meta])* pub const fn $field(&self) -> $ty { &self.$field } )*
    };
    ($name:ident { $( $(#[$meta:meta])* $field:ident : $ty:ty ),* $(,)? }) => {
        $( $(#[$meta])* pub const fn $field(self) -> $ty { self.$field } )*
    };
    (nested $name:ident, $row:ident { $( $(#[$meta:meta])* $field:ident : $ty:ty ),* $(,)? }) => {
        $( $(#[$meta])* pub const fn $field(self) -> $ty { self.$row.$field() } )*
    };
}

#[macro_export]
macro_rules! copy_receipt {
    (
        $(#[$meta:meta])*
        $vis:vis struct $name:ident {
            $(
                $(#[$fmeta:meta])*
                $fvis:vis $field:ident : $ty:ty
            ),* $(,)?
        }
    ) => {
        $(#[$meta])*
        $vis struct $name {
            $(
                $(#[$fmeta])*
                $fvis $field: $ty
            ),*
        }

        impl $name {
            receipt_accessor_rows!($name {
                $($(#[$fmeta])* $field: $ty),*
            });
        }
    };
}

#[macro_export]
macro_rules! staged_producer_accessors {
    ($producer:ident; $($row:ident),* $(,)?) => {
        $( staged_producer_accessors!(@row $producer, $row); )*
    };
    (@row $producer:ident, selected) => {
        pub const fn selected(&self) -> &SelectedProgram {
            self.$producer.selected()
        }
    };
    (@row $producer:ident, liveness) => {
        pub const fn liveness(&self) -> &ValidatedLiveness {
            self.$producer.liveness()
        }
    };
    (@row $producer:ident, ranges) => {
        pub const fn ranges(&self) -> &ValidatedLiveRanges {
            self.$producer.ranges()
        }
    };
    (@row $producer:ident, register_environment) => {
        pub const fn register_environment(&self) -> &ValidatedTargetRegisterEnvironment {
            self.$producer.register_environment()
        }
    };
    (@row $producer:ident, allocator_availability) => {
        pub const fn allocator_availability(&self) -> &ValidatedAllocatorAvailability {
            self.$producer.allocator_availability()
        }
    };
    (@row $producer:ident, source_legality_stage) => {
        pub const fn source_legality_stage(&self) -> &StagedOptimizedAllocationLegality {
            self.$producer.source_legality_stage()
        }
    };
    (@row $producer:ident, record) => {
        pub const fn record(&self) -> &$crate::SelectedOptimizationRecord {
            self.$producer.record()
        }
    };
    (@row $producer:ident, selections) => {
        pub fn selections(&self) -> &OptimizationSelections {
            self.$producer.selections()
        }
    };
    (@row $producer:ident, budget_per_pass) => {
        pub fn budget_per_pass(&self) -> OptimizationWorkBudget {
            self.$producer.budget_per_pass()
        }
    };
}

#[macro_export]
macro_rules! validated_analysis_accessors {
    () => {
        pub const fn liveness(&self) -> &ValidatedLiveness {
            &self.liveness
        }
        pub const fn ranges(&self) -> &ValidatedLiveRanges {
            &self.ranges
        }
        pub const fn legality(&self) -> &ValidatedAllocationLegality {
            &self.legality
        }
    };
}

#[macro_export]
macro_rules! work_defect_conversion {
    ($($error:ty),+ $(,)?) => {$(
        impl From<WorkDefect> for $error {
            fn from(defect: WorkDefect) -> Self {
                Self::Work(defect)
            }
        }
    )+};
}

#[macro_export]
macro_rules! validated_plan_carrier {
    ($carrier:ident : $plan:ty) => {
        #[derive(Debug, Clone, PartialEq, Eq)]
        pub struct $carrier {
            pub(crate) plan: $plan,
        }

        impl $carrier {
            pub const fn plan(&self) -> &$plan {
                &self.plan
            }
        }
    };
    ($carrier:ident : $plan:ty, $receipt:ty) => {
        #[derive(Debug, Clone, PartialEq, Eq)]
        pub struct $carrier {
            pub(crate) plan: $plan,
            pub(crate) receipt: $receipt,
        }

        impl $carrier {
            pub const fn plan(&self) -> &$plan {
                &self.plan
            }

            receipt_accessor_rows!(ref $carrier {
                receipt: $receipt,
            });
        }
    };
}

#[macro_export]
macro_rules! shared_plan_carrier {
    (
        $carrier:ident : $plan:ty, $receipt:ty {
            $( $(#[$meta:meta])* $vis:vis $field:ident : $ty:ty ),* $(,)?
        }
    ) => {
        #[derive(Debug, Clone, PartialEq, Eq)]
        pub struct $carrier {
            pub(crate) plan: std::sync::Arc<$plan>,
            pub(crate) receipt: $receipt,
            $($(#[$meta])* $vis $field: $ty,)*
        }

        impl $carrier {
            pub fn plan(&self) -> &$plan {
                &self.plan
            }

            receipt_accessor_rows!(ref $carrier {
                receipt: $receipt,
            });
        }
    };
}

#[macro_export]
macro_rules! seal_plan {
    (
        $seal:ident($plan:ty) -> $carrier:ident : $receipt:ident, $error:ty
        { $($field:ident),* $(,)? }
    ) => {
        pub(crate) fn $seal(candidate: $plan) -> Result<$carrier, $error> {
            let receipt = $receipt {
                $($field: candidate.$field,)*
            };
            Ok($carrier {
                plan: candidate,
                receipt,
            })
        }
    };
}

#[macro_export]
macro_rules! failed_display {
    ($type:ty, $message:literal) => {
        impl std::fmt::Display for $type {
            fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                write!(formatter, concat!($message, ": {:?}"), self)
            }
        }

        impl std::error::Error for $type {}
    };
}

#[macro_export]
macro_rules! validated_transformed_receipt {
    (
        $(#[$carrier_doc:meta])*
        $name:ident, $receipt:ident
    ) => {
        $(#[$carrier_doc])*
        #[derive(Debug, Clone, PartialEq, Eq)]
        pub struct $name {
            transformed: Arc<SelectedInstructionPlan>,
            receipt: $receipt,
        }

        impl $name {
            pub fn transformed(&self) -> &SelectedInstructionPlan {
                &self.transformed
            }

            pub fn shared_transformed(&self) -> Arc<SelectedInstructionPlan> {
                Arc::clone(&self.transformed)
            }

            pub const fn receipt(&self) -> &$receipt {
                &self.receipt
            }
        }
    };
}

#[macro_export]
macro_rules! receipt_selected_identities {
    ($name:ident) => {
        impl $name {
            /// The program the rewrite read.
            pub fn source_selected(
                &self,
            ) -> &std::sync::Arc<$crate::validated_selected_support::SelectedInstructionPlan> {
                &self.source_selected
            }
            /// The program the rewrite produced.
            pub fn transformed_selected(
                &self,
            ) -> &std::sync::Arc<$crate::validated_selected_support::SelectedInstructionPlan> {
                &self.transformed_selected
            }
            pub const fn optimization_unit(&self) -> OptimizationUnitIdentity {
                self.optimization_unit
            }
            pub const fn work_schedule(&self) -> WorkScheduleIdentity {
                self.work_schedule
            }
        }
    };
}

#[macro_export]
macro_rules! rewrite_receipt {
    (
        $receipt:ident {
            $( $(#[$meta:meta])* $field:ident : $ty:ty ),* $(,)?
        }
    ) => {
        #[derive(Debug, Clone, PartialEq, Eq)]
        pub struct $receipt {
            source_selected: std::sync::Arc<$crate::validated_selected_support::SelectedInstructionPlan>,
            transformed_selected: std::sync::Arc<$crate::validated_selected_support::SelectedInstructionPlan>,
            optimization_unit: OptimizationUnitIdentity,
            work_schedule: WorkScheduleIdentity,
            $($(#[$meta])* $field: $ty,)*
        }

        impl $receipt {
            receipt_accessor_rows!(ref $receipt {
                $($(#[$meta])* $field: $ty),*
            });
        }

        receipt_selected_identities!($receipt);
    };
    ($receipt:ident) => {
        #[derive(Debug, Clone, PartialEq, Eq)]
        pub struct $receipt {
            source_selected: std::sync::Arc<$crate::validated_selected_support::SelectedInstructionPlan>,
            transformed_selected: std::sync::Arc<$crate::validated_selected_support::SelectedInstructionPlan>,
            optimization_unit: OptimizationUnitIdentity,
            work_schedule: WorkScheduleIdentity,
        }

        receipt_selected_identities!($receipt);
    };
}

/// Admits a validated rewrite result as a `ValidatedSelectedAnalysis`.
///
/// `validated_selected_analysis!(Name)` also implements `SelectedProgramView`
/// for a type that exposes `transformed()`, `shared_transformed()` and a
/// `receipt()` naming the transformed program, its optimization unit and its
/// work schedule. `validated_selected_analysis!(@sealed Name)` only admits the
/// type, for one that implements `SelectedProgramView` itself.
#[macro_export]
macro_rules! validated_selected_analysis {
    (@sealed $name:ty) => {
        impl $crate::validated_selected_support::Sealed for $name {}
        impl $crate::ValidatedSelectedAnalysis for $name {}
    };
    ($name:ident) => {
        $crate::validated_selected_analysis!(@sealed $name);

        impl $crate::SelectedProgramView for $name {
            fn selected_plan(&self) -> &$crate::validated_selected_support::SelectedInstructionPlan {
                self.transformed()
            }
            fn shared_selected_plan(
                &self,
            ) -> std::sync::Arc<$crate::validated_selected_support::SelectedInstructionPlan> {
                self.shared_transformed()
            }
            fn optimization_unit_identity(
                &self,
            ) -> $crate::validated_selected_support::OptimizationUnitIdentity {
                self.receipt().optimization_unit()
            }
            fn work_schedule_identity(
                &self,
            ) -> $crate::validated_selected_support::WorkScheduleIdentity {
                self.receipt().work_schedule()
            }
        }
    };
}
