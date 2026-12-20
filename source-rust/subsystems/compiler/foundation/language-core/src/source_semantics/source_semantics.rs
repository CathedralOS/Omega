// We define the target-neutral source-semantics vocabulary shared by name
// resolution, typing, lowering, and package verification: pattern decomposition
// selectors, local binding roles, multiplicity and erasure lattices, carry
// policies across execution boundaries, the 3-state operational effect modality
// lattice (`Never` / `May` / `Must`), call-site waiting acknowledgements,
// reference access attenuation, and domain metadata tags. Each algebraic law
// lives directly on its value type (`CarryPolicy::permits` and `intersect`,
// `OperationalModality::satisfies`, `ReferenceAccess::forms`) so every compiler
// pass checks the same lattice rules without re-encoding them.

// We intentionally keep this module free of AST arenas, type inference state,
// and borrow-checking diagnostics; those belong in `source-to-psi`.

pub mod callable_contract;

pub mod contract_result;

#[path = "place_root/place_root.rs"]
pub mod place_root;

#[path = "receiver_binding/receiver_binding.rs"]
pub mod receiver_binding;

/// A decomposition reads either ordinary fields or the case-only component
/// of the same value. Selecting cases creates no storage or access authority.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default, record_storage::Record)]
pub enum PatternComponent {
    #[default]
    Fields,
    Case,
}

/// How one row of a data pattern picks the part of its subject it binds or
/// waives. A named row gives a field's declared name. A positional row gives
/// the field's place in declaration order, and its written name is only the
/// binding. A final `..` stands for every field no earlier row took.
///
/// Typing replaces `Position` and `Rest` rows by the fields they select once
/// it knows the subject's record, so later stages read named rows only.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default, record_storage::Record)]
pub enum PatternSelector {
    #[default]
    Name,
    Position(u32),
    Rest,
}

/// The parser's purpose for a local, independent of its diagnostic name and
/// relevance. Pattern markers retain coverage metadata but do not capture an
/// owned runtime value; their per-field bindings are ordinary values.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default, record_storage::Record)]
pub enum LocalBindingRole {
    #[default]
    Value,
    DispatchSubject, // Evaluates subject before arm selection; typed preparation chooses copy or place observation.
    AssemblyRegister, // A physical register is unavailable until the entry plan or an instruction initializes it.
    AtomicObservedResult, // Reserved immutable binding established by the associated atomic event.
    RecordPattern,
    ArmPattern,
    /// A prepared private dispatch capture of existing storage.
    DispatchObservation,
}

impl LocalBindingRole {
    pub const fn is_runtime_binding(self) -> bool {
        matches!(
            self,
            Self::Value
                | Self::DispatchSubject
                | Self::DispatchObservation
                | Self::AtomicObservedResult
                | Self::AssemblyRegister
        )
    }

    pub const fn has_ordinary_initializer(self) -> bool {
        matches!(
            self,
            Self::Value | Self::DispatchSubject | Self::DispatchObservation
        )
    }
}

#[derive(
    Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Default, Hash, record_storage::Record,
)]
pub enum Multiplicity {
    Unrestricted, // Freely duplicable and discardable (`[copy]`).
    #[default]
    Affine, // Use at most once; silent discard is legal (ordinary data).
    Linear,       // Use exactly once; discard is an error (`[linear]`).
}

#[derive(
    Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default, record_storage::Record,
)]
pub enum BindingRelevance {
    #[default]
    Relevant, // Ordinary binding with runtime representation.
    Erased, // Proof-side binding authored with `[erased]`.
}

impl BindingRelevance {
    pub const fn is_erased(self) -> bool {
        matches!(self, Self::Erased)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default, record_storage::Record)]
pub enum DataSupplyMode {
    #[default]
    CheckedShape,
    BoundaryOpaque,
}

#[derive(
    Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default, record_storage::Record,
)]
pub enum CarrySuspension {
    #[default]
    Forbidden,
    Allowed,
}

#[derive(
    Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default, record_storage::Record,
)]
pub enum CarryCpu {
    #[default]
    Origin,
    Any,
}

#[derive(
    Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default, record_storage::Record,
)]
pub enum CarryHostThread {
    #[default]
    Origin,
    Any,
}

#[derive(
    Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default, record_storage::Record,
)]
pub enum CarryAddress {
    #[default]
    Stable,
    Movable,
}

#[derive(
    Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default, record_storage::Record,
)]
pub struct CarryPolicy {
    pub suspension: CarrySuspension, // Default `Forbidden`: value may not live across a suspension point.
    pub cpu: CarryCpu,               // Default `Origin`: value must stay on the originating CPU.
    pub host_thread: CarryHostThread, // Default `Origin`: value must stay on the originating OS thread.
    pub address: CarryAddress, // Default `Stable`: storage address must not relocate while held.
}

impl CarryPolicy {
    pub const STRICT: Self = Self {
        suspension: CarrySuspension::Forbidden,
        cpu: CarryCpu::Origin,
        host_thread: CarryHostThread::Origin,
        address: CarryAddress::Stable,
    };

    pub const PERMISSIVE: Self = Self {
        suspension: CarrySuspension::Allowed,
        cpu: CarryCpu::Any,
        host_thread: CarryHostThread::Any,
        address: CarryAddress::Movable,
    };

    pub const fn permits(self, required: Self) -> bool {
        (matches!(required.suspension, CarrySuspension::Forbidden)
            || matches!(self.suspension, CarrySuspension::Allowed))
            && (matches!(required.cpu, CarryCpu::Origin) || matches!(self.cpu, CarryCpu::Any))
            && (matches!(required.host_thread, CarryHostThread::Origin)
                || matches!(self.host_thread, CarryHostThread::Any))
            && (matches!(required.address, CarryAddress::Stable)
                || matches!(self.address, CarryAddress::Movable))
    }

    pub const fn intersect(self, other: Self) -> Self {
        Self {
            suspension: if matches!(self.suspension, CarrySuspension::Allowed)
                && matches!(other.suspension, CarrySuspension::Allowed)
            {
                CarrySuspension::Allowed
            } else {
                CarrySuspension::Forbidden
            },
            cpu: if matches!(self.cpu, CarryCpu::Any) && matches!(other.cpu, CarryCpu::Any) {
                CarryCpu::Any
            } else {
                CarryCpu::Origin
            },
            host_thread: if matches!(self.host_thread, CarryHostThread::Any)
                && matches!(other.host_thread, CarryHostThread::Any)
            {
                CarryHostThread::Any
            } else {
                CarryHostThread::Origin
            },
            address: if matches!(self.address, CarryAddress::Movable)
                && matches!(other.address, CarryAddress::Movable)
            {
                CarryAddress::Movable
            } else {
                CarryAddress::Stable
            },
        }
    }
}

impl std::fmt::Display for CarryPolicy {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let suspension = match self.suspension {
            CarrySuspension::Forbidden => "forbidden",
            CarrySuspension::Allowed => "allowed",
        };
        let cpu = match self.cpu {
            CarryCpu::Origin => "same",
            CarryCpu::Any => "any",
        };
        let thread = match self.host_thread {
            CarryHostThread::Origin => "same",
            CarryHostThread::Any => "any",
        };
        let address = match self.address {
            CarryAddress::Stable => "stable",
            CarryAddress::Movable => "movable",
        };
        write!(
            formatter,
            "carry(suspension: {suspension}, cpu: {cpu}, thread: {thread}, address: {address})"
        )
    }
}

/// 3-state modality lattice for operational effects (`suspends`, `blocks`, `crashes`):
/// - `Never`: `{ no }` (omitted default — guaranteed not to occur)
/// - `May`:   `{ no, yes }` (`?` suffix — may or may not occur; covers both `Never` and `Must`)
/// - `Must`:  `{ yes }` (bare keyword — guaranteed to occur on every normal path)
#[derive(
    Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default, record_storage::Record,
)]
pub enum OperationalModality {
    #[default]
    Never,
    May,
    Must,
}

impl OperationalModality {
    pub const fn is_possible(self) -> bool {
        !matches!(self, Self::Never)
    }

    pub const fn is_guaranteed(self) -> bool {
        matches!(self, Self::Must)
    }

    /// Set-inclusion check: `self ⊆ ceiling`.
    /// Both `Never` (`{ no }`) and `Must` (`{ yes }`) satisfy `May` (`{ no, yes }`).
    pub const fn satisfies(self, ceiling: Self) -> bool {
        match ceiling {
            Self::May => true,
            Self::Never => matches!(self, Self::Never),
            Self::Must => matches!(self, Self::Must),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default, record_storage::Record)]
pub struct CallOperationalAcknowledgement {
    pub origin: CallOperationalAcknowledgementOrigin, // Whether authored in source or synthesized by the compiler.
    pub suspend_modality: OperationalModality, // Ceiling acknowledged for the callee's `suspends` axis.
    pub block_modality: OperationalModality, // Ceiling acknowledged for the callee's `blocks` axis.
}

impl CallOperationalAcknowledgement {
    /// Returns whether either waiting axis carries an acknowledgement.
    pub const fn has_waiting_acknowledgement(self) -> bool {
        self.suspend_modality.is_possible() || self.block_modality.is_possible()
    }

    /// Acknowledgements cover the actual envelope's independent waiting axes
    /// under the 3-state modality lattice.
    #[cfg(test)]
    pub fn require_modalities(
        self,
        suspends: OperationalModality,
        blocks: OperationalModality,
    ) -> Result<(), &'static str> {
        let acknowledged_suspend = self.suspend_modality;
        let acknowledged_block = self.block_modality;
        let suspend_ok = suspends.satisfies(acknowledged_suspend);
        let block_ok = blocks.satisfies(acknowledged_block);
        match (!suspend_ok, !block_ok) {
            (true, true) => Err(
                "call that may suspend and block needs matching `suspends`/`blocks` acknowledgements",
            ),
            (true, false) => match (suspends, acknowledged_suspend) {
                (
                    OperationalModality::Never | OperationalModality::May,
                    OperationalModality::Must,
                ) => Err(
                    "bare `suspends` acknowledgement requires a guaranteed-suspending callee; write `suspends?` for a possibly-suspending call",
                ),
                _ => Err("call that may suspend needs a `suspends?` or `suspends` acknowledgement"),
            },
            (false, true) => match (blocks, acknowledged_block) {
                (
                    OperationalModality::Never | OperationalModality::May,
                    OperationalModality::Must,
                ) => Err(
                    "bare `blocks` acknowledgement requires a guaranteed-blocking callee; write `blocks?` for a possibly-blocking call",
                ),
                _ => Err("call that may block needs a `blocks?` or `blocks` acknowledgement"),
            },
            (false, false) => Ok(()),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default, record_storage::Record)]
pub enum CallOperationalAcknowledgementOrigin {
    #[default]
    Source,
    CompilerSynthesized,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default, record_storage::Record)]
pub enum DomainPredicatePresence {
    #[default]
    Absent,
    Present,
}

#[derive(
    Debug, Clone, Copy, Default, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record,
)]
pub enum ReferenceAccess {
    #[default]
    Shared,
    Mutable,
    WriteOnly, // Exclusive like Mutable, but grants no observation of the referent.
}

impl ReferenceAccess {
    pub const fn is_exclusive(self) -> bool {
        matches!(self, Self::Mutable | Self::WriteOnly)
    }

    pub const fn is_readable(self) -> bool {
        !matches!(self, Self::WriteOnly)
    }

    /// Whether a loan formed at this access may hand `lent` to its holder.
    /// loans.md, "Reborrow lineage and access": a Mutable parent may form a
    /// Shared child, "Freeze mutation until the complete shared cohort
    /// ends", and "Attenuation never changes the parent's original access".
    /// So `@mutable place` written for a `@T` formal is an exclusive formation
    /// that lends shared access. A write-only formal receives only the
    /// parent's write permission.
    pub const fn forms(self, lent: Self) -> bool {
        matches!(
            (self, lent),
            (Self::Shared, Self::Shared)
                | (
                    Self::Mutable,
                    Self::Mutable | Self::Shared | Self::WriteOnly
                )
                | (Self::WriteOnly, Self::WriteOnly)
        )
    }

    pub const fn borrow_prefix(self) -> &'static str {
        match self {
            Self::Mutable => "@mutable ",
            Self::WriteOnly => "@write ",
            Self::Shared => "@",
        }
    }

    pub const fn name(self) -> &'static str {
        match self {
            Self::Shared => "shared",
            Self::Mutable => "mutable",
            Self::WriteOnly => "write_only",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub enum DomainClassification {
    ProgressProfile,
}

impl DomainClassification {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::ProgressProfile => "progress_profile",
        }
    }
}

impl DomainPredicatePresence {
    pub const fn is_present(self) -> bool {
        matches!(self, Self::Present)
    }

    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Absent => "bodyless",
            Self::Present => "present",
        }
    }
}

#[cfg(test)]
mod domain_predicate_presence_tests;

#[cfg(test)]
mod call_acknowledgement_tests;

#[cfg(test)]
mod reference_access_tests;
