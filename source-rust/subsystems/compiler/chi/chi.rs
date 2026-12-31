//! Chi: Omega's structured program input IR, pure builder, borrowed views,
//! and sealed `AdmittedChi` handoff representation.
//!
//! Scope boundary: this crate owns only the target-neutral in-memory IR,
//! flat SoA storage, read-only borrowed views, pure builder, and sealed
//! `AdmittedChi` carrier. External validation lives in `chi-admission` and
//! versioned wire encoding lives in `chi-wire`.

#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

pub mod builder;
pub mod ids;
pub mod ir;
pub mod string_pool;
pub mod types;

pub use builder::{ChiBuilder, MachineSpec};
pub use ids::{
    ChiExprId, ChiPropId, ChiRange, ChiStmtId, ChiStrId, ChiTermId, ChiTypeId,
    ResolvedHostMachineId, ResolvedHostNominalId,
};
pub use ir::{
    ChiBinaryOp, ChiCallTarget, ChiCompareOp, ChiCrashCause, ChiExprKind, ChiFieldInit, ChiMachine,
    ChiMatchArm, ChiPattern, ChiPropKind, ChiRanking, ChiSimdOp, ChiStmtKind, ChiTermBinaryOp,
    ChiTermKind, ChiUnaryOp,
};
pub use string_pool::{StringPool, StringPoolOverflow, StringPoolView};
pub use types::{
    ChiBorrowMode, ChiImportedMachine, ChiImportedNominal, ChiLocalNominal, ChiMultiplicity,
    ChiNominalKind, ChiOrigin, ChiOverflowPolicy, ChiParameter, ChiRecordField, ChiScalarType,
    ChiSecrecy, ChiSumCase, ChiType,
};

/// Owned flat SoA backing storage for an untrusted Chi module.
///
/// Callers may retain a `ChiModule` across compilation waves and call
/// [`ChiModule::clear`] (or [`ChiBuilder::new`]) to reuse allocations without
/// reallocating every flat table.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct ChiModule {
    pub strings: StringPool,
    pub types: Vec<ChiType>,
    pub local_nominals: Vec<ChiLocalNominal>,
    pub record_fields: Vec<ChiRecordField>,
    pub sum_cases: Vec<ChiSumCase>,
    pub imported_nominals: Vec<ChiImportedNominal>,
    pub type_arg_ids: Vec<ChiTypeId>,
    pub imported_machines: Vec<ChiImportedMachine>,
    pub parameters: Vec<ChiParameter>,
    pub reach_names: Vec<ChiStrId>,
    pub crash_causes: Vec<ChiCrashCause>,
    pub terms: Vec<ChiTermKind>,
    pub term_origins: Vec<ChiOrigin>,
    pub term_lists: Vec<ChiTermId>,
    pub props: Vec<ChiPropKind>,
    pub prop_origins: Vec<ChiOrigin>,
    pub prop_lists: Vec<ChiPropId>,
    pub exprs: Vec<ChiExprKind>,
    pub expr_origins: Vec<ChiOrigin>,
    pub expr_args: Vec<ChiExprId>,
    pub field_inits: Vec<ChiFieldInit>,
    pub stmts: Vec<ChiStmtKind>,
    pub stmt_origins: Vec<ChiOrigin>,
    pub stmt_lists: Vec<ChiStmtId>,
    pub match_arms: Vec<ChiMatchArm>,
    pub machines: Vec<ChiMachine>,
    pub entry_machine: Option<u32>,
}

impl ChiModule {
    pub fn new() -> Self {
        Self::default()
    }

    /// Clear all tables while keeping allocated capacities for wave reuse.
    pub fn clear(&mut self) {
        self.strings.clear();
        self.types.clear();
        self.local_nominals.clear();
        self.record_fields.clear();
        self.sum_cases.clear();
        self.imported_nominals.clear();
        self.type_arg_ids.clear();
        self.imported_machines.clear();
        self.parameters.clear();
        self.reach_names.clear();
        self.crash_causes.clear();
        self.terms.clear();
        self.term_origins.clear();
        self.term_lists.clear();
        self.props.clear();
        self.prop_origins.clear();
        self.prop_lists.clear();
        self.exprs.clear();
        self.expr_origins.clear();
        self.expr_args.clear();
        self.field_inits.clear();
        self.stmts.clear();
        self.stmt_origins.clear();
        self.stmt_lists.clear();
        self.match_arms.clear();
        self.machines.clear();
        self.entry_machine = None;
    }

    /// Borrow a zero-copy read-only [`ChiModuleView`] over all flat tables.
    #[inline]
    pub fn view(&self) -> ChiModuleView<'_> {
        ChiModuleView {
            strings: self.strings.view(),
            types: &self.types,
            local_nominals: &self.local_nominals,
            record_fields: &self.record_fields,
            sum_cases: &self.sum_cases,
            imported_nominals: &self.imported_nominals,
            type_arg_ids: &self.type_arg_ids,
            imported_machines: &self.imported_machines,
            parameters: &self.parameters,
            reach_names: &self.reach_names,
            crash_causes: &self.crash_causes,
            terms: &self.terms,
            term_origins: &self.term_origins,
            term_lists: &self.term_lists,
            props: &self.props,
            prop_origins: &self.prop_origins,
            prop_lists: &self.prop_lists,
            exprs: &self.exprs,
            expr_origins: &self.expr_origins,
            expr_args: &self.expr_args,
            field_inits: &self.field_inits,
            stmts: &self.stmts,
            stmt_origins: &self.stmt_origins,
            stmt_lists: &self.stmt_lists,
            match_arms: &self.match_arms,
            machines: &self.machines,
            entry_machine: self.entry_machine,
        }
    }
}

/// Zero-copy, borrowed read-only view over all flat SoA tables of a Chi module.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ChiModuleView<'a> {
    pub strings: StringPoolView<'a>,
    pub types: &'a [ChiType],
    pub local_nominals: &'a [ChiLocalNominal],
    pub record_fields: &'a [ChiRecordField],
    pub sum_cases: &'a [ChiSumCase],
    pub imported_nominals: &'a [ChiImportedNominal],
    pub type_arg_ids: &'a [ChiTypeId],
    pub imported_machines: &'a [ChiImportedMachine],
    pub parameters: &'a [ChiParameter],
    pub reach_names: &'a [ChiStrId],
    pub crash_causes: &'a [ChiCrashCause],
    pub terms: &'a [ChiTermKind],
    pub term_origins: &'a [ChiOrigin],
    pub term_lists: &'a [ChiTermId],
    pub props: &'a [ChiPropKind],
    pub prop_origins: &'a [ChiOrigin],
    pub prop_lists: &'a [ChiPropId],
    pub exprs: &'a [ChiExprKind],
    pub expr_origins: &'a [ChiOrigin],
    pub expr_args: &'a [ChiExprId],
    pub field_inits: &'a [ChiFieldInit],
    pub stmts: &'a [ChiStmtKind],
    pub stmt_origins: &'a [ChiOrigin],
    pub stmt_lists: &'a [ChiStmtId],
    pub match_arms: &'a [ChiMatchArm],
    pub machines: &'a [ChiMachine],
    pub entry_machine: Option<u32>,
}

impl<'a> ChiModuleView<'a> {
    #[inline]
    pub fn str_text(self, id: ChiStrId) -> Option<&'a str> {
        self.strings.get(id)
    }

    #[inline]
    pub fn get_type(self, id: ChiTypeId) -> Option<ChiType> {
        self.types.get(id.index()?).copied()
    }

    #[inline]
    pub fn get_term(self, id: ChiTermId) -> Option<ChiTermKind> {
        self.terms.get(id.index()?).copied()
    }

    #[inline]
    pub fn get_term_origin(self, id: ChiTermId) -> ChiOrigin {
        id.index()
            .and_then(|slot| self.term_origins.get(slot).copied())
            .unwrap_or(ChiOrigin::None)
    }

    #[inline]
    pub fn get_prop(self, id: ChiPropId) -> Option<ChiPropKind> {
        self.props.get(id.index()?).copied()
    }

    #[inline]
    pub fn get_prop_origin(self, id: ChiPropId) -> ChiOrigin {
        id.index()
            .and_then(|slot| self.prop_origins.get(slot).copied())
            .unwrap_or(ChiOrigin::None)
    }

    #[inline]
    pub fn get_expr(self, id: ChiExprId) -> Option<ChiExprKind> {
        self.exprs.get(id.index()?).copied()
    }

    #[inline]
    pub fn get_expr_origin(self, id: ChiExprId) -> ChiOrigin {
        id.index()
            .and_then(|slot| self.expr_origins.get(slot).copied())
            .unwrap_or(ChiOrigin::None)
    }

    #[inline]
    pub fn get_stmt(self, id: ChiStmtId) -> Option<ChiStmtKind> {
        self.stmts.get(id.index()?).copied()
    }

    #[inline]
    pub fn get_stmt_origin(self, id: ChiStmtId) -> ChiOrigin {
        id.index()
            .and_then(|slot| self.stmt_origins.get(slot).copied())
            .unwrap_or(ChiOrigin::None)
    }

    /// Materialize an owned immutable snapshot of this view.
    pub fn to_owned_module(self) -> ChiModule {
        ChiModule {
            strings: self.strings.to_owned_pool(),
            types: self.types.to_vec(),
            local_nominals: self.local_nominals.to_vec(),
            record_fields: self.record_fields.to_vec(),
            sum_cases: self.sum_cases.to_vec(),
            imported_nominals: self.imported_nominals.to_vec(),
            type_arg_ids: self.type_arg_ids.to_vec(),
            imported_machines: self.imported_machines.to_vec(),
            parameters: self.parameters.to_vec(),
            reach_names: self.reach_names.to_vec(),
            crash_causes: self.crash_causes.to_vec(),
            terms: self.terms.to_vec(),
            term_origins: self.term_origins.to_vec(),
            term_lists: self.term_lists.to_vec(),
            props: self.props.to_vec(),
            prop_origins: self.prop_origins.to_vec(),
            prop_lists: self.prop_lists.to_vec(),
            exprs: self.exprs.to_vec(),
            expr_origins: self.expr_origins.to_vec(),
            expr_args: self.expr_args.to_vec(),
            field_inits: self.field_inits.to_vec(),
            stmts: self.stmts.to_vec(),
            stmt_origins: self.stmt_origins.to_vec(),
            stmt_lists: self.stmt_lists.to_vec(),
            match_arms: self.match_arms.to_vec(),
            machines: self.machines.to_vec(),
            entry_machine: self.entry_machine,
        }
    }
}

/// Which trusted compiler boundary produced an [`AdmittedChi`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ChiAdmissionProvenance {
    /// Admitted directly by `source-to-chi` after source resolution, typing,
    /// specialization, and preparation.
    SourceCompiler,
    /// Admitted by `chi-admission` after full external validation against a
    /// `ReceivingEnvironment`.
    ExternalAdmission,
}

/// Resolved host import bindings sealed inside [`AdmittedChi`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AdmittedImports {
    /// 1:1 with `module.imported_nominals`.
    pub resolved_nominals: Vec<ResolvedHostNominalId>,
    /// 1:1 with `module.imported_machines`.
    pub resolved_machines: Vec<ResolvedHostMachineId>,
    /// Fingerprint of the receiving compilation environment validated against.
    pub environment_fingerprint: u64,
}

/// Sealed, immutable Chi program eligible for lowering (`chi-to-psi`).
///
/// `AdmittedChi` carries NO verdict of safety or execution authority: the
/// lowered-form checker remains the sole verdict before Psi publication.
/// Callers cannot mutate admitted storage during its use, and `ChiBuilder`
/// cannot construct `AdmittedChi`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AdmittedChi {
    module: ChiModule,
    provenance: ChiAdmissionProvenance,
    resolved_imports: AdmittedImports,
}

impl AdmittedChi {
    /// Borrow an immutable view over the sealed module storage.
    #[inline]
    pub fn view(&self) -> ChiModuleView<'_> {
        self.module.view()
    }

    #[inline]
    pub fn provenance(&self) -> ChiAdmissionProvenance {
        self.provenance
    }

    #[inline]
    pub fn resolved_imports(&self) -> &AdmittedImports {
        &self.resolved_imports
    }

    #[inline]
    pub fn environment_fingerprint(&self) -> u64 {
        self.resolved_imports.environment_fingerprint
    }
}

/// Compiler-internal admission seal module.
///
/// Enabled ONLY via the `compiler-admission-seal` feature used by
/// `chi-admission` and the trusted `source-to-chi` compiler boundary.
#[cfg(feature = "compiler-admission-seal")]
#[doc(hidden)]
pub mod internal_seal {
    use crate::{AdmittedChi, AdmittedImports, ChiAdmissionProvenance, ChiModule};

    /// Zero-sized seal proving the caller is an authorized compiler admission boundary.
    pub struct ChiAdmissionSeal {
        _private: (),
    }

    impl ChiAdmissionSeal {
        #[inline]
        pub const fn mint_for_compiler_boundary() -> Self {
            Self { _private: () }
        }
    }

    #[inline]
    pub fn seal_admitted_chi(
        _seal: ChiAdmissionSeal,
        module: ChiModule,
        provenance: ChiAdmissionProvenance,
        resolved_imports: AdmittedImports,
    ) -> AdmittedChi {
        AdmittedChi {
            module,
            provenance,
            resolved_imports,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn builder_reuses_caller_storage_and_interns_strings() {
        let mut storage = ChiModule::new();
        {
            let mut builder = ChiBuilder::new(&mut storage);
            let first = builder.intern("read_byte");
            let duplicate = builder.intern("read_byte");
            let empty = builder.intern("");
            assert_eq!(first, duplicate);
            assert_eq!(empty, ChiStrId::EMPTY);
            assert_eq!(builder.view().str_text(first), Some("read_byte"));
            assert_eq!(builder.view().str_text(empty), Some(""));
        }
        let first_capacity = storage.types.capacity();
        {
            let mut builder = ChiBuilder::new(&mut storage);
            let byte_ty = builder.ty_public_scalar(ChiScalarType::U8);
            assert_eq!(
                builder.view().get_type(byte_ty),
                Some(ChiType::Scalar {
                    scalar: ChiScalarType::U8,
                    secrecy: ChiSecrecy::Public,
                    policy: ChiOverflowPolicy::Exact,
                })
            );
        }
        assert!(storage.types.capacity() >= first_capacity);
        assert_eq!(storage.strings.len(), 0);
    }

    #[test]
    fn string_pool_validates_and_clones_cleanly() {
        let mut pool = StringPool::new();
        let alpha = pool.intern("alpha");
        let beta = pool.intern("beta");
        let view = pool.view();
        assert!(view.validate());
        assert_eq!(view.len(), 2);
        assert_eq!(view.get(ChiStrId::EMPTY), Some(""));
        assert_eq!(view.get(alpha), Some("alpha"));
        assert_eq!(view.get(beta), Some("beta"));
        assert_eq!(view.get(ChiStrId(3)), None);
        let cloned = view.to_owned_pool();
        assert_eq!(cloned, pool);
    }
}
