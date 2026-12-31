//! Pure in-memory `ChiBuilder` writing into caller-owned reusable [`ChiModule`] storage.
//!
//! `ChiBuilder` produces untrusted [`ChiModule`] data and intentionally has NO
//! path to mint [`crate::AdmittedChi`]. External admission (`chi-admission`)
//! validates builder output before any trusted compiler stage consumes it.

use crate::ChiModule;
use crate::ChiModuleView;
use crate::ids::{ChiExprId, ChiPropId, ChiRange, ChiStmtId, ChiStrId, ChiTermId, ChiTypeId};
use crate::ir::{
    ChiBinaryOp, ChiCallTarget, ChiCompareOp, ChiCrashCause, ChiExprKind, ChiFieldInit, ChiMachine,
    ChiMatchArm, ChiPattern, ChiPropKind, ChiRanking, ChiSimdOp, ChiStmtKind, ChiTermBinaryOp,
    ChiTermKind, ChiUnaryOp,
};
use crate::types::{
    ChiBorrowMode, ChiImportedMachine, ChiImportedNominal, ChiLocalNominal, ChiMultiplicity,
    ChiNominalKind, ChiOrigin, ChiOverflowPolicy, ChiParameter, ChiRecordField, ChiScalarType,
    ChiSecrecy, ChiSumCase, ChiType,
};

/// Descriptor passed to [`ChiBuilder::add_machine`].
#[derive(Debug, Clone, Copy)]
pub struct MachineSpec<'a> {
    pub name: &'a str,
    pub is_public: bool,
    pub parent_machine: Option<u32>,
    pub parameters: &'a [ChiParameter],
    pub return_type: ChiTypeId,
    pub requires: &'a [ChiPropId],
    pub ensures: &'a [ChiPropId],
    pub reaches: &'a [ChiStrId],
    pub crashes: &'a [ChiCrashCause],
    pub ranking: ChiRanking,
    pub body_stmts: &'a [ChiStmtId],
    pub origin: ChiOrigin,
}

/// Pure, allocation-reusing builder over caller-provided [`ChiModule`] storage.
pub struct ChiBuilder<'storage> {
    module: &'storage mut ChiModule,
}

impl<'storage> ChiBuilder<'storage> {
    /// Start building into `module`, clearing any prior contents while keeping
    /// all backing allocations warm for wave reuse.
    pub fn new(module: &'storage mut ChiModule) -> Self {
        module.clear();
        Self { module }
    }

    /// Resume appending into `module` without clearing existing declarations.
    pub fn resume(module: &'storage mut ChiModule) -> Self {
        Self { module }
    }

    /// Borrow a read-only view of the untrusted module constructed so far.
    #[inline]
    pub fn view(&self) -> ChiModuleView<'_> {
        self.module.view()
    }

    /// Finish construction and return a borrowed read-only view over the caller's storage.
    #[inline]
    pub fn finish(self) -> ChiModuleView<'storage> {
        self.module.view()
    }

    #[inline]
    pub fn intern(&mut self, text: &str) -> ChiStrId {
        self.module.strings.intern(text)
    }

    pub fn set_entry_machine(&mut self, machine_index: u32) {
        self.module.entry_machine = Some(machine_index);
    }

    pub fn clear_entry_machine(&mut self) {
        self.module.entry_machine = None;
    }

    // --- Types ---

    pub fn add_type(&mut self, value_type: ChiType) -> ChiTypeId {
        self.module.types.push(value_type);
        let id_raw = u32::try_from(self.module.types.len()).expect("Chi types exceeded u32");
        ChiTypeId(id_raw)
    }

    pub fn ty_unit(&mut self) -> ChiTypeId {
        self.add_type(ChiType::Unit)
    }

    pub fn ty_scalar(
        &mut self,
        scalar: ChiScalarType,
        secrecy: ChiSecrecy,
        policy: ChiOverflowPolicy,
    ) -> ChiTypeId {
        self.add_type(ChiType::Scalar {
            scalar,
            secrecy,
            policy,
        })
    }

    pub fn ty_public_scalar(&mut self, scalar: ChiScalarType) -> ChiTypeId {
        self.ty_scalar(scalar, ChiSecrecy::Public, ChiOverflowPolicy::Exact)
    }

    pub fn ty_fixed_array(&mut self, element: ChiTypeId, length: u64) -> ChiTypeId {
        self.add_type(ChiType::FixedArray { element, length })
    }

    pub fn ty_shared_slice(&mut self, element: ChiTypeId) -> ChiTypeId {
        self.add_type(ChiType::SharedSlice { element })
    }

    pub fn ty_mutable_slice(&mut self, element: ChiTypeId) -> ChiTypeId {
        self.add_type(ChiType::MutableSlice { element })
    }

    pub fn ty_shared_ref(&mut self, target: ChiTypeId) -> ChiTypeId {
        self.add_type(ChiType::SharedRef { target })
    }

    pub fn ty_mutable_ref(&mut self, target: ChiTypeId) -> ChiTypeId {
        self.add_type(ChiType::MutableRef { target })
    }

    pub fn ty_local_nominal(&mut self, decl_index: u32) -> ChiTypeId {
        self.add_type(ChiType::LocalNominal { decl_index })
    }

    pub fn ty_imported_nominal(&mut self, import_index: u32) -> ChiTypeId {
        self.add_type(ChiType::ImportedNominal { import_index })
    }

    pub fn ty_packed_vector(
        &mut self,
        element: ChiScalarType,
        lanes: u16,
        secrecy: ChiSecrecy,
    ) -> ChiTypeId {
        self.add_type(ChiType::PackedVector {
            element,
            lanes,
            secrecy,
        })
    }

    // --- Nominal Declarations & Imports ---

    pub fn add_local_record(
        &mut self,
        name: &str,
        multiplicity: ChiMultiplicity,
        fields: &[(&str, ChiTypeId)],
        origin: ChiOrigin,
    ) -> u32 {
        let name_id = self.intern(name);
        let start =
            u32::try_from(self.module.record_fields.len()).expect("Chi record_fields exceeded u32");
        for &(field_name, field_type) in fields {
            let field_name_id = self.intern(field_name);
            self.module.record_fields.push(ChiRecordField {
                name: field_name_id,
                field_type,
            });
        }
        let range = ChiRange::new(
            start,
            u32::try_from(fields.len()).expect("Chi record field count exceeded u32"),
        );
        let decl_index = u32::try_from(self.module.local_nominals.len())
            .expect("Chi local_nominals exceeded u32");
        self.module.local_nominals.push(ChiLocalNominal {
            name: name_id,
            kind: ChiNominalKind::Record,
            multiplicity,
            fields: range,
            cases: ChiRange::EMPTY,
            origin,
        });
        decl_index
    }

    pub fn add_local_sum(
        &mut self,
        name: &str,
        multiplicity: ChiMultiplicity,
        cases: &[(&str, Option<ChiTypeId>)],
        origin: ChiOrigin,
    ) -> u32 {
        let name_id = self.intern(name);
        let start = u32::try_from(self.module.sum_cases.len()).expect("Chi sum_cases exceeded u32");
        for &(case_name, payload_type) in cases {
            let case_name_id = self.intern(case_name);
            self.module.sum_cases.push(ChiSumCase {
                name: case_name_id,
                payload_type,
            });
        }
        let range = ChiRange::new(
            start,
            u32::try_from(cases.len()).expect("Chi sum case count exceeded u32"),
        );
        let decl_index = u32::try_from(self.module.local_nominals.len())
            .expect("Chi local_nominals exceeded u32");
        self.module.local_nominals.push(ChiLocalNominal {
            name: name_id,
            kind: ChiNominalKind::Sum,
            multiplicity,
            fields: ChiRange::EMPTY,
            cases: range,
            origin,
        });
        decl_index
    }

    pub fn add_imported_nominal(
        &mut self,
        package_name: &str,
        module_path: &str,
        declaration_name: &str,
        type_args: &[ChiTypeId],
        origin: ChiOrigin,
    ) -> u32 {
        let package_id = self.intern(package_name);
        let module_id = self.intern(module_path);
        let decl_id = self.intern(declaration_name);
        let range = push_slice(&mut self.module.type_arg_ids, type_args);
        let import_index = u32::try_from(self.module.imported_nominals.len())
            .expect("Chi imported_nominals exceeded u32");
        self.module.imported_nominals.push(ChiImportedNominal {
            package_name: package_id,
            module_path: module_id,
            declaration_name: decl_id,
            type_args: range,
            origin,
        });
        import_index
    }

    pub fn make_param(
        &mut self,
        name: &str,
        param_type: ChiTypeId,
        borrow_mode: ChiBorrowMode,
    ) -> ChiParameter {
        ChiParameter {
            name: self.intern(name),
            param_type,
            borrow_mode,
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub fn add_imported_machine(
        &mut self,
        package_name: &str,
        module_path: &str,
        declaration_name: &str,
        is_requirement_slot: bool,
        parameters: &[ChiParameter],
        return_type: ChiTypeId,
        declared_reaches: &[&str],
        origin: ChiOrigin,
    ) -> u32 {
        let package_id = self.intern(package_name);
        let module_id = self.intern(module_path);
        let decl_id = self.intern(declaration_name);
        let param_range = push_slice(&mut self.module.parameters, parameters);
        let reach_start =
            u32::try_from(self.module.reach_names.len()).expect("Chi reach_names exceeded u32");
        for &reach_name in declared_reaches {
            let reach_id = self.intern(reach_name);
            self.module.reach_names.push(reach_id);
        }
        let reach_range = ChiRange::new(
            reach_start,
            u32::try_from(declared_reaches.len()).expect("Chi reach count exceeded u32"),
        );
        let import_index = u32::try_from(self.module.imported_machines.len())
            .expect("Chi imported_machines exceeded u32");
        self.module.imported_machines.push(ChiImportedMachine {
            package_name: package_id,
            module_path: module_id,
            declaration_name: decl_id,
            is_requirement_slot,
            parameters: param_range,
            return_type,
            declared_reaches: reach_range,
            origin,
        });
        import_index
    }

    // --- Contract Terms & Propositions ---

    pub fn add_term(&mut self, kind: ChiTermKind, origin: ChiOrigin) -> ChiTermId {
        self.module.terms.push(kind);
        self.module.term_origins.push(origin);
        let id_raw = u32::try_from(self.module.terms.len()).expect("Chi terms exceeded u32");
        ChiTermId(id_raw)
    }

    pub fn term_int(&mut self, value: i128, origin: ChiOrigin) -> ChiTermId {
        self.add_term(ChiTermKind::IntConst(value), origin)
    }

    pub fn term_param(&mut self, param_index: u32, origin: ChiOrigin) -> ChiTermId {
        self.add_term(ChiTermKind::Param(param_index), origin)
    }

    pub fn term_result(&mut self, origin: ChiOrigin) -> ChiTermId {
        self.add_term(ChiTermKind::Result, origin)
    }

    pub fn term_slice_length(&mut self, inner: ChiTermId, origin: ChiOrigin) -> ChiTermId {
        self.add_term(ChiTermKind::SliceLength(inner), origin)
    }

    pub fn term_field(
        &mut self,
        base: ChiTermId,
        field_name: &str,
        origin: ChiOrigin,
    ) -> ChiTermId {
        let field_id = self.intern(field_name);
        self.add_term(
            ChiTermKind::Field {
                base,
                field_name: field_id,
            },
            origin,
        )
    }

    pub fn term_binary(
        &mut self,
        op: ChiTermBinaryOp,
        left: ChiTermId,
        right: ChiTermId,
        origin: ChiOrigin,
    ) -> ChiTermId {
        self.add_term(ChiTermKind::Binary { op, left, right }, origin)
    }

    pub fn term_old(&mut self, inner: ChiTermId, origin: ChiOrigin) -> ChiTermId {
        self.add_term(ChiTermKind::Old(inner), origin)
    }

    pub fn add_prop(&mut self, kind: ChiPropKind, origin: ChiOrigin) -> ChiPropId {
        self.module.props.push(kind);
        self.module.prop_origins.push(origin);
        let id_raw = u32::try_from(self.module.props.len()).expect("Chi props exceeded u32");
        ChiPropId(id_raw)
    }

    pub fn prop_bool(&mut self, value: bool, origin: ChiOrigin) -> ChiPropId {
        self.add_prop(ChiPropKind::BoolConst(value), origin)
    }

    pub fn prop_compare(
        &mut self,
        op: ChiCompareOp,
        left: ChiTermId,
        right: ChiTermId,
        origin: ChiOrigin,
    ) -> ChiPropId {
        self.add_prop(ChiPropKind::Compare { op, left, right }, origin)
    }

    pub fn prop_and(&mut self, left: ChiPropId, right: ChiPropId, origin: ChiOrigin) -> ChiPropId {
        self.add_prop(ChiPropKind::And { left, right }, origin)
    }

    pub fn prop_or(&mut self, left: ChiPropId, right: ChiPropId, origin: ChiOrigin) -> ChiPropId {
        self.add_prop(ChiPropKind::Or { left, right }, origin)
    }

    pub fn prop_not(&mut self, inner: ChiPropId, origin: ChiOrigin) -> ChiPropId {
        self.add_prop(ChiPropKind::Not(inner), origin)
    }

    pub fn prop_implies(
        &mut self,
        premise: ChiPropId,
        conclusion: ChiPropId,
        origin: ChiOrigin,
    ) -> ChiPropId {
        self.add_prop(
            ChiPropKind::Implies {
                premise,
                conclusion,
            },
            origin,
        )
    }

    pub fn ranking_lexicographic(&mut self, terms: &[ChiTermId]) -> ChiRanking {
        ChiRanking::Lexicographic(push_slice(&mut self.module.term_lists, terms))
    }

    // --- Expressions ---

    pub fn add_expr(&mut self, kind: ChiExprKind, origin: ChiOrigin) -> ChiExprId {
        self.module.exprs.push(kind);
        self.module.expr_origins.push(origin);
        let id_raw = u32::try_from(self.module.exprs.len()).expect("Chi exprs exceeded u32");
        ChiExprId(id_raw)
    }

    pub fn expr_const_bool(&mut self, value: bool, origin: ChiOrigin) -> ChiExprId {
        self.add_expr(ChiExprKind::ConstBool(value), origin)
    }

    pub fn expr_const_int(
        &mut self,
        value: i128,
        scalar: ChiScalarType,
        secrecy: ChiSecrecy,
        policy: ChiOverflowPolicy,
        origin: ChiOrigin,
    ) -> ChiExprId {
        self.add_expr(
            ChiExprKind::ConstInt {
                value,
                scalar,
                secrecy,
                policy,
            },
            origin,
        )
    }

    pub fn expr_const_float(
        &mut self,
        bits: u64,
        scalar: ChiScalarType,
        origin: ChiOrigin,
    ) -> ChiExprId {
        self.add_expr(ChiExprKind::ConstFloat { bits, scalar }, origin)
    }

    pub fn expr_param(&mut self, param_index: u32, origin: ChiOrigin) -> ChiExprId {
        self.add_expr(ChiExprKind::Param(param_index), origin)
    }

    pub fn expr_local(&mut self, local_index: u32, origin: ChiOrigin) -> ChiExprId {
        self.add_expr(ChiExprKind::Local(local_index), origin)
    }

    pub fn expr_binary(
        &mut self,
        op: ChiBinaryOp,
        left: ChiExprId,
        right: ChiExprId,
        origin: ChiOrigin,
    ) -> ChiExprId {
        self.add_expr(ChiExprKind::Binary { op, left, right }, origin)
    }

    pub fn expr_unary(
        &mut self,
        op: ChiUnaryOp,
        operand: ChiExprId,
        origin: ChiOrigin,
    ) -> ChiExprId {
        self.add_expr(ChiExprKind::Unary { op, operand }, origin)
    }

    pub fn expr_cast(
        &mut self,
        operand: ChiExprId,
        target: ChiTypeId,
        origin: ChiOrigin,
    ) -> ChiExprId {
        self.add_expr(ChiExprKind::Cast { operand, target }, origin)
    }

    pub fn expr_classify(&mut self, operand: ChiExprId, origin: ChiOrigin) -> ChiExprId {
        self.add_expr(ChiExprKind::Classify { operand }, origin)
    }

    pub fn expr_declassify(
        &mut self,
        operand: ChiExprId,
        service_import: u32,
        origin: ChiOrigin,
    ) -> ChiExprId {
        self.add_expr(
            ChiExprKind::Declassify {
                operand,
                service_import,
            },
            origin,
        )
    }

    pub fn expr_select(
        &mut self,
        condition: ChiExprId,
        when_true: ChiExprId,
        when_false: ChiExprId,
        origin: ChiOrigin,
    ) -> ChiExprId {
        self.add_expr(
            ChiExprKind::Select {
                condition,
                when_true,
                when_false,
            },
            origin,
        )
    }

    pub fn expr_slice_length(&mut self, slice: ChiExprId, origin: ChiOrigin) -> ChiExprId {
        self.add_expr(ChiExprKind::SliceLength { slice }, origin)
    }

    pub fn expr_index_load(
        &mut self,
        base: ChiExprId,
        index: ChiExprId,
        origin: ChiOrigin,
    ) -> ChiExprId {
        self.add_expr(ChiExprKind::IndexLoad { base, index }, origin)
    }

    pub fn expr_subslice(
        &mut self,
        base: ChiExprId,
        start: ChiExprId,
        end: ChiExprId,
        mutable: bool,
        origin: ChiOrigin,
    ) -> ChiExprId {
        self.add_expr(
            ChiExprKind::Subslice {
                base,
                start,
                end,
                mutable,
            },
            origin,
        )
    }

    pub fn expr_field_read(
        &mut self,
        base: ChiExprId,
        field_name: &str,
        origin: ChiOrigin,
    ) -> ChiExprId {
        let field_id = self.intern(field_name);
        self.add_expr(
            ChiExprKind::FieldRead {
                base,
                field_name: field_id,
            },
            origin,
        )
    }

    pub fn expr_borrow_place(
        &mut self,
        base: ChiExprId,
        mutable: bool,
        origin: ChiOrigin,
    ) -> ChiExprId {
        self.add_expr(ChiExprKind::BorrowPlace { base, mutable }, origin)
    }

    pub fn expr_record_literal(
        &mut self,
        nominal_type: ChiTypeId,
        fields: &[(&str, ChiExprId)],
        origin: ChiOrigin,
    ) -> ChiExprId {
        let start =
            u32::try_from(self.module.field_inits.len()).expect("Chi field_inits exceeded u32");
        for &(field_name, value) in fields {
            let field_name_id = self.intern(field_name);
            self.module.field_inits.push(ChiFieldInit {
                field_name: field_name_id,
                value,
            });
        }
        let range = ChiRange::new(
            start,
            u32::try_from(fields.len()).expect("Chi record literal field count exceeded u32"),
        );
        self.add_expr(
            ChiExprKind::RecordLiteral {
                nominal_type,
                fields: range,
            },
            origin,
        )
    }

    pub fn expr_sum_literal(
        &mut self,
        nominal_type: ChiTypeId,
        case_name: &str,
        payload: Option<ChiExprId>,
        origin: ChiOrigin,
    ) -> ChiExprId {
        let case_id = self.intern(case_name);
        self.add_expr(
            ChiExprKind::SumLiteral {
                nominal_type,
                case_name: case_id,
                payload,
            },
            origin,
        )
    }

    pub fn expr_array_literal(
        &mut self,
        element_type: ChiTypeId,
        elements: &[ChiExprId],
        origin: ChiOrigin,
    ) -> ChiExprId {
        let range = push_slice(&mut self.module.expr_args, elements);
        self.add_expr(
            ChiExprKind::ArrayLiteral {
                element_type,
                elements: range,
            },
            origin,
        )
    }

    pub fn expr_call(
        &mut self,
        target: ChiCallTarget,
        args: &[ChiExprId],
        origin: ChiOrigin,
    ) -> ChiExprId {
        let range = push_slice(&mut self.module.expr_args, args);
        self.add_expr(
            ChiExprKind::Call {
                target,
                args: range,
            },
            origin,
        )
    }

    pub fn expr_simd_op(
        &mut self,
        op: ChiSimdOp,
        args: &[ChiExprId],
        lane_mask: u32,
        origin: ChiOrigin,
    ) -> ChiExprId {
        let range = push_slice(&mut self.module.expr_args, args);
        self.add_expr(
            ChiExprKind::SimdOp {
                op,
                args: range,
                lane_mask,
            },
            origin,
        )
    }

    pub fn expr_move(&mut self, operand: ChiExprId, origin: ChiOrigin) -> ChiExprId {
        self.add_expr(ChiExprKind::Move(operand), origin)
    }

    // --- Statements ---

    pub fn add_stmt(&mut self, kind: ChiStmtKind, origin: ChiOrigin) -> ChiStmtId {
        self.module.stmts.push(kind);
        self.module.stmt_origins.push(origin);
        let id_raw = u32::try_from(self.module.stmts.len()).expect("Chi stmts exceeded u32");
        ChiStmtId(id_raw)
    }

    pub fn stmt_let(
        &mut self,
        local_index: u32,
        name: &str,
        value_type: ChiTypeId,
        mutable: bool,
        init: ChiExprId,
        origin: ChiOrigin,
    ) -> ChiStmtId {
        let name_id = self.intern(name);
        self.add_stmt(
            ChiStmtKind::Let {
                local_index,
                name: name_id,
                value_type,
                mutable,
                init,
            },
            origin,
        )
    }

    pub fn stmt_assign_local(
        &mut self,
        local_index: u32,
        value: ChiExprId,
        origin: ChiOrigin,
    ) -> ChiStmtId {
        self.add_stmt(ChiStmtKind::AssignLocal { local_index, value }, origin)
    }

    pub fn stmt_assign_field(
        &mut self,
        base: ChiExprId,
        field_name: &str,
        value: ChiExprId,
        origin: ChiOrigin,
    ) -> ChiStmtId {
        let field_id = self.intern(field_name);
        self.add_stmt(
            ChiStmtKind::AssignField {
                base,
                field_name: field_id,
                value,
            },
            origin,
        )
    }

    pub fn stmt_index_store(
        &mut self,
        base: ChiExprId,
        index: ChiExprId,
        value: ChiExprId,
        origin: ChiOrigin,
    ) -> ChiStmtId {
        self.add_stmt(ChiStmtKind::IndexStore { base, index, value }, origin)
    }

    pub fn stmt_expr(&mut self, expr: ChiExprId, origin: ChiOrigin) -> ChiStmtId {
        self.add_stmt(ChiStmtKind::ExprStmt { expr }, origin)
    }

    pub fn make_match_arm(
        &mut self,
        pattern: ChiPattern,
        body_stmts: &[ChiStmtId],
        result_expr: Option<ChiExprId>,
        origin: ChiOrigin,
    ) -> ChiMatchArm {
        let range = push_slice(&mut self.module.stmt_lists, body_stmts);
        ChiMatchArm {
            pattern,
            body_stmts: range,
            result_expr,
            origin,
        }
    }

    pub fn stmt_local_match(
        &mut self,
        scrutinee: ChiExprId,
        arms: &[ChiMatchArm],
        origin: ChiOrigin,
    ) -> ChiStmtId {
        let range = push_slice(&mut self.module.match_arms, arms);
        self.add_stmt(
            ChiStmtKind::LocalMatch {
                scrutinee,
                arms: range,
            },
            origin,
        )
    }

    pub fn stmt_return(&mut self, value: Option<ChiExprId>, origin: ChiOrigin) -> ChiStmtId {
        self.add_stmt(ChiStmtKind::Return { value }, origin)
    }

    pub fn stmt_transition(
        &mut self,
        target: ChiCallTarget,
        args: &[ChiExprId],
        origin: ChiOrigin,
    ) -> ChiStmtId {
        let range = push_slice(&mut self.module.expr_args, args);
        self.add_stmt(
            ChiStmtKind::Transition {
                target,
                args: range,
            },
            origin,
        )
    }

    pub fn stmt_crash(&mut self, cause: ChiCrashCause, origin: ChiOrigin) -> ChiStmtId {
        self.add_stmt(ChiStmtKind::Crash { cause }, origin)
    }

    // --- Machines ---

    pub fn add_machine(&mut self, spec: MachineSpec<'_>) -> u32 {
        let name_id = self.intern(spec.name);
        let parameters = push_slice(&mut self.module.parameters, spec.parameters);
        let requires = push_slice(&mut self.module.prop_lists, spec.requires);
        let ensures = push_slice(&mut self.module.prop_lists, spec.ensures);
        let reaches = push_slice(&mut self.module.reach_names, spec.reaches);
        let crashes = push_slice(&mut self.module.crash_causes, spec.crashes);
        let body_stmts = push_slice(&mut self.module.stmt_lists, spec.body_stmts);
        let machine_index =
            u32::try_from(self.module.machines.len()).expect("Chi machines exceeded u32");
        self.module.machines.push(ChiMachine {
            name: name_id,
            is_public: spec.is_public,
            parent_machine: spec.parent_machine,
            parameters,
            return_type: spec.return_type,
            requires,
            ensures,
            reaches,
            crashes,
            ranking: spec.ranking,
            body_stmts,
            origin: spec.origin,
        });
        machine_index
    }
}

fn push_slice<T: Copy>(table: &mut Vec<T>, items: &[T]) -> ChiRange {
    let start = u32::try_from(table.len()).expect("Chi auxiliary table exceeded u32");
    table.extend_from_slice(items);
    let len = u32::try_from(items.len()).expect("Chi slice length exceeded u32");
    ChiRange::new(start, len)
}
