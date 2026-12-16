//! Read-only context and dense lookup tables for Stage 05 additive side-table lowering.
//!
//! All symbol, specialization, record, and machine lookups use flat dense `Vec` tables
//! indexed by 1-based `u32` IDs (zero `HashMap`/`BTreeMap`).

use arena::IdTable;
use prepared_source::side_table::{
    PreparedCallTarget, PreparedConstValue, PreparedSideTable, SpecId,
};
use semantic_vocabulary::{
    IeeeFloatFormat, IntegerSign, IntegerType, MachineId, ScalarType, StructuralTypeId,
};
use symbol_resolved_trees::side_table::{ResolvedSideTable, SymbolId};
use syntax_trees::expression::ExpressionHandle;
use syntax_trees::item::ItemHandle;
use syntax_trees::statement::StatementHandle;
use syntax_trees::types::TypeReferenceHandle;
use syntax_trees::{DenseSyntaxIndex, SyntaxTrees};
use terminal_check_tables::{Checked, Construct};
use typed_trees::side_table::{TypeId, TypeKind, TypedSideTable};

use crate::body::{Qualification, RecordType, Regions, ValueType};
use crate::{Unserved, refuse};

/// Metadata for a lowered record or sum declaration, keyed by `StructuralTypeId`.
#[derive(Debug, Clone)]
pub(crate) struct LoweredRecordMetadata {
    pub field_names: Vec<String>,
    pub case_names: Vec<String>,
    pub case_field_names: Vec<Vec<String>>,
}

/// One specialization scheduled for Stage 05 lowering.
#[derive(Debug, Clone, Copy)]
pub(crate) struct LoweredMachinePlan {
    pub machine_id: MachineId,
    pub spec_id: Option<SpecId>,
    pub item_handle: ItemHandle,
}

/// Shared read-only lowering context spanning frozen syntax trees, Stage 02–04 side-tables,
/// and Stage 05 dense declaration/specialization index maps.
pub(crate) struct SideTableContext<'a> {
    pub syntax: &'a SyntaxTrees,
    pub dense_index: &'a DenseSyntaxIndex,
    pub resolved: &'a ResolvedSideTable,
    pub typed: &'a TypedSideTable,
    pub prepared: &'a PreparedSideTable,

    /// Dense map from 1-based `SymbolId` (`symbol_id - 1`) to lowered `StructuralTypeId`.
    symbol_to_record: Vec<Option<StructuralTypeId>>,
    /// Dense map from 1-based `SymbolId` (`symbol_id - 1`) to monomorphic `MachineId`.
    symbol_to_machine: Vec<Option<MachineId>>,
    /// Dense map from 1-based `SpecId` (`spec_id - 1`) to lowered `MachineId`.
    spec_to_machine: Vec<Option<MachineId>>,
    /// Dense map from 1-based `SymbolId` (`symbol_id - 1`) to source `ItemHandle`.
    symbol_to_item: Vec<Option<ItemHandle>>,
    /// Dense map from `StructuralTypeId` to record/sum field & case metadata.
    pub record_metadata: IdTable<StructuralTypeId, LoweredRecordMetadata>,
    /// Lowered `RecordType` table ready for `elaboration::lower_generic`.
    pub records: IdTable<StructuralTypeId, RecordType>,
    /// Ordered list of machines/specializations to lower.
    pub machine_plans: Vec<LoweredMachinePlan>,
}

impl<'a> SideTableContext<'a> {
    pub(crate) fn new(
        syntax: &'a SyntaxTrees,
        dense_index: &'a DenseSyntaxIndex,
        resolved: &'a ResolvedSideTable,
        typed: &'a TypedSideTable,
        prepared: &'a PreparedSideTable,
    ) -> Self {
        let initial_symbol_capacity = typed.symbol_types.len().max(64);
        Self {
            syntax,
            dense_index,
            resolved,
            typed,
            prepared,
            symbol_to_record: vec![None; initial_symbol_capacity],
            symbol_to_machine: vec![None; initial_symbol_capacity],
            spec_to_machine: vec![None; prepared.specialization_count()],
            symbol_to_item: vec![None; initial_symbol_capacity],
            record_metadata: IdTable::default(),
            records: IdTable::default(),
            machine_plans: Vec::new(),
        }
    }

    #[inline]
    fn ensure_symbol_slot(&mut self, symbol_id: u32) -> Option<usize> {
        if symbol_id == 0 {
            return None;
        }
        let slot_index = (symbol_id - 1) as usize;
        if self.symbol_to_record.len() <= slot_index {
            let new_len = slot_index + 1;
            self.symbol_to_record.resize(new_len, None);
            self.symbol_to_machine.resize(new_len, None);
            self.symbol_to_item.resize(new_len, None);
        }
        Some(slot_index)
    }

    pub(crate) fn bind_symbol_item(&mut self, symbol_id: u32, item_handle: ItemHandle) {
        if let Some(slot_index) = self.ensure_symbol_slot(symbol_id) {
            self.symbol_to_item[slot_index] = Some(item_handle);
        }
    }

    #[inline]
    pub(crate) fn item_for_symbol(&self, symbol_id: u32) -> Option<ItemHandle> {
        if symbol_id == 0 {
            return None;
        }
        self.symbol_to_item
            .get((symbol_id - 1) as usize)
            .copied()
            .flatten()
    }

    pub(crate) fn bind_symbol_record(&mut self, symbol_id: u32, record_id: StructuralTypeId) {
        if let Some(slot_index) = self.ensure_symbol_slot(symbol_id) {
            self.symbol_to_record[slot_index] = Some(record_id);
        }
    }

    #[inline]
    pub(crate) fn record_for_symbol(&self, symbol_id: u32) -> Option<StructuralTypeId> {
        if symbol_id == 0 {
            return None;
        }
        self.symbol_to_record
            .get((symbol_id - 1) as usize)
            .copied()
            .flatten()
    }

    pub(crate) fn bind_symbol_machine(&mut self, symbol_id: u32, machine_id: MachineId) {
        if let Some(slot_index) = self.ensure_symbol_slot(symbol_id) {
            self.symbol_to_machine[slot_index] = Some(machine_id);
        }
    }

    #[inline]
    pub(crate) fn machine_for_symbol(&self, symbol_id: u32) -> Option<MachineId> {
        if symbol_id == 0 {
            return None;
        }
        self.symbol_to_machine
            .get((symbol_id - 1) as usize)
            .copied()
            .flatten()
    }

    pub(crate) fn bind_spec_machine(&mut self, spec_id: SpecId, machine_id: MachineId) {
        let slot_index = spec_id.zero_based_index();
        if self.spec_to_machine.len() <= slot_index {
            self.spec_to_machine.resize(slot_index + 1, None);
        }
        self.spec_to_machine[slot_index] = Some(machine_id);
    }

    #[inline]
    pub(crate) fn machine_for_spec(&self, spec_id: SpecId) -> Option<MachineId> {
        self.spec_to_machine
            .get(spec_id.zero_based_index())
            .copied()
            .flatten()
    }

    #[inline]
    pub(crate) fn record_metadata_for(
        &self,
        record_id: StructuralTypeId,
    ) -> Option<&LoweredRecordMetadata> {
        self.record_metadata.get(record_id)
    }

    /// Resolves an expression's effective `TypeId`, preferring the active specialization's
    /// per-spec dense slice over the monomorphic `TypedSideTable::expr_types` slot.
    pub(crate) fn effective_expression_type(
        &self,
        active_spec: Option<SpecId>,
        expression: ExpressionHandle,
    ) -> Option<TypeId> {
        let expression_slot = self.dense_index.expression_slot(expression)?;
        if let Some(spec_id) = active_spec
            && let Some(local_index) = self
                .prepared
                .local_expression_index(spec_id, expression_slot)
            && let Some(raw_type_id) = self.prepared.specialized_type(spec_id, local_index)
            && let Some(type_id) = TypeId::new(raw_type_id)
        {
            return Some(type_id);
        }
        self.typed.expression_type(expression_slot)
    }

    /// Resolves an expression's effective `SymbolId`, preferring the active specialization's
    /// per-spec dense slice over `ResolvedSideTable::expr_syms`.
    pub(crate) fn effective_expression_symbol(
        &self,
        active_spec: Option<SpecId>,
        expression: ExpressionHandle,
    ) -> Option<SymbolId> {
        let expression_slot = self.dense_index.expression_slot(expression)?;
        if let Some(spec_id) = active_spec
            && let Some(local_index) = self
                .prepared
                .local_expression_index(spec_id, expression_slot)
            && let Some(raw_symbol_id) = self.prepared.specialized_symbol(spec_id, local_index)
            && let Some(symbol_id) = SymbolId::new(raw_symbol_id)
        {
            return Some(symbol_id);
        }
        self.resolved
            .expression_symbol(self.dense_index, expression)
    }

    /// Resolves an expression's Stage 04 folded constant value, checking per-specialization
    /// constants first, then monomorphic `expression_consts`.
    pub(crate) fn effective_expression_const(
        &self,
        active_spec: Option<SpecId>,
        expression: ExpressionHandle,
    ) -> Option<PreparedConstValue> {
        let expression_slot = self.dense_index.expression_slot(expression)?;
        if let Some(spec_id) = active_spec
            && let Some(local_index) = self
                .prepared
                .local_expression_index(spec_id, expression_slot)
            && let Some(const_value) = self.prepared.specialized_const_value(spec_id, local_index)
        {
            return Some(const_value);
        }
        self.prepared.expression_const_value(expression_slot)
    }

    /// Resolves a call site's target `MachineId`, consulting:
    /// 1. `PreparedSideTable::closed_call_target` for `(active_spec, local_expression_index)`,
    /// 2. `TypedSideTable::call_target_for_expression`,
    /// 3. `ResolvedSideTable::expression_symbol` on the call or callee expression.
    pub(crate) fn resolve_call_machine(
        &self,
        active_spec: Option<SpecId>,
        call_expression: ExpressionHandle,
        callee_expression: ExpressionHandle,
    ) -> Option<MachineId> {
        if let Some(call_slot) = self.dense_index.expression_slot(call_expression) {
            if let Some(spec_id) = active_spec
                && let Some(local_index) = self.prepared.local_expression_index(spec_id, call_slot)
                && let Some(PreparedCallTarget::Machine { spec_id: target }) =
                    self.prepared.closed_call_target(spec_id, local_index)
                && let Some(machine_id) = self.machine_for_spec(target)
            {
                return Some(machine_id);
            }
            if let Some(target_symbol) = self.typed.call_target_for_expression(call_slot) {
                if let Some(target_spec) =
                    self.prepared.find_monomorphic_specialization(target_symbol)
                    && let Some(machine_id) = self.machine_for_spec(target_spec)
                {
                    return Some(machine_id);
                }
                if let Some(machine_id) = self.machine_for_symbol(target_symbol) {
                    return Some(machine_id);
                }
            }
        }
        let symbol = self
            .effective_expression_symbol(active_spec, call_expression)
            .or_else(|| self.effective_expression_symbol(active_spec, callee_expression))?;
        if let Some(target_spec) = self.prepared.find_monomorphic_specialization(symbol.raw())
            && let Some(machine_id) = self.machine_for_spec(target_spec)
        {
            return Some(machine_id);
        }
        self.machine_for_symbol(symbol.raw())
    }

    /// Looks up a local declaration statement's type from `TypedSideTable::local_types`
    /// or its explicit type annotation (`type_ref_types`).
    pub(crate) fn local_statement_type(
        &self,
        statement: StatementHandle,
        type_reference: TypeReferenceHandle,
    ) -> Option<TypeId> {
        if let Some(statement_slot) = self.dense_index.statement_slot(statement)
            && let Some(type_id) = self.typed.local_type(statement_slot)
        {
            return Some(type_id);
        }
        self.type_reference_type(type_reference)
    }

    /// Looks up a `TypeReferenceHandle`'s interned `TypeId`.
    pub(crate) fn type_reference_type(
        &self,
        type_reference: TypeReferenceHandle,
    ) -> Option<TypeId> {
        if !type_reference.is_valid() {
            return None;
        }
        let slot = self.dense_index.type_reference_slot(type_reference)?;
        self.typed.type_reference_type(slot)
    }

    /// Lowers a canonical `TypeId` from `TypedSideTable::type_pool` to a Stage 05 `Option<ValueType>`
    /// (`None` for `Unit`, `Some(ValueType)` for scalars and lowered records/sums).
    pub(crate) fn lower_type(
        &self,
        machine_id: MachineId,
        type_id: TypeId,
    ) -> Checked<Option<ValueType>> {
        let Some(row) = self.typed.type_pool.row(type_id) else {
            return Err(refuse(
                machine_id,
                Construct::Machine,
                Unserved::Type("unknown type id in TypedSideTable::type_pool"),
            ));
        };
        match row.kind {
            TypeKind::Unit | TypeKind::Never => Ok(None),
            TypeKind::Bool => Ok(Some(ValueType::plain(ScalarType::Boolean))),
            TypeKind::Int => {
                let scalar =
                    integer_type_for_builtin_or_row(type_id, row.data_first, row.data_second)
                        .ok_or_else(|| {
                            refuse(
                                machine_id,
                                Construct::Machine,
                                Unserved::Type("unsupported integer carrier in TypePool"),
                            )
                        })?;
                Ok(Some(ValueType::plain(ScalarType::Integer(scalar))))
            }
            TypeKind::Float => {
                let format = match type_id {
                    TypeId::F32 => IeeeFloatFormat::Binary32,
                    TypeId::F64 => IeeeFloatFormat::Binary64,
                    _ if row.data_first == 32 => IeeeFloatFormat::Binary32,
                    _ if row.data_first == 64 => IeeeFloatFormat::Binary64,
                    _ => {
                        return Err(refuse(
                            machine_id,
                            Construct::Machine,
                            Unserved::Type("unsupported float format in TypePool"),
                        ));
                    }
                };
                Ok(Some(ValueType::plain(ScalarType::IeeeFloat(format))))
            }
            TypeKind::UntypedInt => {
                let default_u64 = IntegerType::new(IntegerSign::Unsigned, 64).expect("u64");
                Ok(Some(ValueType::plain(ScalarType::Integer(default_u64))))
            }
            TypeKind::UntypedFloat => Ok(Some(ValueType::plain(ScalarType::IeeeFloat(
                IeeeFloatFormat::Binary64,
            )))),
            TypeKind::PolicyInteger => {
                let carrier_type_id = TypeId::new(row.data_first).ok_or_else(|| {
                    refuse(
                        machine_id,
                        Construct::Machine,
                        Unserved::Type("missing carrier for PolicyInteger"),
                    )
                })?;
                self.lower_type(machine_id, carrier_type_id)
            }
            TypeKind::Data => {
                let record_id = self.record_for_symbol(row.data_first).ok_or_else(|| {
                    refuse(
                        machine_id,
                        Construct::Machine,
                        Unserved::Type("data declaration not lowered to RecordType"),
                    )
                })?;
                Ok(Some(ValueType::Record(
                    record_id,
                    Qualification::NONE,
                    Regions::NONE,
                )))
            }
            TypeKind::Reference => {
                let inner_type_id = TypeId::new(row.data_first).ok_or_else(|| {
                    refuse(
                        machine_id,
                        Construct::Machine,
                        Unserved::Type("reference type missing referent"),
                    )
                })?;
                self.lower_type(machine_id, inner_type_id)
            }
            _ => Err(refuse(
                machine_id,
                Construct::Machine,
                Unserved::Type("unlowered TypePool kind on side-table path"),
            )),
        }
    }

    /// Returns reference access if `type_id` is a `TypeKind::Reference`.
    pub(crate) fn reference_access(
        &self,
        type_id: TypeId,
    ) -> Option<language_core::ReferenceAccess> {
        let row = self.typed.type_pool.row(type_id)?;
        if row.kind != TypeKind::Reference {
            return None;
        }
        if row.data_second == typed_trees::side_table::REFERENCE_ACCESS_MUTABLE {
            Some(language_core::ReferenceAccess::Mutable)
        } else {
            Some(language_core::ReferenceAccess::Shared)
        }
    }
}

fn integer_type_for_builtin_or_row(
    type_id: TypeId,
    data_first: u32,
    data_second: u32,
) -> Option<IntegerType> {
    match type_id {
        TypeId::U8 => IntegerType::new(IntegerSign::Unsigned, 8).ok(),
        TypeId::U16 => IntegerType::new(IntegerSign::Unsigned, 16).ok(),
        TypeId::U32 => IntegerType::new(IntegerSign::Unsigned, 32).ok(),
        TypeId::U64 => IntegerType::new(IntegerSign::Unsigned, 64).ok(),
        TypeId::I8 => IntegerType::new(IntegerSign::Signed, 8).ok(),
        TypeId::I16 => IntegerType::new(IntegerSign::Signed, 16).ok(),
        TypeId::I32 => IntegerType::new(IntegerSign::Signed, 32).ok(),
        TypeId::I64 => IntegerType::new(IntegerSign::Signed, 64).ok(),
        TypeId::ADDRESS => IntegerType::address(64).ok(),
        TypeId::ISIZE => IntegerType::new(IntegerSign::Signed, 64).ok(),
        _ => {
            let sign = if data_first != 0 {
                IntegerSign::Signed
            } else {
                IntegerSign::Unsigned
            };
            let bits = u16::try_from(data_second).ok()?;
            IntegerType::new(sign, bits).ok()
        }
    }
}
