//! Witnesses carried by a field use in its authored machine. Folding a body
//! retains that member and expression in SourceOrigin. The lowering that
//! materializes the operation supplies its actual structural place.
use crate::SourceOrigin;
use crate::body::{Regions, ValueType};
use crate::source_state::SourceNode;
use crate::source_state::expression::ExpressionHandle;
use crate::source_state::package_openings::PackageOpeningHandle;
use semantic_vocabulary::{MachineId, StructuralTypeId};
use symbols::SymbolHandle;
use terminal_check_tables::Checked;

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct FieldOpening {
    pub opening: PackageOpeningHandle,
    pub witnesses: Vec<StructuralTypeId>,
}

type FieldOpeningKey = (MachineId, u32, u32);

#[derive(Debug, Clone, Default)]
pub(crate) struct FieldOpenings(Vec<(FieldOpeningKey, FieldOpening)>);

impl FieldOpenings {
    fn key(member: MachineId, expression: ExpressionHandle) -> FieldOpeningKey {
        (member, expression.arena_index(), expression.generation())
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    pub(crate) fn get(&self, source: SourceOrigin) -> Option<&FieldOpening> {
        let (_, SourceNode::Expression(expression)) = source.node()? else {
            return None;
        };
        let key = Self::key(source.source_member()?, expression);
        self.0
            .binary_search_by_key(&key, |(existing, _)| *existing)
            .ok()
            .map(|index| &self.0[index].1)
    }

    fn record_consistent(
        &mut self,
        member: MachineId,
        expression: ExpressionHandle,
        opening: FieldOpening,
    ) -> bool {
        let key = Self::key(member, expression);
        match self.0.binary_search_by_key(&key, |(existing, _)| *existing) {
            Ok(index) => self.0[index].1 == opening,
            Err(index) => {
                self.0.insert(index, (key, opening));
                true
            }
        }
    }
}

impl crate::read::Program<'_> {
    pub(in crate::read) fn opened_field_type(
        &mut self,
        id: MachineId,
        field: SymbolHandle,
        record: StructuralTypeId,
        regions: Regions,
        source: SourceOrigin,
    ) -> Checked<Option<ValueType>> {
        let Some((_, SourceNode::Expression(expression))) = source.node() else {
            return Ok(None);
        };
        let Some(projection) = self.typed.package_projection(expression).copied() else {
            return Ok(None);
        };
        if projection.field != field {
            return Err(crate::reject(
                id,
                source,
                "package projection changed its selected field",
            ));
        }
        let witness_entries = &self.typed.package_opening(projection.opening).witnesses;
        let mut witnesses = Vec::with_capacity(witness_entries.len());
        let mut rigid_parameters = Vec::with_capacity(witness_entries.len());
        for (_, witness) in witness_entries {
            let ValueType::Record(record, ..) = self.value_type(id, *witness)? else {
                return Err(crate::publication::identity(
                    id,
                    "opened witness lost its structural carrier",
                ));
            };
            let symbol = self
                .typed
                .type_reference_table
                .type_reference(*witness)
                .as_named_symbol()
                .ok_or_else(|| {
                    crate::reject(id, source, "opened witness lost its nominal binder")
                })?;
            rigid_parameters.push(symbol);
            witnesses.push(record);
        }
        let prepared = FieldOpening {
            opening: projection.opening,
            witnesses,
        };
        let member = source.source_member().ok_or_else(|| {
            crate::reject(id, source, "package projection lost its machine occurrence")
        })?;
        if !self
            .field_openings
            .record_consistent(member, expression, prepared)
        {
            return Err(crate::reject(
                id,
                source,
                "one projection has two opened field types",
            ));
        }
        // A projected Owner<S> carries this subject's fresh S, which is in
        // scope for the selected field just as a declaration binder is in
        // scope while reading its schema.
        let scope = std::sync::Arc::new(crate::source_state::SourceTypeScope {
            parent: Some(self.source_scope.clone()),
            substitutions: Vec::new(),
            rigid_parameters,
        });
        let outer = std::mem::replace(&mut self.source_scope, scope);
        let value_type = self.value_type(id, projection.result_type);
        self.source_scope = outer;
        let value_type = value_type?;
        let substitution = self.field_regions(id, record, regions)?;
        Ok(Some(self.substitute(value_type, &substitution)))
    }
}
