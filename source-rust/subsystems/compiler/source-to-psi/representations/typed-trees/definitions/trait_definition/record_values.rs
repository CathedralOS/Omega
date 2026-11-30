//! Resolve names of closed static operation records in their typed declaration scopes.

use super::{AppliedTraitScope, TraitDefinition};
use crate::source_state::expression::ExpressionNode;
use crate::source_state::signature::SignatureContractKind;
use crate::source_state::{TypedTrees, constant::ConstDeclaration};
use application_identity::const_value::CanonicalConstValue;
use symbols::SymbolHandle;

impl TraitDefinition {
    /// Both ordinary and erased fields contribute to the value of an operation record.
    pub fn has_value_fields(&self, program: &TypedTrees) -> bool {
        program
            .symbols
            .child_handles(self.symbol)
            .into_iter()
            .flatten()
            .any(|field| program.symbols.get(field).kind == symbols::SymbolKind::Field)
    }
}

/// What a closed static operation-record operand selects: either an authored
/// implementation (`Conformance`) or a boundary-slot view of one declared
/// ordinary parent application.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum StaticRecordTarget {
    /// A closed named implementation (`Simulated satisfies ClockOps<SimClock>`).
    Implementation(SymbolHandle),
    /// A boundary trait (`slot`, e.g. `WallClock`) viewed as one declared
    /// ordinary parent (`parent_trait`, e.g. `ClockOps`) in its declared
    /// inheritance graph.
    BoundarySlotView {
        slot: SymbolHandle,
        parent_trait: SymbolHandle,
    },
}

impl StaticRecordTarget {
    pub fn implementation(self) -> Option<SymbolHandle> {
        match self {
            Self::Implementation(symbol) => Some(symbol),
            Self::BoundarySlotView { .. } => None,
        }
    }

    pub fn boundary_slot(self) -> Option<SymbolHandle> {
        match self {
            Self::BoundarySlotView { slot, .. } => Some(slot),
            Self::Implementation(_) => None,
        }
    }
}

/// The exact static operation record selected by a constant and the constants
/// through which it was selected. Its member contracts are checked at construction.
pub struct NamedRecordSelection {
    pub target: StaticRecordTarget,
    pub constants: Vec<SymbolHandle>,
}

impl NamedRecordSelection {
    pub fn implementation(&self) -> Option<SymbolHandle> {
        self.target.implementation()
    }
}

impl TypedTrees {
    /// Check that a trait requirement has explicit `reaches` and `crashes` clauses,
    /// as required for any boundary requirement or ordinary parent requirement
    /// inherited by a boundary trait (`conformances.md#boundary-slots-as-static-implementations`).
    pub fn requirement_has_closed_boundary_contract(
        &self,
        signature: &crate::source_state::signature::StateSignature,
    ) -> Result<(), &'static str> {
        let mut current = signature.symbol;
        let mut has_reaches = false;
        let mut visited = Vec::new();
        while self.symbols.symbols().nodes().is_valid(current) && !visited.contains(&current) {
            visited.push(current);
            if self
                .authored_service_reach_rows_for(current)
                .next()
                .is_some()
            {
                has_reaches = true;
                break;
            }
            if let Some(application) = self.closed_requirement_application(current) {
                current = application.template;
            } else {
                break;
            }
        }
        if !has_reaches {
            return Err(
                "leaves `reaches` open; write an explicit `reaches` ceiling (or `reaches none`)",
            );
        }
        let clauses = self
            .signature_contracts
            .span(signature.contracts)
            .unwrap_or_default();
        let has_crashes = signature.declares_no_crash_route
            || clauses
                .iter()
                .any(|clause| matches!(clause.kind, SignatureContractKind::Crashes { .. }));
        if !has_crashes {
            return Err(
                "leaves `crashes` open; write an explicit `crashes` ceiling (or `crashes none`)",
            );
        }
        Ok(())
    }

    /// Verify that every requirement inherited from an ordinary parent trait
    /// by a `boundary trait` writes explicit `reaches` and `crashes` ceilings.
    pub fn check_boundary_trait_inherited_contracts(
        &self,
        declaration: &TraitDefinition,
    ) -> Result<(), String> {
        if !declaration.is_boundary || declaration.requires.is_empty() {
            return Ok(());
        }
        let root = AppliedTraitScope::abstract_scope(declaration);
        let scopes =
            crate::source_state::service_declarations::projection::inherited_scopes(self, root)
                .map_err(|diagnostic| diagnostic.message)?;
        for scope in scopes.iter().skip(1) {
            if scope.declaration.is_boundary {
                continue;
            }
            for signature in self.trait_machine_signatures(scope.declaration) {
                if let Err(missing) = self.requirement_has_closed_boundary_contract(signature) {
                    return Err(format!(
                        "boundary trait `{}` inherits ordinary requirement `{}::{}` which {missing}",
                        declaration.name.as_str(),
                        scope.declaration.name.as_str(),
                        signature.name.as_str(),
                    ));
                }
            }
        }
        Ok(())
    }

    /// Resolve a boundary trait (`slot`, e.g. `WallClock`) as a static
    /// implementation view of an ordinary parent `required` (e.g. `ClockOps<NoState>`).
    ///
    /// Returns:
    /// - `Ok(None)` when `slot` is not a boundary trait.
    /// - `Ok(Some(parent_scope))` when `slot` is a closed boundary trait that
    ///   inherits `required` (directly or transitively) with an exact matching
    ///   application and no witness fields.
    /// - `Err(reason)` when `slot` IS a boundary trait but cannot be viewed as
    ///   `required` (unrelated trait, mismatched arguments, ambiguous inheritance,
    ///   open inherited contract, or value/witness fields).
    pub fn boundary_slot_view_scope<'program>(
        &'program self,
        slot: SymbolHandle,
        required: &AppliedTraitScope<'program>,
        closed_schema: bool,
    ) -> Result<Option<AppliedTraitScope<'program>>, String> {
        let Some(declaration) = self.trait_definition_by_symbol(slot) else {
            return Ok(None);
        };
        if !declaration.is_boundary {
            return Ok(None);
        }
        if required.declaration.is_boundary {
            return Err(format!(
                "boundary trait `{}` cannot be viewed as boundary trait `{}`; a boundary-slot view targets an inherited ordinary trait",
                declaration.name.as_str(),
                required.declaration.name.as_str(),
            ));
        }
        if !declaration.type_parameters.is_empty() || !declaration.lifetime_parameters.is_empty() {
            return Err(format!(
                "boundary trait `{}` requires its complete closed application before forming a static implementation view",
                declaration.name.as_str(),
            ));
        }
        let root = AppliedTraitScope::abstract_scope(declaration);
        let scopes =
            crate::source_state::service_declarations::projection::inherited_scopes(self, root)
                .map_err(|diagnostic| diagnostic.message)?;
        let mut same_trait = Vec::new();
        let mut matched = Vec::new();
        for scope in scopes.into_iter().skip(1) {
            if scope.declaration.is_boundary
                || scope.declaration.symbol != required.declaration.symbol
            {
                continue;
            }
            same_trait.push(scope.clone());
            if !closed_schema || required.same_application(self, &scope) {
                matched.push(scope);
            }
        }
        let parent = match matched.len() {
            0 => {
                if same_trait.is_empty() {
                    return Err(format!(
                        "boundary trait `{}` does not inherit `{}`",
                        declaration.name.as_str(),
                        required.declaration.name.as_str(),
                    ));
                }
                return Err(format!(
                    "boundary trait `{}` inherits `{}` with different arguments than required",
                    declaration.name.as_str(),
                    required.declaration.name.as_str(),
                ));
            }
            1 => matched.pop().expect("single matched parent"),
            _ => {
                return Err(format!(
                    "boundary trait `{}` inherits `{}` ambiguously",
                    declaration.name.as_str(),
                    required.declaration.name.as_str(),
                ));
            }
        };
        let mut has_witness_field = false;
        let mut open_contract: Option<String> = None;
        parent
            .try_visit(self, &mut |scope| {
                if scope.declaration.has_value_fields(self) {
                    has_witness_field = true;
                }
                for signature in self.trait_machine_signatures(scope.declaration) {
                    if let Err(missing) = self.requirement_has_closed_boundary_contract(signature) {
                        open_contract.get_or_insert_with(|| {
                            format!(
                                "boundary trait `{}` inherits ordinary requirement `{}::{}` which {missing}",
                                declaration.name.as_str(),
                                scope.declaration.name.as_str(),
                                signature.name.as_str(),
                            )
                        });
                    }
                }
                Ok(())
            })
            .map_err(str::to_owned)?;
        if has_witness_field {
            return Err(format!(
                "boundary-slot view of `{}` as `{}` is unavailable because `{}` declares value or witness fields not fixed by the slot's public contract",
                declaration.name.as_str(),
                required.declaration.name.as_str(),
                required.declaration.name.as_str(),
            ));
        }
        if let Some(reason) = open_contract {
            return Err(reason);
        }
        Ok(Some(parent))
    }

    /// Resolve a `const` alias chain, named implementation, or boundary trait
    /// against a required operation-record schema.
    pub fn resolve_static_record_target<'program>(
        &'program self,
        mut symbol: SymbolHandle,
        required: &AppliedTraitScope<'program>,
        closed_schema: bool,
    ) -> Result<
        (
            StaticRecordTarget,
            AppliedTraitScope<'program>,
            Vec<SymbolHandle>,
        ),
        String,
    > {
        let mut constants = Vec::new();
        while let Some(constant) = self.const_declaration_by_symbol(symbol) {
            if constants.contains(&symbol) {
                return Err("static operation record depends on its own value".into());
            }
            let schema = self
                .static_record_schema(constant.declared_type, symbol)
                .ok_or_else(|| "constant does not declare an operation record schema".to_owned())?;
            let matches = if closed_schema {
                required.same_application(self, &schema)
                    || required
                        .same_family_index_differences(self, &schema)
                        .is_some()
            } else {
                required.declaration.symbol == schema.declaration.symbol
            };
            if !matches {
                return Err("constant selects an operation record of a different schema".into());
            }
            constants.push(symbol);
            let initializer = constant.authored_initializer;
            if !self.expression_table.expression_is_valid(initializer) {
                return Err("static operation record lost its typed initializer".into());
            }
            let ExpressionNode::Name(path) = self.expression_table.expression(initializer) else {
                return Err(
                    "static operation record requires a checked value for its computed initializer"
                        .into(),
                );
            };
            symbol = path.symbol;
        }
        if let Some(parent) = self.boundary_slot_view_scope(symbol, required, closed_schema)? {
            return Ok((
                StaticRecordTarget::BoundarySlotView {
                    slot: symbol,
                    parent_trait: parent.declaration.symbol,
                },
                parent,
                constants,
            ));
        }
        let selected = self
            .conformance_by_symbol(symbol)
            .ok_or_else(|| "a static record operand has no named record declaration".to_owned())?;
        if !self.implementation_is_closed_value(symbol)
            && (!selected.lifetime_parameters.is_empty()
                || !self.conformance_type_parameters(selected).is_empty())
        {
            return Err("a static record operand needs its complete closed application".into());
        }
        let actual = AppliedTraitScope::from_conformance(self, selected).ok_or_else(|| {
            "a static record operand lost its complete schema application".to_owned()
        })?;
        let matches = if closed_schema {
            required.same_application(self, &actual)
                || required
                    .same_family_index_differences(self, &actual)
                    .is_some()
        } else {
            required.declaration.symbol == actual.declaration.symbol
        };
        if !matches {
            return Err("a static record operand has another declared schema".into());
        }
        Ok((
            StaticRecordTarget::Implementation(self.implementation_value_head(symbol)),
            actual,
            constants,
        ))
    }

    /// A closed named record has its canonical fields before any code is run.
    /// The lowered checker must still judge the selected conformance or slot.
    pub fn named_record_constant_value(
        &self,
        constant: &ConstDeclaration,
    ) -> Result<Option<(NamedRecordSelection, CanonicalConstValue)>, String> {
        if self
            .static_record_schema(constant.declared_type, constant.symbol)
            .is_none()
            || !self
                .expression_table
                .expression_is_valid(constant.authored_initializer)
            || !matches!(
                self.expression_table
                    .expression(constant.authored_initializer),
                ExpressionNode::Name(_)
            )
        {
            return Ok(None);
        }
        let selected = self.named_record_selection(constant.symbol)?;
        let sources = source_admission::source_identity::toolchain_source_identities(
            self.symbols.source_files(),
        )
        .map_err(|_| "static operation record lost its source inventory".to_owned())?;
        let value = self
            .canonical_static_record_target_value(selected.target, &sources)
            .map_err(str::to_owned)?;
        Ok(Some((selected, value)))
    }

    pub fn named_record_selection(
        &self,
        mut symbol: SymbolHandle,
    ) -> Result<NamedRecordSelection, String> {
        let mut constants = Vec::new();
        let mut declared = None::<AppliedTraitScope<'_>>;
        while let Some(constant) = self.const_declaration_by_symbol(symbol) {
            if constants.contains(&symbol) {
                return Err("static operation record depends on its own value".into());
            }
            let schema = self
                .static_record_schema(constant.declared_type, symbol)
                .ok_or_else(|| "constant does not declare an operation record schema".to_owned())?;
            if declared
                .as_ref()
                .is_some_and(|current| !schema.same_application(self, current))
            {
                return Err("constant selects an operation record of a different schema".into());
            }
            declared = Some(schema);
            constants.push(symbol);
            let initializer = constant.authored_initializer;
            if !self.expression_table.expression_is_valid(initializer) {
                return Err("static operation record lost its typed initializer".into());
            }
            let ExpressionNode::Name(path) = self.expression_table.expression(initializer) else {
                return Err(
                    "static operation record requires a checked value for its computed initializer"
                        .into(),
                );
            };
            symbol = path.symbol;
        }
        if let Some(required) = declared.as_ref()
            && let Some(parent) = self.boundary_slot_view_scope(symbol, required, true)?
        {
            return Ok(NamedRecordSelection {
                target: StaticRecordTarget::BoundarySlotView {
                    slot: symbol,
                    parent_trait: parent.declaration.symbol,
                },
                constants,
            });
        }
        let selected = self
            .conformance_by_symbol(symbol)
            .ok_or_else(|| "constant does not select a named operation record".to_owned())?;
        let actual = AppliedTraitScope::from_conformance(self, selected)
            .ok_or_else(|| "selected operation record lost its complete schema".to_owned())?;
        if !selected.type_parameters.is_empty() || !selected.lifetime_parameters.is_empty() {
            return Err("constant selects an operation record with unbound arguments".into());
        }
        if declared
            .as_ref()
            .is_some_and(|schema| !schema.same_application(self, &actual))
        {
            return Err("constant selects an operation record of a different schema".into());
        }
        Ok(NamedRecordSelection {
            target: StaticRecordTarget::Implementation(symbol),
            constants,
        })
    }
}
