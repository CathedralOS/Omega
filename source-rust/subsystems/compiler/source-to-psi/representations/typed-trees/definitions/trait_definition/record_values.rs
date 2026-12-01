//! Resolve names of closed static operation records in their typed declaration scopes.

use super::{AppliedTraitScope, TraitDefinition};
use crate::source_state::expression::ExpressionNode;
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
        match signature.contract_axes.require_closed() {
            Ok(()) => Ok(()),
            Err(language_core::OpenContractAxis::Reaches) => Err(
                "leaves `reaches` open; write an explicit `reaches` ceiling (or `reaches none`)",
            ),
            Err(language_core::OpenContractAxis::Crashes) => Err(
                "leaves `crashes` open; write an explicit `crashes` ceiling (or `crashes none`)",
            ),
        }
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
            if constant.evaluated_record_conformance.is_valid() {
                symbol = constant.evaluated_record_conformance;
                break;
            }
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
        if constant.evaluation_entry.is_valid()
            || self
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
            || self
                .pending_computed_record_constant(constant.symbol)
                .is_some()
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
            if constant.evaluated_record_conformance.is_valid() {
                symbol = constant.evaluated_record_conformance;
                break;
            }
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

    /// Follow a `const` alias chain to any terminal operation-record constant
    /// whose initializer is computed (not a direct `Name`) and has not yet
    /// been materialized as a checked conformance record.
    pub fn pending_computed_record_constant(
        &self,
        mut symbol: SymbolHandle,
    ) -> Option<SymbolHandle> {
        let mut visited = Vec::new();
        while let Some(constant) = self.const_declaration_by_symbol(symbol) {
            if visited.contains(&symbol) {
                return None;
            }
            visited.push(symbol);
            self.static_record_schema(constant.declared_type, symbol)?;
            if constant.evaluated_record_conformance.is_valid() {
                return None;
            }
            let initializer = constant.authored_initializer;
            if !self.expression_table.expression_is_valid(initializer) {
                return None;
            }
            match self.expression_table.expression(initializer) {
                ExpressionNode::Name(path) => symbol = path.symbol,
                _ => return Some(symbol),
            }
        }
        None
    }

    /// Turn an evaluated operation-record constant into its checked
    /// `Conformance` declaration so Build provider selection and static record
    /// consumers check every selected machine against its exact requirement.
    pub fn materialize_evaluated_record_conformance(
        &mut self,
        constant_symbol: SymbolHandle,
    ) -> Result<SymbolHandle, String> {
        use super::{Conformance, ConformanceRow, ConformanceRowSource};
        use application_identity::const_value::DecodedCanonicalConstValue;

        let const_handle = self
            .roots
            .const_declarations
            .handles()
            .find(|&handle| self.tables.const_declarations.get(handle).symbol == constant_symbol)
            .ok_or_else(|| "computed operation record constant disappeared".to_owned())?;
        let constant = self.tables.const_declarations.get(const_handle).clone();
        if constant.evaluated_record_conformance.is_valid() {
            return Ok(constant.evaluated_record_conformance);
        }
        let encoding = constant
            .evaluated_value
            .as_ref()
            .and_then(numeric_literals::EvaluatedConstant::encoding)
            .ok_or_else(|| {
                "computed operation record constant has no evaluated value".to_owned()
            })?;
        let decoded = application_identity::const_value::decode_declaration_value(encoding)
            .ok_or_else(|| {
                "computed operation record constant lost its canonical encoding".to_owned()
            })?;
        let DecodedCanonicalConstValue::Record { fields, .. } = decoded else {
            return Err("computed operation record constant did not evaluate to a record".into());
        };
        let (trait_symbol, trait_name, trait_arguments) = {
            let schema = self
                .static_record_schema(constant.declared_type, constant_symbol)
                .ok_or_else(|| "constant does not declare an operation record schema".to_owned())?;
            if !schema.declaration.lifetime_parameters.is_empty() {
                return Err(
                    "computed operation record constant with lifetime parameters is not supported"
                        .into(),
                );
            }
            if schema.declaration.has_value_fields(self) {
                return Err(
                    "computed operation record constant cannot carry unfixed value fields".into(),
                );
            }
            let trait_arguments = self
                .trait_type_parameters(schema.declaration)
                .iter()
                .map(|parameter| {
                    schema
                        .substitutions
                        .iter()
                        .find(|(symbol, _)| *symbol == parameter.symbol)
                        .map(|(_, argument)| *argument)
                        .ok_or_else(|| {
                            "computed operation record schema lost a static argument".to_owned()
                        })
                })
                .collect::<Result<Vec<_>, _>>()?;
            (
                schema.declaration.symbol,
                schema.declaration.name.clone(),
                trait_arguments,
            )
        };
        let data_fields = {
            let declaration = self
                .data_definition_by_symbol(trait_symbol)
                .ok_or_else(|| {
                    "computed operation record schema has no retained record shape".to_owned()
                })?;
            self.data_members(declaration)
                .iter()
                .map(|member| {
                    member.as_field().cloned().ok_or_else(|| {
                        "computed operation record schema has a non-field member".to_owned()
                    })
                })
                .collect::<Result<Vec<_>, _>>()?
        };
        if fields.len() != data_fields.len() {
            return Err(
                "computed operation record constant differs from its declared schema field count"
                    .into(),
            );
        }
        let mut rows = Vec::with_capacity(fields.len());
        for (data_field, (field_name, field_value)) in data_fields.iter().zip(fields.iter()) {
            if data_field.member_identity().spelling() != *field_name {
                return Err(
                    "computed operation record constant differs from its declared schema field identity"
                        .into(),
                );
            }
            let DecodedCanonicalConstValue::StaticCallable {
                declaration,
                application: None,
                requirement: Some(requirement_identity),
            } = field_value
            else {
                return Err(
                    "computed operation record field must hold an exact requirement-bound machine selection"
                        .into(),
                );
            };
            let (declaring_trait, signature) = self
                .trait_machine_signature(data_field.symbol)
                .ok_or_else(|| {
                    "computed operation record field lost its trait requirement".to_owned()
                })?;
            if self.trait_requirement_callable_identity_text(declaring_trait, signature)
                != *requirement_identity
            {
                return Err(
                    "computed operation record field is bound to a different requirement".into(),
                );
            }
            let machine_symbol = self
                .resolve_static_callable_machine(declaration)
                .ok_or_else(|| {
                    "computed operation record field lost its exact source machine".to_owned()
                })?;
            let machine = self
                .machine_by_own_or_state_symbol(machine_symbol)
                .ok_or_else(|| {
                    "computed operation record field has no machine declaration".to_owned()
                })?;
            if machine.supply_mode.is_boundary_declaration() {
                return Err(
                    "computed provider record cannot select a boundary requirement directly".into(),
                );
            }
            let entry = self
                .machine_states(machine)
                .first()
                .ok_or_else(|| "computed operation record field has no entry state".to_owned())?;
            rows.push(ConformanceRow {
                declaring_trait: declaring_trait.symbol,
                declaring_trait_name: declaring_trait.name.clone(),
                requirement: signature.symbol,
                requirement_name: signature.name.clone(),
                realization_machine: machine.symbol,
                realization_state: entry.symbol,
                realization_name: machine.name.clone(),
                source: ConformanceRowSource::Reference,
            });
        }
        let conformance_name = format!(
            "@computed-record<{}>",
            self.symbols.display_path(constant_symbol, "::")
        );
        let conformance_symbol = self.symbols.insert_generated_root_from(
            constant_symbol,
            symbols::SymbolKind::Conformance,
            &conformance_name,
        );
        let arguments = if trait_arguments.is_empty() {
            arena::HandleSpan::empty()
        } else {
            self.type_reference_table
                .insert_type_reference_handles(trait_arguments)
        };
        self.push_conformance(Conformance {
            symbol: conformance_symbol,
            is_public: constant.is_public,
            lifetime_parameters: Vec::new(),
            type_parameters: arena::HandleSpan::empty(),
            trait_name,
            trait_symbol,
            trait_lifetime_arguments: Vec::new(),
            arguments,
            alias: None,
            rows,
            value_identity: Default::default(),
        });
        self.tables
            .const_declarations
            .get_mut(const_handle)
            .evaluated_record_conformance = conformance_symbol;
        Ok(conformance_symbol)
    }
}
