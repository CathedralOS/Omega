use super::IndexIdentityArgument;
pub(crate) mod captures {
    use super::{
        CoordinateTag, IndexIdentityArgument, PortableMachineApplications, TypeIdentityContext,
        atom, compound, conformances, static_binding_operand,
    };
    use crate::source_state::CapturedMachineApplication;
    use crate::source_state::TypedTrees;
    use crate::source_state::expression::{StaticMachineArgument, StaticSymbolApplication};

    impl PortableMachineApplications {
        pub(crate) fn capture(
            &self,
            program: &TypedTrees,
            selection: &CapturedMachineApplication,
            capture: &crate::source_state::CapturedMachineDeclaration,
            context: &TypeIdentityContext<'_>,
        ) -> Result<String, String> {
            let original = program
                .machine_by_symbol(capture.template)
                .ok_or("captured member lost its original declaration")?;
            let instance = program
                .machine_by_symbol(capture.instance)
                .ok_or("captured member lost its executable declaration")?;
            let closed = &selection.conformance_application;
            let implementation = program
                .captured_conformance_owner(selection, capture)
                .ok_or("captured declaration does not belong to its selecting implementation")?;
            if !selection.binding_application().is_valid()
                || !selection.supplying_application.is_valid()
            {
                return Err("captured member lost its binding or supplying application".into());
            }
            let binding = program.static_machine_application(selection.binding_application());
            let supplying = program.static_machine_application(selection.supplying_application);
            if binding.binding_declaration != implementation.symbol
                || binding.lexical_owner != supplying.lexical_owner
            {
                return Err(
                    "captured member bindings changed implementation or supplying owner".into(),
                );
            }
            let context = TypeIdentityContext {
                application_owner: binding.lexical_owner,
                application_argument_owner: binding.lexical_owner,
                ..*context
            };
            let parameters = program.conformance_type_parameters(implementation);
            let arguments =
                program.static_machine_application_arguments(selection.binding_application());
            let bindings =
                program.static_machine_application_bindings(selection.binding_application());
            if parameters.len() != bindings.len() || parameters.len() != arguments.len() {
                return Err(
                    "captured member has an incomplete implementation argument list".into(),
                );
            }
            for (parameter, argument) in parameters.iter().zip(arguments) {
                let mut matching = bindings
                    .iter()
                    .filter(|binding| binding.parameter == parameter.symbol);
                let selected = matching
                    .next()
                    .ok_or("captured member is missing an implementation parameter binding")?;
                if matching.next().is_some() {
                    return Err(
                        "captured member repeats an implementation parameter binding".into(),
                    );
                }
                let (_, operand) = static_binding_operand(&parameter.kind, &selected.value)?;
                if super::super::substitution::index_argument(program, operand, &context)
                    != super::super::substitution::index_argument(
                        program,
                        IndexIdentityArgument::StaticArgument(argument),
                        &context,
                    )
                {
                    return Err(format!(
                        "captured member binding for `{}` differs from its selected argument",
                        parameter.name
                    ));
                }
            }
            let lifetimes = program
                .static_application_lifetimes_for_declaration(
                    selection.binding_application(),
                    implementation.symbol,
                )
                .map_err(str::to_owned)?;
            if lifetimes.len() != implementation.lifetime_parameters.len() {
                return Err(
                    "captured member has an incomplete implementation lifetime list".into(),
                );
            }
            let mut lifetime_arguments = Vec::with_capacity(lifetimes.len());
            for parameter in &implementation.lifetime_parameters {
                let argument = lifetimes
                    .iter()
                    .find(|binding| binding.parameter == *parameter)
                    .ok_or("captured member lost an implementation lifetime binding")?;
                lifetime_arguments.push(argument.argument.clone());
            }
            let selected = StaticMachineArgument {
                symbol: implementation.symbol,
                application: Some(Box::new(StaticSymbolApplication {
                    member: Default::default(),
                    arguments: arguments.into(),
                    lifetime_arguments: lifetime_arguments.into(),
                })),
                ..Default::default()
            };
            let implementation_identity =
                conformances::project(program, closed, &selected, &context)?;

            let states = program
                .captured_machine_states
                .span_or_empty(capture.states);
            if states.len() != program.machine_states(original).len()
                || states.len() != program.machine_states(instance).len()
                || states.iter().enumerate().any(|(ordinal, state)| {
                    states.slice(0..ordinal).iter().any(|earlier| {
                        earlier.template == state.template || earlier.instance == state.instance
                    }) || !program.instantiated_machine_state_matches(
                        capture.instance,
                        capture.template,
                        state.template,
                        state.instance,
                    )
                })
            {
                return Err("captured member changed its explicit entry correspondence".into());
            }
            let origin = self.origin(
                program,
                capture.instance,
                capture.template,
                &capture.normalized_template_identity,
                &context,
            )?;
            Ok(compound(
                CoordinateTag::CapturedCallable,
                [
                    origin,
                    atom(CoordinateTag::Declaration, &implementation_identity),
                ],
            ))
        }
    }
}
pub(crate) mod conformances {
    use super::super::IndexIdentityArgument;
    use super::super::constraint_identity::{atom, compound};
    use super::super::coordinates::CoordinateTag;
    use super::super::identity_context::TypeIdentityContext;
    use super::super::substitution::index_argument;
    use crate::source_state::TypedTrees;
    use crate::source_state::expression::{StaticMachineArgument, StaticSymbolApplication};
    use crate::source_state::name::Identifier;
    use crate::source_state::{ClosedConformanceApplication, ClosedConformanceConstArgument};
    use application_identity::type_identity::vocabulary::Label;

    pub(crate) fn project(
        program: &TypedTrees,
        closed: &ClosedConformanceApplication,
        supplied: &StaticMachineArgument,
        context: &TypeIdentityContext<'_>,
    ) -> Result<String, String> {
        let declaration = program
            .conformance_by_symbol(closed.declaration)
            .ok_or("specialized callable lost its selected implementation declaration")?;
        if declaration.trait_symbol != closed.trait_definition {
            return Err("selected implementation changed its declared trait".into());
        }
        if declaration.rows.len() != closed.rows.len()
            || declaration
                .rows
                .iter()
                .zip(&closed.rows)
                .any(|(declared, selected)| {
                    declared.declaring_trait != selected.declaring_trait
                        || declared.requirement != selected.requirement
                        || declared.realization_machine != selected.realization_machine
                        || declared.realization_state != selected.realization_state
                })
        {
            return Err(
                "selected implementation methods differ from its exact declaration rows".into(),
            );
        }
        let mut selected = StaticMachineArgument {
            symbol: closed.declaration,
            application: Some(Box::new(StaticSymbolApplication {
                member: Default::default(),
                lifetime_arguments: closed
                    .lifetime_arguments
                    .iter()
                    .map(Identifier::generated)
                    .collect(),
                arguments: closed.arguments.clone(),
            })),
            ..Default::default()
        };
        let mut supplied = supplied.clone();
        if program.conformance_type_parameters(declaration).is_empty()
            && declaration.lifetime_parameters.is_empty()
        {
            for argument in [&mut supplied, &mut selected] {
                if argument.application.as_ref().is_some_and(|application| {
                    !application.member.is_valid()
                        && application.arguments.is_empty()
                        && application.lifetime_arguments.is_empty()
                }) {
                    argument.application = None;
                }
            }
        }
        let own_arguments = index_argument(
            program,
            IndexIdentityArgument::StaticArgument(&selected),
            context,
        );
        if own_arguments
            != index_argument(
                program,
                IndexIdentityArgument::StaticArgument(&supplied),
                context,
            )
        {
            return Err(
                "specialized callable conformance binding differs from its checked application"
                    .into(),
            );
        }
        let scope = closed
            .trait_scope
            .scope(program)
            .ok_or("selected implementation lost its prepared trait application")?;
        if scope.declaration.symbol != closed.trait_definition {
            return Err("selected implementation's prepared scope names another trait".into());
        }
        validate_selected_scope(program, declaration, closed, &scope, context)?;
        let trait_application = scope.with_identity_scopes(program, |scopes| {
            let mut arguments = Vec::new();
            for parameter in program.trait_type_parameters(scope.declaration) {
                let (reference, outer) = scope
                    .parameter_application(parameter.symbol)
                    .ok_or("selected implementation lost a target trait argument")?;
                let context = TypeIdentityContext {
                    application_owner: scope.argument_owner,
                    application_argument_owner: scope.argument_owner,
                    application_scopes: &scopes[..outer],
                    ..*context
                };
                let operand = if parameter.kind.is_const_or_value() {
                    IndexIdentityArgument::TypeReference(reference)
                } else {
                    IndexIdentityArgument::TypeArgument(reference)
                };
                arguments.push(index_argument(program, operand, &context));
            }
            let context = TypeIdentityContext {
                application_owner: scope.argument_owner,
                application_argument_owner: scope.argument_owner,
                application_scopes: scopes,
                ..*context
            };
            let lifetimes = scope
                .declaration
                .lifetime_parameters
                .iter()
                .map(|parameter| context.lifetime(program, parameter.as_str()));
            Ok::<_, String>(compound(
                CoordinateTag::TraitApplication,
                [
                    context.name(program, closed.trait_definition, ""),
                    compound(CoordinateTag::Arguments, arguments),
                    compound(CoordinateTag::Lifetimes, lifetimes),
                ],
            ))
        })?;
        let type_identity = |reference| {
            index_argument(
                program,
                IndexIdentityArgument::TypeArgument(reference),
                context,
            )
        };
        let constants = closed.const_arguments.iter().map(|argument| {
            let fields = match argument {
                ClosedConformanceConstArgument::Evaluated {
                    parameter_carrier,
                    declared_carrier,
                    value,
                } => vec![
                    atom(Label::Kind, "evaluated"),
                    type_identity(*parameter_carrier),
                    type_identity(*declared_carrier),
                    atom(CoordinateTag::Const, &value.encoding),
                ],
                ClosedConformanceConstArgument::CallerExpression {
                    parameter_carrier,
                    expression,
                } => vec![
                    atom(Label::Kind, "expression"),
                    type_identity(*parameter_carrier),
                    index_argument(
                        program,
                        IndexIdentityArgument::TypeReference(*expression),
                        context,
                    ),
                ],
                ClosedConformanceConstArgument::CallerBinder {
                    parameter_carrier,
                    binder,
                    binder_carrier,
                } => vec![
                    atom(Label::Kind, "binder"),
                    type_identity(*parameter_carrier),
                    type_identity(*binder_carrier),
                    index_argument(program, IndexIdentityArgument::Subject(*binder), context),
                ],
            };
            compound(CoordinateTag::Const, fields)
        });
        let callable = |symbol| {
            index_argument(
                program,
                IndexIdentityArgument::StaticArgument(&StaticMachineArgument {
                    symbol,
                    ..Default::default()
                }),
                context,
            )
        };
        let mut rows = Vec::with_capacity(closed.rows.len());
        for row in &closed.rows {
            let (owner, requirement) = program
                .trait_machine_signature(row.requirement)
                .ok_or("selected implementation lost a checked requirement declaration")?;
            if owner.symbol != row.declaring_trait {
                return Err("selected implementation requirement belongs to another trait".into());
            }
            let machine = program
                .machine_by_symbol(row.realization_machine)
                .ok_or("selected implementation lost its checked method realization")?;
            if !program
                .machine_states(machine)
                .iter()
                .any(|state| state.symbol == row.realization_state)
            {
                return Err(
                    "selected implementation method and entry name different declarations".into(),
                );
            }
            rows.push(compound(
                CoordinateTag::Declaration,
                [
                    context.name(program, row.declaring_trait, ""),
                    context.qualify_non_binder_name(
                        program,
                        row.requirement,
                        program.trait_requirement_callable_identity_text(owner, requirement),
                    ),
                    callable(row.realization_machine),
                    callable(row.realization_state),
                ],
            ));
        }
        Ok(compound(
            CoordinateTag::Declaration,
            [
                own_arguments,
                trait_application,
                compound(CoordinateTag::Const, constants),
                compound(
                    CoordinateTag::Arguments,
                    closed
                        .machine_arguments
                        .iter()
                        .map(|symbol| callable(*symbol)),
                ),
                compound(CoordinateTag::Declaration, rows),
            ],
        ))
    }

    fn validate_selected_scope(
        program: &TypedTrees,
        declaration: &crate::source_state::trait_definition::Conformance,
        closed: &ClosedConformanceApplication,
        scope: &crate::source_state::trait_definition::AppliedTraitScope<'_>,
        context: &TypeIdentityContext<'_>,
    ) -> Result<(), String> {
        if scope.argument_owner != context.application_owner {
            return Err(
                "selected implementation scope belongs to another supplying declaration".into(),
            );
        }
        let parameters = program.conformance_type_parameters(declaration);
        let references = scope.with_identity_scopes(program, |scopes| {
            let own = scopes
                .first()
                .filter(|own| own.declaration == declaration.symbol)
                .ok_or("selected implementation scope lost its own argument frame")?;
            if own.arguments.len() != parameters.len()
                || closed.arguments.len() != parameters.len()
                || own.lifetimes.len() != declaration.lifetime_parameters.len()
                || closed.lifetime_arguments.len() != declaration.lifetime_parameters.len()
            {
                return Err("selected implementation scope has an incomplete own telescope".into());
            }
            for ((formal, actual), (parameter, supplied)) in own.lifetimes.iter().zip(
                declaration
                    .lifetime_parameters
                    .iter()
                    .zip(&closed.lifetime_arguments),
            ) {
                if formal != parameter.as_str() || actual != supplied {
                    return Err(
                        "selected implementation scope changed an own lifetime argument".into(),
                    );
                }
            }
            let mut references = Vec::with_capacity(parameters.len());
            for (((binder, actual), parameter), supplied) in own
                .arguments
                .iter()
                .zip(parameters)
                .zip(closed.arguments.iter())
            {
                if *binder != parameter.symbol {
                    return Err(
                        "selected implementation scope changed an own parameter declaration".into(),
                    );
                }
                let reference = match actual {
                    IndexIdentityArgument::TypeArgument(reference)
                    | IndexIdentityArgument::TypeReference(reference) => *reference,
                    _ => {
                        return Err(
                            "selected implementation scope lost its prepared type operand".into(),
                        );
                    }
                };
                let actual = program
                    .static_operand_from_type_reference(reference)
                    .map_err(str::to_owned)?;
                if index_argument(
                    program,
                    IndexIdentityArgument::StaticArgument(&actual),
                    context,
                ) != index_argument(
                    program,
                    IndexIdentityArgument::StaticArgument(supplied),
                    context,
                ) {
                    return Err(
                        "selected implementation scope changed an own static argument".into(),
                    );
                }
                references.push(reference);
            }
            Ok::<_, String>(references)
        })?;
        let lifetimes = closed
            .lifetime_arguments
            .iter()
            .map(Identifier::generated)
            .collect::<Vec<_>>();
        let expected =
            crate::source_state::trait_definition::AppliedTraitScope::from_conformance_application(
                program,
                declaration,
                crate::source_state::trait_definition::TraitApplicationArguments {
                    lexical_owner: context.application_owner,
                    enclosing_data_applications: &[],
                    arguments: &references,
                    lifetimes: &lifetimes,
                },
            )
            .ok_or("selected implementation declaration has no matching prepared application")?;
        if !scope.same_application(program, &expected) {
            return Err("selected implementation's target trait arguments differ from its declaration application".into());
        }
        Ok(())
    }
}

use super::constraint_identity::{atom, compound};
use super::coordinates::CoordinateTag;
use super::identity_context::{TypeIdentityContext, TypeIdentityQualification};
use crate::source_state::TypedTrees;
use crate::source_state::callable_applications::MachineInstantiation;
use crate::source_state::data::TypeParameterKind;
use crate::source_state::static_applications::StaticMachineBindingValue;
use application_identity::type_identity::vocabulary::Label;
use application_identity::type_identity::vocabulary::NameForm;
use std::cell::{Cell, RefCell};
use symbols::SymbolHandle;

pub fn portable_machine_selection_identity(
    program: &TypedTrees,
    selected: &crate::source_state::expression::StaticMachineArgument,
    application: crate::source_state::static_applications::StaticMachineApplicationHandle,
    exact_toolchain_sources: &[(source_text::SourceId, [u8; 32])],
) -> Result<(SymbolHandle, Option<String>), String> {
    let projection = PortableMachineApplications::default();
    let invalid = Cell::new(false);
    let context = TypeIdentityContext {
        portable_machine_applications: Some(&projection),
        qualification: TypeIdentityQualification::PackageQualified,
        exact_toolchain_sources,
        missing_exact_nominal_owner: Some(&invalid),
        invalid_application: Some(&invalid),
        encountered_elided_regions: Some(&invalid),
        invalid_index_argument: Some(&invalid),
        ..Default::default()
    };
    let result = projection.selection(program, selected, application, &context)?;
    if let Some(reason) = projection.error.into_inner() {
        return Err(reason);
    }
    if invalid.get() {
        return Err("selected callable lost its exact operand or owner identity".into());
    }
    Ok(result)
}

pub(crate) fn portable_machine_selection_identity_in_context(
    program: &TypedTrees,
    selected: &crate::source_state::expression::StaticMachineArgument,
    application: crate::source_state::static_applications::StaticMachineApplicationHandle,
    context: &TypeIdentityContext<'_>,
) -> Result<(SymbolHandle, Option<String>), String> {
    match context.portable_machine_applications {
        Some(projection) => projection.selection(program, selected, application, context),
        None => portable_machine_selection_identity(
            program,
            selected,
            application,
            context.exact_toolchain_sources,
        ),
    }
}

pub(crate) fn portable_boundary_slot_view_value(
    program: &TypedTrees,
    slot: SymbolHandle,
    parent_trait: SymbolHandle,
    exact_toolchain_sources: &[(source_text::SourceId, [u8; 32])],
) -> Result<application_identity::const_value::CanonicalConstValue, String> {
    let missing_exact_owner = Cell::new(false);
    let result = portable_boundary_slot_view_value_in_context(
        program,
        slot,
        parent_trait,
        &TypeIdentityContext {
            qualification: TypeIdentityQualification::PackageQualified,
            exact_toolchain_sources,
            missing_exact_nominal_owner: Some(&missing_exact_owner),
            ..Default::default()
        },
    )?;
    if missing_exact_owner.get() {
        return Err("boundary-slot view lost its exact operand or owner identity".into());
    }
    Ok(result)
}

pub(crate) fn portable_boundary_slot_view_value_in_context(
    program: &TypedTrees,
    slot: SymbolHandle,
    parent_trait: SymbolHandle,
    context: &TypeIdentityContext<'_>,
) -> Result<application_identity::const_value::CanonicalConstValue, String> {
    let projection = PortableMachineApplications::default();
    let invalid = Cell::new(false);
    let context = TypeIdentityContext {
        portable_machine_applications: Some(&projection),
        invalid_application: context.invalid_application.or(Some(&invalid)),
        encountered_elided_regions: context.encountered_elided_regions.or(Some(&invalid)),
        invalid_index_argument: context.invalid_index_argument.or(Some(&invalid)),
        ..*context
    };
    let result = program
        .canonical_boundary_slot_view_value_in_context(slot, parent_trait, &context)
        .map_err(str::to_owned)?;
    if let Some(reason) = projection.error.into_inner() {
        return Err(reason);
    }
    if invalid.get() {
        return Err("boundary-slot view retained an invalid type or application".into());
    }
    Ok(result)
}

pub(crate) fn portable_operation_record_value_with_records(
    program: &TypedTrees,
    symbol: SymbolHandle,
    exact_toolchain_sources: &[(source_text::SourceId, [u8; 32])],
    operation_records: Option<&OperationRecordTable>,
) -> Result<application_identity::const_value::CanonicalConstValue, String> {
    let missing_exact_owner = Cell::new(false);
    let result = portable_operation_record_value_in_context(
        program,
        symbol,
        &TypeIdentityContext {
            operation_records,
            qualification: TypeIdentityQualification::PackageQualified,
            exact_toolchain_sources,
            missing_exact_nominal_owner: Some(&missing_exact_owner),
            ..Default::default()
        },
    )?;
    if missing_exact_owner.get() {
        return Err("static record lost its exact operand or owner identity".into());
    }
    Ok(result)
}

/// A nested record keeps the enclosing identity's application and lifetime
/// scopes and its policy for exact source owners. A portable record request
/// above explicitly requires those owners; local comparisons do not add
/// that requirement merely by reading a conformance's value.
pub(crate) fn portable_operation_record_value_in_context(
    program: &TypedTrees,
    symbol: SymbolHandle,
    context: &TypeIdentityContext<'_>,
) -> Result<application_identity::const_value::CanonicalConstValue, String> {
    let projection = PortableMachineApplications::default();
    let invalid = Cell::new(false);
    let context = TypeIdentityContext {
        portable_machine_applications: Some(&projection),
        invalid_application: context.invalid_application.or(Some(&invalid)),
        encountered_elided_regions: context.encountered_elided_regions.or(Some(&invalid)),
        invalid_index_argument: context.invalid_index_argument.or(Some(&invalid)),
        ..*context
    };
    let result = projection.record_value(program, symbol, &context)?;
    if let Some(reason) = projection.error.into_inner() {
        return Err(reason);
    }
    if invalid.get() {
        return Err("static record lost its exact operand or owner identity".into());
    }
    Ok(result)
}

pub(crate) fn portable_record_schema_identity_in_context(
    program: &TypedTrees,
    scope: &crate::source_state::trait_definition::AppliedTraitScope<'_>,
    context: &TypeIdentityContext<'_>,
) -> Result<String, String> {
    // The existing schema production, with the current projection kept
    // through every supplying scope instead of starting a fresh query.
    scope.with_identity_scopes(program, |scopes| {
        let mut arguments = Vec::new();
        for parameter in program.trait_type_parameters(scope.declaration) {
            let (reference, outer) = scope
                .parameter_application(parameter.symbol)
                .ok_or("static record schema lost a complete argument")?;
            let supplying = scopes
                .get(..outer)
                .ok_or("static record schema lost its supplying scope")?;
            let argument_context = TypeIdentityContext {
                application_owner: scope.argument_owner,
                application_argument_owner: scope.argument_owner,
                application_scopes: supplying,
                ..*context
            };
            let operand = if program.trait_argument_uses_index_value(&parameter.kind, reference) {
                IndexIdentityArgument::TypeReference(reference)
            } else {
                IndexIdentityArgument::TypeArgument(reference)
            };
            arguments.push(super::substitution::index_argument(
                program,
                operand,
                &argument_context,
            ));
        }
        let lifetime_context = TypeIdentityContext {
            application_owner: scope.argument_owner,
            application_argument_owner: scope.argument_owner,
            application_scopes: scopes,
            ..*context
        };
        Ok::<_, String>(compound(
            CoordinateTag::TraitApplication,
            [
                atom(
                    CoordinateTag::Declaration,
                    &context.name(program, scope.declaration.symbol, ""),
                ),
                compound(CoordinateTag::Arguments, arguments),
                compound(
                    CoordinateTag::Lifetimes,
                    scope
                        .declaration
                        .lifetime_parameters
                        .iter()
                        .map(|parameter| lifetime_context.lifetime(program, parameter.as_str())),
                ),
            ],
        ))
    })
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct OperationRecordKey {
    symbol_index: u32,
    symbol_generation: u32,
    qualification: TypeIdentityQualification,
    requires_exact_owner: bool,
    uses_exact_sources: bool,
}

#[derive(Clone)]
struct RecordedOperationRecord {
    result: Result<application_identity::const_value::CanonicalConstValue, String>,
    error: Option<String>,
    missing_exact_nominal_owner: bool,
    invalid_application: bool,
    encountered_elided_regions: bool,
    invalid_index_argument: bool,
}

const OPERATION_RECORD_INLINE_LIMIT: usize = 16;

#[inline]
fn operation_record_key_hash(key: OperationRecordKey) -> u64 {
    let qualification_tag: u8 = match key.qualification {
        TypeIdentityQualification::Ordinary => 0,
        TypeIdentityQualification::PackageQualified => 1,
    };
    let flags: u8 = qualification_tag
        | (u8::from(key.requires_exact_owner) << 1)
        | (u8::from(key.uses_exact_sources) << 2);
    std::hash::BuildHasher::hash_one(
        &arena::BuildIndexHasher,
        (key.symbol_index, key.symbol_generation, flags),
    )
}

#[derive(Default)]
struct OperationRecordEntries {
    entries: Vec<(OperationRecordKey, RecordedOperationRecord)>,
    slots: Option<Box<[Option<usize>]>>,
}

impl OperationRecordEntries {
    fn find_index(&self, key: OperationRecordKey) -> Option<usize> {
        let Some(slots) = self.slots.as_deref() else {
            return self
                .entries
                .iter()
                .position(|(stored_key, _)| *stored_key == key);
        };
        let slot_mask = slots.len() - 1;
        let mut slot_position = (operation_record_key_hash(key) as usize) & slot_mask;
        loop {
            let entry_index = slots[slot_position]?;
            if self.entries[entry_index].0 == key {
                return Some(entry_index);
            }
            slot_position = (slot_position + 1) & slot_mask;
        }
    }

    fn insert_if_absent(&mut self, key: OperationRecordKey, entry: RecordedOperationRecord) {
        if self.find_index(key).is_some() {
            return;
        }
        let entry_index = self.entries.len();
        self.entries.push((key, entry));
        if self.slots.is_some() {
            if self.entries.len() * 2 > self.slots.as_ref().map_or(0, |slots| slots.len()) {
                self.rehash();
            } else {
                self.place_slot(entry_index);
            }
        } else if self.entries.len() > OPERATION_RECORD_INLINE_LIMIT {
            self.rehash();
        }
    }

    fn rehash(&mut self) {
        let slot_count = (self.entries.len() * 2).next_power_of_two().max(32);
        let mut slots = vec![None; slot_count].into_boxed_slice();
        let slot_mask = slot_count - 1;
        for (entry_index, (stored_key, _)) in self.entries.iter().enumerate() {
            let mut slot_position = (operation_record_key_hash(*stored_key) as usize) & slot_mask;
            while slots[slot_position].is_some() {
                slot_position = (slot_position + 1) & slot_mask;
            }
            slots[slot_position] = Some(entry_index);
        }
        self.slots = Some(slots);
    }

    fn place_slot(&mut self, entry_index: usize) {
        let key_hash = operation_record_key_hash(self.entries[entry_index].0);
        let Some(slots) = self.slots.as_deref_mut() else {
            return;
        };
        let slot_mask = slots.len() - 1;
        let mut slot_position = (key_hash as usize) & slot_mask;
        while slots[slot_position].is_some() {
            slot_position = (slot_position + 1) & slot_mask;
        }
        slots[slot_position] = Some(entry_index);
    }
}

/// Pass-scoped table of closed canonical operation-record values computed
/// against one immutable `TypedTrees`.
///
/// Closed conformances carry no free binders, scopes or lifetimes, so repeated
/// checks over the same `TypedTrees` and toolchain-source list produce the same
/// encoded value and diagnostic flags.
#[derive(Default)]
pub struct OperationRecordTable {
    exact_toolchain_sources: RefCell<Option<Vec<(source_text::SourceId, [u8; 32])>>>,
    entries: RefCell<OperationRecordEntries>,
}

impl OperationRecordTable {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn len(&self) -> usize {
        self.entries.borrow().entries.len()
    }

    pub fn is_empty(&self) -> bool {
        self.entries.borrow().entries.is_empty()
    }

    fn key_for(
        &self,
        symbol: SymbolHandle,
        context: &TypeIdentityContext<'_>,
    ) -> Option<OperationRecordKey> {
        if context.storage_value_indices
            || context.formation_source
            || context.declared_carrier
            || context.erase_constraints
            || !context.application_scopes.is_empty()
            || !context.resolved_lifetimes.is_empty()
            || !context.lifetime_binders.is_empty()
            || !context.active_runtime_call_expressions.is_empty()
            || !context.active_callable_signatures.is_empty()
            || !context.callable_scope_owners.is_empty()
            || context.callable_operand_shape
            || context.structural_callable_identity
            || context.signature_owners.is_some()
            || context.encountered_regions.is_some()
            || context.signature_elision.is_some()
            || context.signature_region_projection.is_some()
            || !context.binders.is_empty()
            || !context.substitutions.is_empty()
            || context.require_owned_substitution_regions
            || context.signature_argument.is_some()
            || !context.substitution_scope_starts.is_empty()
            || !context.active_const_substitutions.is_empty()
            || !context.index_substitutions.is_empty()
            || !context.match_subjects.is_empty()
        {
            return None;
        }
        let uses_exact_sources = if context.exact_toolchain_sources.is_empty() {
            false
        } else {
            let mut stored = self.exact_toolchain_sources.borrow_mut();
            match stored.as_deref() {
                Some(existing) if existing == context.exact_toolchain_sources => true,
                Some(_) => return None,
                None => {
                    *stored = Some(context.exact_toolchain_sources.to_vec());
                    true
                }
            }
        };
        Some(OperationRecordKey {
            symbol_index: symbol.arena_index(),
            symbol_generation: symbol.generation(),
            qualification: context.qualification,
            requires_exact_owner: context.missing_exact_nominal_owner.is_some(),
            uses_exact_sources,
        })
    }

    fn lookup(&self, key: OperationRecordKey) -> Option<RecordedOperationRecord> {
        let table = self.entries.borrow();
        let entry_index = table.find_index(key)?;
        Some(table.entries[entry_index].1.clone())
    }

    fn record(&self, key: OperationRecordKey, entry: RecordedOperationRecord) {
        self.entries.borrow_mut().insert_if_absent(key, entry);
    }
}

#[derive(Default)]
pub(crate) struct PortableMachineApplications {
    active: RefCell<Vec<SymbolHandle>>,
    error: RefCell<Option<String>>,
}

impl PortableMachineApplications {
    pub(crate) fn record_value(
        &self,
        program: &TypedTrees,
        symbol: SymbolHandle,
        context: &TypeIdentityContext<'_>,
    ) -> Result<application_identity::const_value::CanonicalConstValue, String> {
        if self.active.borrow().contains(&symbol) {
            return Err("static record has a cyclic selected argument identity".into());
        }
        let shared = context
            .operation_records
            .and_then(|table| table.key_for(symbol, context).map(|key| (table, key)));
        if let Some((table, key)) = shared
            && let Some(entry) = table.lookup(key)
        {
            if entry.missing_exact_nominal_owner
                && let Some(flag) = context.missing_exact_nominal_owner
            {
                flag.set(true);
            }
            if entry.invalid_application
                && let Some(flag) = context.invalid_application
            {
                flag.set(true);
            }
            if entry.encountered_elided_regions
                && let Some(flag) = context.encountered_elided_regions
            {
                flag.set(true);
            }
            if entry.invalid_index_argument
                && let Some(flag) = context.invalid_index_argument
            {
                flag.set(true);
            }
            if let Some(reason) = entry.error {
                self.error.borrow_mut().get_or_insert(reason);
            }
            return entry.result;
        }
        let active_was_empty = self.active.borrow().is_empty();
        let had_error = self.error.borrow().is_some();
        self.active.borrow_mut().push(symbol);
        if let Some((table, key)) = shared {
            let local_missing = Cell::new(false);
            let local_invalid_application = Cell::new(false);
            let local_elided_regions = Cell::new(false);
            let local_invalid_index = Cell::new(false);
            let local_context = TypeIdentityContext {
                missing_exact_nominal_owner: context
                    .missing_exact_nominal_owner
                    .map(|_| &local_missing),
                invalid_application: context
                    .invalid_application
                    .map(|_| &local_invalid_application),
                encountered_elided_regions: context
                    .encountered_elided_regions
                    .map(|_| &local_elided_regions),
                invalid_index_argument: context
                    .invalid_index_argument
                    .map(|_| &local_invalid_index),
                ..*context
            };
            let result = program
                .canonical_operation_record_value_in_context(symbol, &local_context)
                .map_err(str::to_owned);
            self.active.borrow_mut().pop();
            if local_missing.get()
                && let Some(flag) = context.missing_exact_nominal_owner
            {
                flag.set(true);
            }
            if local_invalid_application.get()
                && let Some(flag) = context.invalid_application
            {
                flag.set(true);
            }
            if local_elided_regions.get()
                && let Some(flag) = context.encountered_elided_regions
            {
                flag.set(true);
            }
            if local_invalid_index.get()
                && let Some(flag) = context.invalid_index_argument
            {
                flag.set(true);
            }
            if let Err(reason) = &result {
                self.error
                    .borrow_mut()
                    .get_or_insert_with(|| reason.clone());
            }
            // Only store results that cannot depend on an outer cycle or prior
            // error in this projection.
            if !had_error && (result.is_ok() || active_was_empty) {
                table.record(
                    key,
                    RecordedOperationRecord {
                        result: result.clone(),
                        error: self.error.borrow().clone(),
                        missing_exact_nominal_owner: local_missing.get(),
                        invalid_application: local_invalid_application.get(),
                        encountered_elided_regions: local_elided_regions.get(),
                        invalid_index_argument: local_invalid_index.get(),
                    },
                );
            }
            result
        } else {
            let result = program
                .canonical_operation_record_value_in_context(symbol, context)
                .map_err(str::to_owned);
            self.active.borrow_mut().pop();
            if let Err(reason) = &result {
                self.error
                    .borrow_mut()
                    .get_or_insert_with(|| reason.clone());
            }
            result
        }
    }

    fn selection(
        &self,
        program: &TypedTrees,
        selected: &crate::source_state::expression::StaticMachineArgument,
        supplied: crate::source_state::static_applications::StaticMachineApplicationHandle,
        context: &TypeIdentityContext<'_>,
    ) -> Result<(SymbolHandle, Option<String>), String> {
        if !program.symbols.symbols().nodes().is_valid(selected.symbol)
            || selected.const_literal.is_some()
            || selected.evidence_projection.is_some()
        {
            return Err("selected callable has no exact declaration operand".into());
        }
        let machine = program
            .machine_by_symbol(selected.symbol)
            .or_else(|| program.machine_holding_state(selected.symbol))
            .ok_or("selected callable has no machine declaration")?;
        if selected.symbol != machine.symbol
            && !program
                .machine_states(machine)
                .first()
                .is_some_and(|entry| entry.symbol == selected.symbol)
        {
            return Err("selected callable has no exact initial entry".into());
        }
        let receipt = program
            .machine_instantiation(machine.symbol)
            .map_err(|reason| reason.to_string())?;
        let declaration = receipt.map_or(machine.symbol, |receipt| receipt.template());
        let receipt_binding_declaration = match receipt {
            Some(MachineInstantiation::Specialization(receipt)) => program
                .specialization_binding_declaration(receipt)
                .map_err(str::to_owned)?,
            _ => declaration,
        };
        let identity = self.identity(program, selected.symbol, context)?;
        let retained = if supplied.is_valid() {
            if !program
                .expression_table
                .static_machine_application_is_valid(supplied)
            {
                return Err("selected callable has a stale source application".into());
            }
            Some(program.static_machine_application(supplied))
        } else {
            None
        };
        if let Some(source) = retained {
            if !program
                .symbols
                .symbols()
                .nodes()
                .is_valid(source.lexical_owner)
            {
                return Err(
                    "selected callable source application has no actual supplying owner".into(),
                );
            }
            let registered = source.registration_operation;
            let original = program
                .machine_by_symbol(declaration)
                .ok_or("selected callable lost its original declaration")?;
            let retained_enclosing_application = matches!(receipt,
                Some(MachineInstantiation::Specialization(receipt))
                    if supplied == receipt.binding_application
                        && source.binding_declaration == receipt_binding_declaration);
            if !retained_enclosing_application
                && registered != selected.symbol
                && registered != machine.symbol
                && registered != declaration
                && !program
                    .machine_states(original)
                    .first()
                    .is_some_and(|entry| entry.symbol == registered)
            {
                return Err("selected callable source application names another operation".into());
            }
        }
        let explicit = selected.application.as_deref();
        if explicit.is_some_and(|source| source.member.is_valid()) {
            return Err("selected callable retains an unresolved member application".into());
        }
        if let Some(MachineInstantiation::Capture(_, capture)) = receipt {
            // The complete capture account is normalized by identity().
            // A distinct own application requires its actual specialization
            // receipt rather than reinterpreting the implementation tuple.
            let empty_explicit = explicit.is_none_or(|source| {
                source.arguments.is_empty() && source.lifetime_arguments.is_empty()
            });
            let empty_retained = retained.is_none_or(|source| {
                (source.binding_declaration == machine.symbol
                    || source.binding_declaration == capture.template)
                    && program
                        .static_machine_application_bindings(supplied)
                        .is_empty()
                    && program
                        .static_machine_application_lifetimes(supplied)
                        .is_empty()
            });
            if !empty_explicit || !empty_retained {
                return Err("captured callable needs its exact own specialization account".into());
            }
            return Ok((declaration, identity));
        }
        let template = program
            .machine_by_symbol(declaration)
            .ok_or("selected callable lost its original declaration")?;
        let (parameters, checked_conformances, checked_declarations) = match receipt {
            Some(MachineInstantiation::Specialization(receipt)) => (
                program
                    .data_type_parameters
                    .span(receipt.template_parameters)
                    .ok_or("selected callable lost its original parameters")?
                    .iter()
                    .collect::<Vec<_>>(),
                receipt.conformance_applications.as_slice(),
                receipt.conformance_arguments.as_slice(),
            ),
            _ => (
                program
                    .machine_type_parameters(template)
                    .iter()
                    .collect::<Vec<_>>(),
                &[][..],
                &[][..],
            ),
        };
        let receipt_application = match receipt {
            Some(MachineInstantiation::Specialization(receipt)) => {
                Some(receipt.binding_application)
            }
            _ => None,
        };
        // An empty frame of an already selected executable adds no tuple.
        let empty_selected_frame = retained.is_some_and(|source| {
            source.binding_declaration == machine.symbol
                && machine.symbol != declaration
                && program
                    .static_machine_application_bindings(supplied)
                    .is_empty()
                && program
                    .static_machine_application_lifetimes(supplied)
                    .is_empty()
        });
        let source_application = if retained.is_some() && !empty_selected_frame {
            Some(supplied)
        } else {
            receipt_application
        };
        let binding_declaration =
            if source_application == receipt_application && receipt_application.is_some() {
                receipt_binding_declaration
            } else {
                declaration
            };
        if let Some(source) = retained
            && source.binding_declaration != binding_declaration
            && !empty_selected_frame
        {
            return Err("selected callable source bindings name another declaration".into());
        }
        let binding_owner = program
            .machine_by_symbol(binding_declaration)
            .ok_or("selected callable lost its exact binding declaration")?;
        if let Some(source) = explicit {
            if source.arguments.len() != parameters.len()
                || source.lifetime_arguments.len() != binding_owner.lifetime_parameters.len()
            {
                return Err("selected callable explicit tuple is incomplete".into());
            }
            let source_application = source_application
                .ok_or("explicit callable tuple has no retained binding account")?;
            let row = program.static_machine_application(source_application);
            let argument_context = TypeIdentityContext {
                application_owner: row.lexical_owner,
                application_argument_owner: row.lexical_owner,
                ..*context
            };
            let bindings = program.static_machine_application_bindings(source_application);
            for (parameter, argument) in parameters.iter().zip(source.arguments.iter()) {
                let mut matches = bindings
                    .iter()
                    .filter(|binding| binding.parameter == parameter.symbol);
                let binding = matches
                    .next()
                    .ok_or("explicit callable tuple lost a parameter binding")?;
                if matches.next().is_some() {
                    return Err("explicit callable tuple repeats a parameter binding".into());
                }
                let (_, operand) = static_binding_operand(&parameter.kind, &binding.value)?;
                if super::substitution::index_argument(program, operand, &argument_context)
                    != super::substitution::index_argument(
                        program,
                        IndexIdentityArgument::StaticArgument(argument),
                        &argument_context,
                    )
                {
                    return Err(
                        "explicit callable tuple differs from its retained binding account".into(),
                    );
                }
            }
            let lifetimes = program
                .static_application_lifetimes_for_declaration(
                    source_application,
                    binding_declaration,
                )
                .map_err(str::to_owned)?;
            for (parameter, actual) in binding_owner
                .lifetime_parameters
                .iter()
                .zip(source.lifetime_arguments.iter())
            {
                let binding = lifetimes
                    .iter()
                    .find(|binding| &binding.parameter == parameter)
                    .ok_or("explicit callable tuple lost a lifetime binding")?;
                if argument_context.lifetime(program, actual.as_str())
                    != argument_context.lifetime(program, binding.argument.as_str())
                {
                    return Err("explicit callable lifetime tuple differs from its retained binding account".into());
                }
            }
        }
        let Some(source_application) = source_application else {
            if explicit.is_some() {
                return Err("selected callable lost its explicit binding account".into());
            }
            return Ok((declaration, identity));
        };
        let source = program.static_machine_application(source_application);
        if parameters.is_empty() && binding_owner.lifetime_parameters.is_empty() {
            if !program
                .static_machine_application_bindings(source_application)
                .is_empty()
                || !program
                    .static_machine_application_lifetimes(source_application)
                    .is_empty()
            {
                return Err("monomorphic callable retains unexpected static bindings".into());
            }
            return Ok((declaration, identity));
        }
        if !source.lexical_owner.is_valid() {
            return Err("selected callable lost its actual supplying scope".into());
        }
        let supplied_identity = self.bound_application(
            program,
            machine.symbol,
            declaration,
            &parameters,
            source_application,
            binding_declaration,
            checked_conformances,
            checked_declarations,
            context,
        )?;
        if identity
            .as_ref()
            .is_some_and(|identity| identity != &supplied_identity)
        {
            return Err("selected callable source tuple differs from its generated receipt".into());
        }
        Ok((declaration, Some(supplied_identity)))
    }

    pub(crate) fn nominal_name(
        &self,
        program: &TypedTrees,
        symbol: SymbolHandle,
        context: &TypeIdentityContext<'_>,
    ) -> Option<String> {
        match self.identity(program, symbol, context) {
            Ok(identity) => identity,
            Err(reason) => {
                self.error
                    .borrow_mut()
                    .get_or_insert_with(|| reason.clone());
                Some(atom(NameForm::InvalidDerivedOrigin, &reason))
            }
        }
    }

    fn identity(
        &self,
        program: &TypedTrees,
        symbol: SymbolHandle,
        context: &TypeIdentityContext<'_>,
    ) -> Result<Option<String>, String> {
        let Some(machine) = program
            .machine_by_symbol(symbol)
            .or_else(|| program.machine_holding_state(symbol))
        else {
            return Ok(None);
        };
        let Some(receipt) = program
            .machine_instantiation(machine.symbol)
            .map_err(|reason| format!("callable `{}`: {reason}", machine.name))?
        else {
            return Ok(None);
        };
        if self.active.borrow().contains(&machine.symbol) {
            return Err("specialized callable has a cyclic static argument identity".into());
        }
        self.active.borrow_mut().push(machine.symbol);
        let result = match receipt {
            MachineInstantiation::Specialization(specialization) => {
                self.application(program, specialization, context)
            }
            MachineInstantiation::Capture(selection, capture) => {
                self.capture(program, selection, capture, context)
            }
        };
        self.active.borrow_mut().pop();
        let identity = result.map_err(|reason| format!("callable `{}`: {reason}", machine.name))?;
        if symbol == machine.symbol {
            return Ok(Some(identity));
        }
        let states = program.machine_states(machine);
        if states.first().is_some_and(|entry| entry.symbol == symbol) {
            Ok(Some(identity))
        } else {
            let original = program
                .machine_by_symbol(receipt.template())
                .ok_or("specialized callable lost its original nested declaration owner")?;
            let mut matches = program.machine_states(original).iter().filter(|state| {
                program.instantiated_machine_state_matches(
                    machine.symbol,
                    receipt.template(),
                    state.symbol,
                    symbol,
                )
            });
            let declaration = matches
                .next()
                .ok_or("specialized nested callable does not rejoin its original declaration")?;
            if matches.next().is_some() {
                return Err(
                    "specialized nested callable has ambiguous original declarations".into(),
                );
            }
            Ok(Some(compound(
                CoordinateTag::NestedMachine,
                [
                    identity,
                    atom(CoordinateTag::Name, declaration.name.as_str()),
                ],
            )))
        }
    }

    fn origin(
        &self,
        program: &TypedTrees,
        instance: SymbolHandle,
        template: SymbolHandle,
        normalized_template_identity: &str,
        context: &TypeIdentityContext<'_>,
    ) -> Result<String, String> {
        if instance != template
            && let Some(origin) = self.identity(program, template, context)?
        {
            return Ok(origin);
        }
        if normalized_template_identity.is_empty() {
            return Err("callable application lost its original overload identity".into());
        }
        let declaration_context = TypeIdentityContext {
            portable_machine_applications: None,
            ..*context
        };
        Ok(compound(
            CoordinateTag::NamedCallable,
            [
                declaration_context.name(program, template, ""),
                atom(CoordinateTag::Template, normalized_template_identity),
            ],
        ))
    }

    fn application(
        &self,
        program: &TypedTrees,
        receipt: &crate::source_state::MachineSpecialization,
        context: &TypeIdentityContext<'_>,
    ) -> Result<String, String> {
        let parameters = program
            .data_type_parameters
            .span(receipt.template_parameters)
            .ok_or("specialized callable lost its original static parameters")?
            .iter()
            .collect::<Vec<_>>();
        self.bound_application(
            program,
            receipt.instance,
            receipt.template,
            &parameters,
            receipt.binding_application,
            program
                .specialization_binding_declaration(receipt)
                .map_err(str::to_owned)?,
            &receipt.conformance_applications,
            &receipt.conformance_arguments,
            context,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn bound_application(
        &self,
        program: &TypedTrees,
        instance: SymbolHandle,
        template_symbol: SymbolHandle,
        parameters: &[&crate::source_state::data::TypeParameter],
        binding_application: crate::source_state::static_applications::StaticMachineApplicationHandle,
        binding_declaration: SymbolHandle,
        conformance_applications: &[crate::source_state::ClosedConformanceApplication],
        conformance_arguments: &[SymbolHandle],
        context: &TypeIdentityContext<'_>,
    ) -> Result<String, String> {
        if !binding_application.is_valid() {
            return Err(
                "specialized callable lost its original declaration or binding application".into(),
            );
        }
        let application = program.static_machine_application(binding_application);
        if application.binding_declaration != binding_declaration {
            return Err("specialized callable bindings belong to another declaration".into());
        }
        let binding_owner = program
            .machine_by_symbol(binding_declaration)
            .ok_or("specialized callable lost its actual binding declaration")?;
        let template = program
            .machine_by_symbol(template_symbol)
            .ok_or("specialized callable lost its original machine declaration")?;
        let template_identity = program
            .machine_callable_identity_text(template)
            .ok_or("specialized callable lost its original overload identity")?;
        let bindings = program.static_machine_application_bindings(binding_application);
        if parameters.len() != bindings.len() {
            return Err("specialized callable has an incomplete static argument list".into());
        }
        let declaration = self.origin(
            program,
            instance,
            template_symbol,
            &template_identity,
            context,
        )?;
        let argument_context = TypeIdentityContext {
            application_owner: application.lexical_owner,
            application_argument_owner: application.lexical_owner,
            ..*context
        };
        let mut arguments = Vec::with_capacity(parameters.len());
        let mut conformances = conformance_applications.iter();
        let mut conformance_declarations = conformance_arguments.iter();
        for &parameter in parameters {
            let mut matches = bindings
                .iter()
                .filter(|binding| binding.parameter == parameter.symbol);
            let binding = matches
                .next()
                .ok_or("specialized callable is missing an original parameter binding")?;
            if matches.next().is_some() {
                return Err("specialized callable repeats an original parameter binding".into());
            }
            let (kind, operand) = static_binding_operand(&parameter.kind, &binding.value)?;
            let mut fields = vec![atom(Label::Kind, kind)];
            if let StaticMachineBindingValue::Conformance(argument) = &binding.value {
                let closed = conformances
                    .next()
                    .ok_or("specialized callable lost a checked conformance application")?;
                if conformance_declarations.next() != Some(&closed.declaration) {
                    return Err(
                        "specialized callable has inconsistent checked conformance selection"
                            .into(),
                    );
                }
                fields.push(conformances::project(
                    program,
                    closed,
                    argument,
                    &argument_context,
                )?);
            } else {
                fields.push(super::substitution::index_argument(
                    program,
                    operand,
                    &argument_context,
                ));
            }
            arguments.push(compound(CoordinateTag::Parameter, fields));
        }
        if conformances.next().is_some() || conformance_declarations.next().is_some() {
            return Err(
                "specialized callable retains a conformance without an original parameter".into(),
            );
        }
        let bindings = program
            .static_application_lifetimes_for_declaration(binding_application, binding_declaration)
            .map_err(str::to_owned)?;
        if bindings.len() != binding_owner.lifetime_parameters.len() {
            return Err("specialized callable has an incomplete lifetime argument list".into());
        }
        let mut lifetimes = Vec::with_capacity(bindings.len());
        for parameter in &binding_owner.lifetime_parameters {
            let binding = bindings
                .iter()
                .find(|binding| &binding.parameter == parameter)
                .ok_or("specialized callable lost an original lifetime argument")?;
            lifetimes.push(argument_context.lifetime(program, binding.argument.as_str()));
        }
        Ok(compound(
            CoordinateTag::SpecializedCallable,
            [
                declaration,
                compound(CoordinateTag::Arguments, arguments),
                compound(CoordinateTag::Lifetimes, lifetimes),
            ],
        ))
    }
}

pub(super) fn static_binding_operand<'a>(
    kind: &TypeParameterKind,
    value: &'a StaticMachineBindingValue,
) -> Result<(&'static str, IndexIdentityArgument<'a>), String> {
    Ok(match (kind, value) {
        (TypeParameterKind::Type, StaticMachineBindingValue::Type(reference)) => {
            ("type", IndexIdentityArgument::TypeArgument(*reference))
        }
        (TypeParameterKind::Const { .. }, StaticMachineBindingValue::Const(reference)) => {
            ("const", IndexIdentityArgument::TypeReference(*reference))
        }
        (TypeParameterKind::Value { .. }, StaticMachineBindingValue::Const(reference)) => {
            ("value", IndexIdentityArgument::TypeReference(*reference))
        }
        (
            TypeParameterKind::Value { .. },
            StaticMachineBindingValue::RuntimeValue {
                type_reference,
                subject,
                expression,
            },
        ) if !subject.is_valid() && !expression.is_valid() => (
            "runtime-carrier",
            IndexIdentityArgument::TypeArgument(*type_reference),
        ),
        (TypeParameterKind::Machine { .. }, StaticMachineBindingValue::Machine(argument)) => {
            ("machine", IndexIdentityArgument::StaticArgument(argument))
        }
        (TypeParameterKind::Implementation, StaticMachineBindingValue::Conformance(argument)) => (
            "conformance",
            IndexIdentityArgument::StaticArgument(argument),
        ),
        _ => {
            return Err(
                "specialized callable argument differs from its original parameter kind".into(),
            );
        }
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn operation_record_table_rehashes_and_preserves_first_entry() {
        let table = OperationRecordTable::new();
        for step in (1u32..=36).rev() {
            let key = OperationRecordKey {
                symbol_index: step,
                symbol_generation: 1,
                qualification: if step % 2 == 0 {
                    TypeIdentityQualification::Ordinary
                } else {
                    TypeIdentityQualification::PackageQualified
                },
                requires_exact_owner: step % 3 == 0,
                uses_exact_sources: step % 5 == 0,
            };
            let first = RecordedOperationRecord {
                result: Err(format!("first-{step}")),
                error: None,
                missing_exact_nominal_owner: false,
                invalid_application: false,
                encountered_elided_regions: false,
                invalid_index_argument: false,
            };
            let duplicate = RecordedOperationRecord {
                result: Err(format!("second-{step}")),
                error: None,
                missing_exact_nominal_owner: true,
                invalid_application: false,
                encountered_elided_regions: false,
                invalid_index_argument: false,
            };
            table.record(key, first);
            table.record(key, duplicate);
        }
        assert!(table.entries.borrow().slots.is_some());
        assert_eq!(table.len(), 36);
        for step in 1u32..=36 {
            let key = OperationRecordKey {
                symbol_index: step,
                symbol_generation: 1,
                qualification: if step % 2 == 0 {
                    TypeIdentityQualification::Ordinary
                } else {
                    TypeIdentityQualification::PackageQualified
                },
                requires_exact_owner: step % 3 == 0,
                uses_exact_sources: step % 5 == 0,
            };
            let hit = table.lookup(key).unwrap();
            assert_eq!(hit.result.unwrap_err(), format!("first-{step}"));
        }
    }
}
