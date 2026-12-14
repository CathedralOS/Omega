//! Binds a static argument tuple to its declared parameters. Source calls and
//! Build operands share the same typed identities and requirement headers.
use crate::data::TypeParameterKind;
use crate::expression::{ExpressionNode, StaticMachineArgument};
use crate::static_applications::{
    StaticMachineApplicationHandle, StaticMachineBinding, StaticMachineBindingValue,
};
use crate::types::{TypeReferenceHandle, TypeReferenceNode};
use crate::{TypedTrees, data_applications};
use std::borrow::Cow;
use symbols::{SymbolHandle, SymbolKind};

mod nominal_callback;
mod requirement;
use nominal_callback::require_nominal_selection;
pub use requirement::{prepare_requirement_application, prepare_requirement_in_scope};

/// Why an application could not be specialized.
#[derive(Debug)]
pub enum Stop {
    /// Unsupported request, with the check that stopped it. Owned helper errors
    /// must survive until the caller reports them.
    Unserved(Cow<'static, str>),
    /// Invalid application in the source program.
    Rejected(String),
    /// Internal invariant failure in a typed operation.
    Defect(&'static str),
}

pub type Served<T> = Result<T, Stop>;

pub fn unserved(reason: impl Into<Cow<'static, str>>) -> Stop {
    Stop::Unserved(reason.into())
}

/// Key identity for one static argument. Two applications of the same machine
/// match when every parameter binds the same declaration or value.
#[derive(Clone, PartialEq, Eq)]
pub enum Identity {
    Type(crate::source_state::type_identity::TypeIdentityId),
    /// Named declaration: type, implementation, callable, or enclosing parameter.
    Declaration(SymbolHandle),
    /// Static callable bound to a named requirement, `(machine satisfies Trait<Args>::member)`.
    /// Keyed by the machine and its trait route (conformances.md, Decision 6).
    BoundCallable {
        machine: SymbolHandle,
        requirement: SymbolHandle,
        trait_arguments: Vec<crate::source_state::type_identity::TypeIdentityId>,
    },
    /// Closed scalar value by canonical spelling; the parameter fixes its type.
    Scalar(String),
    /// Structural static value keyed by its canonical encoding.
    Value(String),
    /// Runtime value passed to a non-`const` value parameter (`Count: u32`).
    /// Keyed only by the parameter's normalized type so all runtime calls share
    /// one generated body (generics.md, "Value binders and const requirements").
    RuntimeValue(crate::source_state::type_identity::TypeIdentityId),
}

/// Sort order for indexing applications by template and operands; matches
/// equality by comparing variant rank then payload.
impl Ord for Identity {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        match (self, other) {
            (Self::Type(left), Self::Type(right)) => left.cmp(right),
            (Self::Declaration(left), Self::Declaration(right)) => {
                (left.arena_index(), left.generation())
                    .cmp(&(right.arena_index(), right.generation()))
            }
            (
                Self::BoundCallable {
                    machine: lm,
                    requirement: lr,
                    trait_arguments: la,
                },
                Self::BoundCallable {
                    machine: rm,
                    requirement: rr,
                    trait_arguments: ra,
                },
            ) => (
                (lm.arena_index(), lm.generation()),
                (lr.arena_index(), lr.generation()),
                la,
            )
                .cmp(&(
                    (rm.arena_index(), rm.generation()),
                    (rr.arena_index(), rr.generation()),
                    ra,
                )),
            (Self::Scalar(left), Self::Scalar(right)) | (Self::Value(left), Self::Value(right)) => {
                left.cmp(right)
            }
            (Self::RuntimeValue(left), Self::RuntimeValue(right)) => left.cmp(right),
            _ => self.rank().cmp(&other.rank()),
        }
    }
}

impl PartialOrd for Identity {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Identity {
    fn rank(&self) -> u8 {
        match self {
            Self::Type(_) => 0,
            Self::Declaration(_) => 1,
            Self::BoundCallable { .. } => 2,
            Self::Scalar(_) => 3,
            Self::Value(_) => 4,
            Self::RuntimeValue(_) => 5,
        }
    }
}

/// One static argument bound to its parameter. Unsupported parameter kinds
/// return `Stop::Unserved`.
pub struct Operand {
    pub parameter: SymbolHandle,
    /// Key used to deduplicate applications and substitute for the parameter.
    pub identity: Identity,
    /// Original argument expression, forwarded when a copied body passes it on.
    pub argument: StaticMachineArgument,
    pub value: StaticMachineBindingValue,
    /// Checked constant value substituted for this parameter in copied expressions.
    pub closed_value: Option<Value>,
}

impl Operand {
    pub fn read(
        program: &mut TypedTrees,
        binder: &crate::source_state::data::TypeParameter,
        argument: &StaticMachineArgument,
        supplying_owner: SymbolHandle,
    ) -> Served<Self> {
        Self::read_after(program, binder, argument, supplying_owner, &[])
    }

    /// Like [`Operand::read`], using operands already bound for earlier parameters.
    /// Needed for implementation bounds like `E satisfies EqualImpliesIdentity<T>`.
    pub fn read_after(
        program: &mut TypedTrees,
        binder: &crate::source_state::data::TypeParameter,
        argument: &StaticMachineArgument,
        supplying_owner: SymbolHandle,
        earlier: &[Operand],
    ) -> Served<Self> {
        Self::read_after_with_lifetimes(program, binder, argument, supplying_owner, earlier, &[])
    }

    /// Like [`Operand::read_after`], with explicit invocation lifetime bindings from
    /// the enclosing static application.
    pub fn read_after_with_lifetimes(
        program: &mut TypedTrees,
        binder: &crate::source_state::data::TypeParameter,
        argument: &StaticMachineArgument,
        supplying_owner: SymbolHandle,
        earlier: &[Operand],
        explicit_lifetimes: &[crate::source_state::static_applications::StaticMachineLifetimeBinding],
    ) -> Served<Self> {
        use crate::source_state::data::TypeParameterKind;
        let parameter = binder.symbol;
        let kind = &binder.kind;
        if !matches!(kind, TypeParameterKind::Type)
            && binder.bounds != crate::source_state::data::DataProperties::default()
        {
            return Err(unserved(
                "a non-type binder carries a property bound no application judges",
            ));
        }
        let mut closed_value = None;
        let mut normalized_argument: Option<StaticMachineArgument> = None;
        let (identity, value) = match kind {
            TypeParameterKind::Type => {
                let reference = named_type(program, argument, supplying_owner)?;
                type_argument_meets_bounds(program, binder, reference)?;
                let identity = if matches!(
                    program.type_reference_table.type_reference(reference),
                    TypeReferenceNode::Named { symbol, .. } if *symbol == argument.symbol
                ) && argument.symbol.is_valid()
                    && program.symbols.get(argument.symbol).kind == SymbolKind::TypeParameter
                {
                    Identity::Declaration(argument.symbol)
                } else {
                    Identity::Type(program.normalized_type_identity(reference))
                };
                (identity, StaticMachineBindingValue::Type(reference))
            }
            TypeParameterKind::Implementation => (
                Identity::Declaration(named_implementation(program, parameter, argument, earlier)?),
                StaticMachineBindingValue::Conformance(argument.clone()),
            ),
            TypeParameterKind::Const { type_reference }
                if program
                    .static_record_schema(*type_reference, program.symbols.get(parameter).parent)
                    .is_some() =>
            {
                let reference = program
                    .static_operand_type_reference(argument)
                    .map_err(unserved)?;
                let selected = named_static_record(
                    program,
                    parameter,
                    *type_reference,
                    argument,
                    reference,
                    supplying_owner,
                    earlier,
                    explicit_lifetimes,
                )?;
                let identity = match selected {
                    StaticRecordSelection::Parameter(parameter) => Identity::Declaration(parameter),
                    StaticRecordSelection::AppliedImplementation => {
                        Identity::Type(program.normalized_type_identity(reference))
                    }
                    StaticRecordSelection::Target(target) => {
                        let sources =
                            program.symbols.toolchain_source_identities().map_err(|_| {
                                unserved("a static record lost its exact source registry")
                            })?;
                        let value = program
                            .invocation_static_record_target_value(target, sources)
                            .map_err(unserved)?;
                        Identity::Value(value.index_identity().ok_or(unserved(
                            "a static record lost its canonical value identity",
                        ))?)
                    }
                };
                (identity, StaticMachineBindingValue::Const(reference))
            }
            // A `const` `|reflect|::CallableInfo` or `[|reflect|::CallableInfo; N]` parameter
            // takes reflection descriptions evaluated in the caller's scope
            // (access.md, `IssuedBy` / `IssuedByAny`).
            TypeParameterKind::Const { type_reference }
                if is_callable_info_type(program, *type_reference)
                    || callable_info_array_length(program, *type_reference, earlier).is_some() =>
            {
                let (identity, reference, value) = read_callable_info_operand(
                    program,
                    parameter,
                    *type_reference,
                    argument,
                    supplying_owner,
                    earlier,
                )?;
                closed_value = value;
                (identity, StaticMachineBindingValue::Const(reference))
            }
            // Value parameters also accept static arguments to select a specialization
            // (generics.md, "Value binders and const requirements"). Resolve the type
            // under earlier operands (`<T, const N: T>` or `<const M: u8, const N: u8 in At<M>>`)
            // before checking for a closed aggregate or scalar.
            TypeParameterKind::Const { type_reference }
            | TypeParameterKind::Value { type_reference } => {
                let resolved_type = if earlier.is_empty() {
                    *type_reference
                } else {
                    let bindings = Self::operand_type_bindings(program, earlier)?;
                    if bindings.is_empty() {
                        *type_reference
                    } else {
                        let owner = program.symbols.get(parameter).parent;
                        program
                            .substitute_type_parameters(*type_reference, owner, &bindings)
                            .map_err(unserved)?
                    }
                };
                let applied_array = resolved_type != *type_reference
                    && matches!(
                        program.type_reference_node(resolved_type),
                        TypeReferenceNode::FixedArray { .. }
                    );
                // Check the shape even when the elements still name inputs of
                // the caller. Otherwise a short array falls through to scalar binding.
                let applied_literal = if applied_array
                    && program.contains_type_reference(argument.type_reference)
                    && let TypeReferenceNode::ConstExpression(expression) =
                        *program.type_reference_node(argument.type_reference)
                    && program.expression_table.expression_is_valid(expression)
                    && let ExpressionNode::ArrayLiteral(elements) =
                        program.expression_table.expression(expression)
                    && let Some(expected) = program.closed_fixed_array_length(resolved_type)
                {
                    let supplied = program.expression_table.expression_handles(*elements).len();
                    if supplied != expected {
                        return Err(Stop::Rejected(format!(
                            "static argument for `{}` supplies {supplied} elements, but the declared length is {expected}",
                            program.symbols.name(parameter),
                        )));
                    }
                    Some(expression)
                } else {
                    None
                };
                if program.is_closed_aggregate_operand(resolved_type, argument) {
                    let value = program
                        .canonical_aggregate_argument(resolved_type, argument)
                        .map_err(unserved)?;
                    let identity = value.index_identity().ok_or(unserved(
                        "a static aggregate lost its canonical value identity",
                    ))?;
                    let aggregate = Value::Aggregate {
                        carrier: resolved_type,
                        value,
                    };
                    // Later stages recover the checked declaration from this binding; the canonical
                    // identity deduplicates equal specializations.
                    let reference = if argument.symbol.is_valid() {
                        let name = crate::name::Identifier::generated(
                            program.symbols.name(argument.symbol),
                        );
                        program
                            .type_reference_table
                            .insert(TypeReferenceNode::Named {
                                symbol: argument.symbol,
                                name,
                            })
                    } else if applied_literal.is_some_and(|expression| {
                        // Evaluation already materialized this array in the caller.
                        // Rebuilding it drops its source and requests evaluation again
                        // when the applied extent settles.
                        let actual = program
                            .expression_table
                            .constructed_value_type_reference(expression);
                        program
                            .expression_table
                            .materialization_source(expression)
                            .is_valid()
                            && program.contains_type_reference(actual)
                            && program.same_formed_member_type(resolved_type, actual, &[])
                    }) {
                        argument.type_reference
                    } else if let Ok(expression) = aggregate.insert_expression(program) {
                        if applied_array {
                            program
                                .expression_table
                                .set_constructed_value_type_reference(expression, resolved_type);
                        }
                        program
                            .type_reference_table
                            .insert(TypeReferenceNode::ConstExpression(expression))
                    } else {
                        argument.type_reference
                    };
                    closed_value = Some(aggregate);
                    (
                        Identity::Value(identity),
                        StaticMachineBindingValue::Const(reference),
                    )
                } else if let Some((subject, expression)) =
                    runtime_value_argument(program, argument)
                {
                    if matches!(kind, TypeParameterKind::Const { .. }) {
                        let value = if subject.is_valid() {
                            format!("`{}`", program.symbols.name(subject))
                        } else {
                            "the supplied expression".to_owned()
                        };
                        return Err(Stop::Rejected(format!(
                            "`const` parameter `{}` needs a static value, and {value} is a runtime value",
                            program.symbols.name(parameter),
                        )));
                    }
                    (
                        Identity::RuntimeValue(program.normalized_type_identity(resolved_type)),
                        StaticMachineBindingValue::RuntimeValue {
                            type_reference: resolved_type,
                            subject,
                            expression,
                        },
                    )
                } else {
                    let scalar = closed_scalar(program, resolved_type, argument)?;
                    let (identity, reference) = match scalar {
                        Scalar::Closed(value) => {
                            let identity = Identity::Scalar(value.spelled());
                            let has_domains = program
                                .constant_domain_qualifications(resolved_type)
                                .is_some_and(|domains| !domains.is_empty());
                            let expression = value.insert_expression(program)?;
                            let reference = program
                                .type_reference_table
                                .insert(TypeReferenceNode::ConstExpression(expression));
                            closed_value = Some(if has_domains {
                                Value::QualifiedScalar {
                                    carrier: resolved_type,
                                    scalar: Box::new(value),
                                }
                            } else {
                                value
                            });
                            (identity, reference)
                        }
                        // A `const` parameter requires a static value in the caller. A
                        // caller's non-`const` value parameter may be runtime
                        // ("A static-only use of a dynamic binder rejects").
                        Scalar::Parameter(symbol)
                            if matches!(kind, TypeParameterKind::Const { .. })
                                && program.data_type_parameter_by_symbol(symbol).is_some_and(
                                    |forwarded| {
                                        matches!(forwarded.kind, TypeParameterKind::Value { .. })
                                    },
                                ) =>
                        {
                            return Err(Stop::Rejected(format!(
                                "`const` parameter `{}` needs a static value, and the value binder \
                                         `{}` may be a runtime value",
                                program.symbols.name(parameter),
                                program.symbols.name(symbol),
                            )));
                        }
                        Scalar::Parameter(symbol) => {
                            let reference = program
                                .static_operand_type_reference(argument)
                                .map_err(unserved)?;
                            (Identity::Declaration(symbol), reference)
                        }
                        Scalar::OpenExpression(reference) => {
                            let identity =
                                Identity::Type(program.normalized_type_identity(reference));
                            // Each application owns its carrier, even when
                            // several calls share an authored expression.
                            if let Some(expression) = applied_literal {
                                let copy = program.expression_table.insert_copy(expression);
                                program
                                    .expression_table
                                    .set_constructed_value_type_reference(copy, resolved_type);
                                let actual = program
                                    .type_reference_table
                                    .insert(TypeReferenceNode::ConstExpression(copy));
                                (identity, actual)
                            } else {
                                (identity, reference)
                            }
                        }
                    };
                    (identity, StaticMachineBindingValue::Const(reference))
                }
            }
            TypeParameterKind::Machine { contract }
                if program.machine_parameter_contract_view(contract).is_some() && {
                    let owner = program.symbols.get(parameter).parent;
                    program.machine_by_symbol(owner).is_some()
                        || program.trait_machine_signature(owner).is_some()
                } =>
            {
                // `require_nominal_callbacks` checks nominal contracts once all type arguments
                // are known.
                let (chosen, mut resolved_arg) = resolve_callable_operand(program, argument)?;
                if !resolved_arg.type_reference.is_valid()
                    && let Ok(reference) = program.static_operand_type_reference(&resolved_arg)
                {
                    resolved_arg.type_reference = reference;
                }
                let identity = if let Some(binding) = &resolved_arg.requirement_binding {
                    let trait_arguments = binding
                        .trait_arguments
                        .iter()
                        .map(|&reference| program.normalized_type_identity(reference))
                        .collect();
                    Identity::BoundCallable {
                        machine: chosen,
                        requirement: binding.requirement_symbol,
                        trait_arguments,
                    }
                } else {
                    Identity::Declaration(chosen)
                };
                normalized_argument = Some(resolved_arg.clone());
                (identity, StaticMachineBindingValue::Machine(resolved_arg))
            }
            TypeParameterKind::Machine { .. } => {
                return Err(unserved(
                    "a static machine binder needs a complete callable contract",
                ));
            }
            TypeParameterKind::Proof { .. } => {
                return Err(unserved("a logical proof is not a specialization operand"));
            }
            TypeParameterKind::Proposition { .. } => {
                return Err(unserved(
                    "a proposition binder has no specialization operand",
                ));
            }
        };
        Ok(Self {
            parameter,
            identity,
            argument: normalized_argument.unwrap_or_else(|| argument.clone()),
            value,
            closed_value,
        })
    }

    fn operand_type_bindings(
        program: &mut TypedTrees,
        operands: &[Operand],
    ) -> Served<Vec<(SymbolHandle, TypeReferenceHandle)>> {
        let mut bindings = Vec::with_capacity(operands.len());
        for operand in operands {
            let reference = match &operand.value {
                StaticMachineBindingValue::Type(reference)
                | StaticMachineBindingValue::Const(reference) => {
                    if !reference.is_valid() {
                        continue;
                    }
                    *reference
                }
                StaticMachineBindingValue::Machine(selection)
                    if selection.application.is_some()
                        || selection.evidence_projection.is_some()
                        || selection.requirement_binding.is_some() =>
                {
                    program
                        .static_operand_type_reference(selection)
                        .map_err(Stop::Defect)?
                }
                StaticMachineBindingValue::Machine(selection) => {
                    if !program.symbols.symbols().nodes().is_valid(selection.symbol) {
                        continue;
                    }
                    let declaration = program
                        .unique_machine_by_entry_state_symbol(selection.symbol)
                        .map_or(selection.symbol, |(machine, _)| machine.symbol);
                    let name =
                        crate::name::Identifier::generated(program.symbols.name(declaration));
                    program.type_reference_table.insert(
                        crate::source_state::types::TypeReferenceNode::Named {
                            symbol: declaration,
                            name,
                        },
                    )
                }
                _ => continue,
            };
            bindings.push((operand.parameter, reference));
        }
        Ok(bindings)
    }

    /// Checks every nominal callback after all operands are read. The receiving
    /// trait can reference any callee parameter, such as
    /// `for_each<Element, const Step: ElementStep<Element>::apply>` or
    /// `StaticInterruptTableValidation<Table, Valid>::validate`, in any order.
    pub fn require_nominal_callbacks(
        program: &mut TypedTrees,
        parameters: &[crate::source_state::data::TypeParameter],
        operands: &[Operand],
        supplying_owner: SymbolHandle,
    ) -> Served<()> {
        Self::require_nominal_callbacks_with_lifetimes(
            program,
            parameters,
            operands,
            supplying_owner,
            &[],
        )
    }

    fn find_operand_parameter(
        parameters: &[crate::source_state::data::TypeParameter],
        index: usize,
        parameter: SymbolHandle,
    ) -> Served<&crate::source_state::data::TypeParameter> {
        parameters
            .get(index)
            .filter(|binder| binder.symbol == parameter)
            .or_else(|| parameters.iter().find(|binder| binder.symbol == parameter))
            .ok_or(Stop::Defect("an operand lost its declared parameter"))
    }

    pub fn require_nominal_callbacks_with_lifetimes(
        program: &mut TypedTrees,
        parameters: &[crate::source_state::data::TypeParameter],
        operands: &[Operand],
        supplying_owner: SymbolHandle,
        explicit_lifetimes: &[crate::source_state::static_applications::StaticMachineLifetimeBinding],
    ) -> Served<()> {
        if operands.is_empty() {
            return Ok(());
        }
        let mut bindings: Option<Vec<(SymbolHandle, TypeReferenceHandle)>> = None;
        for (index, operand) in operands.iter().enumerate() {
            let binder = Self::find_operand_parameter(parameters, index, operand.parameter)?;
            let TypeParameterKind::Machine {
                contract:
                    crate::source_state::data::MachineParameterContract::Nominal {
                        receiving_trait,
                        receiving_arguments,
                        requirement,
                        ..
                    },
            } = &binder.kind
            else {
                continue;
            };
            let (chosen, explicit_binding) = match &operand.identity {
                Identity::Declaration(chosen) => {
                    (*chosen, operand.argument.requirement_binding.as_deref())
                }
                Identity::BoundCallable { machine, .. } => {
                    (*machine, operand.argument.requirement_binding.as_deref())
                }
                _ => {
                    return Err(Stop::Defect(
                        "a nominal callback operand lost its selected declaration",
                    ));
                }
            };
            let resolved_bindings = match &bindings {
                Some(existing) => existing.as_slice(),
                None => bindings
                    .insert(Self::operand_type_bindings(program, operands)?)
                    .as_slice(),
            };
            let callback_lifetimes = operand
                .argument
                .application
                .as_deref()
                .filter(|applied| !applied.member.is_valid() && applied.arguments.is_empty())
                .map_or(&[][..], |applied| applied.lifetime_arguments.as_ref());
            require_nominal_selection(
                program,
                nominal_callback::Receiving {
                    parameter: operand.parameter,
                    requirement: *requirement,
                    receiving_trait: *receiving_trait,
                    arguments: receiving_arguments,
                },
                chosen,
                explicit_binding,
                supplying_owner,
                resolved_bindings,
                explicit_lifetimes,
                callback_lifetimes,
            )?;
        }
        Self::require_static_records_with_bindings(
            program,
            parameters,
            operands,
            supplying_owner,
            explicit_lifetimes,
            bindings,
        )
    }

    /// Checks every static record operand against its schema after all operands
    /// are read, instantiating schemas that reference other parameters
    /// (`use_map<T, const E: Render<T>>`) before comparing conformances.
    pub fn require_static_records(
        program: &mut TypedTrees,
        parameters: &[crate::source_state::data::TypeParameter],
        operands: &[Operand],
        supplying_owner: SymbolHandle,
    ) -> Served<()> {
        Self::require_static_records_with_lifetimes(
            program,
            parameters,
            operands,
            supplying_owner,
            &[],
        )
    }

    pub fn require_static_records_with_lifetimes(
        program: &mut TypedTrees,
        parameters: &[crate::source_state::data::TypeParameter],
        operands: &[Operand],
        supplying_owner: SymbolHandle,
        explicit_lifetimes: &[crate::source_state::static_applications::StaticMachineLifetimeBinding],
    ) -> Served<()> {
        Self::require_static_records_with_bindings(
            program,
            parameters,
            operands,
            supplying_owner,
            explicit_lifetimes,
            None,
        )
    }

    fn require_static_records_with_bindings(
        program: &mut TypedTrees,
        parameters: &[crate::source_state::data::TypeParameter],
        operands: &[Operand],
        supplying_owner: SymbolHandle,
        explicit_lifetimes: &[crate::source_state::static_applications::StaticMachineLifetimeBinding],
        mut bindings: Option<Vec<(SymbolHandle, TypeReferenceHandle)>>,
    ) -> Served<()> {
        use crate::source_state::type_identity::lifetime_parameter_identity;

        if operands.is_empty() {
            return Ok(());
        }
        let mut inferred_lifetimes: Vec<
            crate::source_state::static_applications::StaticMachineLifetimeBinding,
        > = Vec::new();
        let unified_lifetimes = if explicit_lifetimes.is_empty() {
            let mut any_static_record = false;
            for (index, operand) in operands.iter().enumerate() {
                let binder = Self::find_operand_parameter(parameters, index, operand.parameter)?;
                let TypeParameterKind::Const { type_reference } = binder.kind else {
                    continue;
                };
                let owner = program.symbols.get(operand.parameter).parent;
                let Some(raw_required) = program.static_record_schema(type_reference, owner) else {
                    continue;
                };
                any_static_record = true;
                let inferred = if let Some(conformance) =
                    applied_implementation(program, &operand.argument)
                    && !program.implementation_is_closed_value(conformance.symbol)
                {
                    let StaticMachineBindingValue::Const(reference) = operand.value else {
                        return Err(Stop::Defect(
                            "an applied static record operand lost its retained type reference",
                        ));
                    };
                    let Some(actual) = crate::source_state::trait_definition::AppliedTraitScope::from_conformance_type_reference(
                        program,
                        reference,
                        supplying_owner,
                    ) else {
                        continue;
                    };
                    let Some(inferred) = infer_owner_lifetime_bindings(
                        program,
                        owner,
                        supplying_owner,
                        &raw_required,
                        &actual,
                    ) else {
                        return Err(Stop::Rejected(conformance_schema_mismatch_message(
                            program,
                            operand.parameter,
                            conformance.symbol,
                            &raw_required,
                        )));
                    };
                    inferred
                } else if program.symbols.get(operand.argument.symbol).kind
                    == SymbolKind::TypeParameter
                    && let Some(declaration) =
                        program.data_type_parameter_by_symbol(operand.argument.symbol)
                    && let TypeParameterKind::Const {
                        type_reference: actual_type,
                    } = declaration.kind
                    && let Some(actual) = program.static_record_schema(
                        actual_type,
                        program.symbols.get(operand.argument.symbol).parent,
                    )
                {
                    infer_owner_lifetime_bindings(
                        program,
                        owner,
                        supplying_owner,
                        &raw_required,
                        &actual,
                    )
                    .unwrap_or_default()
                } else {
                    continue;
                };
                for binding in inferred {
                    let Some(new_region) = lifetime_parameter_identity(
                        program,
                        supplying_owner,
                        binding.argument.as_str(),
                    ) else {
                        continue;
                    };
                    if let Some(existing) = inferred_lifetimes
                        .iter()
                        .find(|existing| existing.parameter == binding.parameter)
                    {
                        let existing_region = lifetime_parameter_identity(
                            program,
                            supplying_owner,
                            existing.argument.as_str(),
                        );
                        if existing_region != Some(new_region) {
                            return Err(Stop::Rejected(conformance_schema_mismatch_message(
                                program,
                                operand.parameter,
                                operand.argument.symbol,
                                &raw_required,
                            )));
                        }
                    } else {
                        inferred_lifetimes.push(binding);
                    }
                }
            }
            if !any_static_record {
                return Ok(());
            }
            inferred_lifetimes.as_slice()
        } else {
            explicit_lifetimes
        };
        for (index, operand) in operands.iter().enumerate() {
            let binder = Self::find_operand_parameter(parameters, index, operand.parameter)?;
            let TypeParameterKind::Const { type_reference } = binder.kind else {
                continue;
            };
            let owner = program.symbols.get(operand.parameter).parent;
            if bindings.is_none() {
                if program
                    .static_record_schema(type_reference, owner)
                    .is_none()
                {
                    continue;
                }
                bindings = Some(Self::operand_type_bindings(program, operands)?);
            }
            let resolved_bindings = bindings.as_deref().unwrap_or(&[]);
            let Some(raw_required) = program.static_record_schema(type_reference, owner) else {
                continue;
            };
            if let Some(conformance) = applied_implementation(program, &operand.argument)
                && !program.implementation_is_closed_value(conformance.symbol)
            {
                let StaticMachineBindingValue::Const(reference) = operand.value else {
                    return Err(Stop::Defect(
                        "an applied static record operand lost its retained type reference",
                    ));
                };
                require_applied_implementation_schema(
                    program,
                    owner,
                    operand.parameter,
                    conformance.symbol,
                    reference,
                    supplying_owner,
                    &raw_required,
                    resolved_bindings,
                    unified_lifetimes,
                )?;
            } else {
                let required = raw_required
                    .under_invocation(
                        program,
                        owner,
                        supplying_owner,
                        resolved_bindings,
                        unified_lifetimes,
                    )
                    .ok_or(unserved(
                        "a static record binder needs its call's static arguments",
                    ))?;
                require_static_record_schema(program, &required, operand.argument.symbol)?;
            }
        }
        Ok(())
    }

    /// Returns the declaration symbol this operand names, if any.
    pub fn declaration(&self) -> Option<SymbolHandle> {
        match &self.identity {
            Identity::Declaration(symbol)
            | Identity::BoundCallable {
                machine: symbol, ..
            } => Some(*symbol),
            Identity::Value(_) => self
                .argument
                .symbol
                .is_valid()
                .then_some(self.argument.symbol),
            Identity::Scalar(_) | Identity::Type(_) | Identity::RuntimeValue(_) => None,
        }
    }

    /// Nested type and callable arguments stay open with their enclosing parameters.
    pub fn is_open(&self, program: &TypedTrees) -> bool {
        if let StaticMachineBindingValue::RuntimeValue { type_reference, .. } = self.value {
            return !crate::source_state::domain::index_argument_is_closed(program, type_reference);
        }
        let lifetime_only_callable = matches!(self.value, StaticMachineBindingValue::Machine(_))
            && self.argument.is_lifetime_only_application();
        (self.argument.application.is_some()
            && !lifetime_only_callable
            && applied_implementation(program, &self.argument).is_none())
            || !crate::source_state::domain::static_argument_is_closed(program, &self.argument)
    }

    /// Keeps the caller that supplied each named lifetime on the receiving
    /// application while executable specialization uses the erased type identity.
    pub fn supplied_value(
        &self,
        program: &mut TypedTrees,
        owner: SymbolHandle,
    ) -> Served<StaticMachineBindingValue> {
        let StaticMachineBindingValue::Type(reference) = self.value else {
            return Ok(self.value.clone());
        };
        let request = crate::type_identity::TypeIdentityRequest::ordinary(reference);
        if program
            .type_reference_table
            .operand_lifetime_owner(reference)
            .is_valid()
            || program
                .region_free_scoped_type_identity(request, &[])
                .is_some()
        {
            return Ok(self.value.clone());
        }
        program
            .scoped_type_identity_in_region_scope(request, &[], owner)
            .ok_or_else(|| unserved("static type operand lost its supplying region"))?;
        let actual = program
            .static_operand_type_reference_in_scope(&self.argument, owner)
            .map_err(unserved)?;
        Ok(StaticMachineBindingValue::Type(actual))
    }

    /// Formats this operand for a generated machine name.
    pub fn spelled(&self, program: &TypedTrees) -> String {
        match &self.identity {
            Identity::Declaration(symbol) => program.symbols.name(*symbol).to_owned(),
            Identity::BoundCallable {
                machine,
                requirement,
                ..
            } => format!(
                "{}_satisfies_{}",
                program.symbols.name(*machine),
                program.symbols.name(*requirement),
            ),
            Identity::Scalar(value) => value.clone(),
            Identity::Value(_) => "value".to_owned(),
            Identity::Type(identity) => program.type_identity_text(*identity).unwrap_or_default(),
            Identity::RuntimeValue(identity) => format!(
                "runtime_{}",
                program.type_identity_text(*identity).unwrap_or_default()
            ),
        }
    }
}

/// Closed value supplied to a static parameter for body substitution.
#[derive(Clone)]
pub enum Value {
    /// Integer literal typed to the parameter's integer type.
    Integer(numeric_literals::IntegerLiteral),
    Boolean(bool),
    /// Checked scalar whose parameter carries domain qualifications (`const N: u8 in Positive`).
    /// Substitution re-establishes those domains via `materialize_canonical_const_value`.
    QualifiedScalar {
        carrier: TypeReferenceHandle,
        scalar: Box<Value>,
    },
    Aggregate {
        carrier: TypeReferenceHandle,
        value: application_identity::const_value::CanonicalConstValue,
    },
    /// Checked source expression (such as `|reflect|::callable(..)`) that keeps
    /// its supplying owner for visibility and reflection checks.
    SourceExpression {
        expression: crate::expression::ExpressionHandle,
        lexical_owner: SymbolHandle,
        identity: String,
    },
}

impl Value {
    /// Returns the underlying integer literal for plain or qualified integers.
    pub fn integer_literal(&self) -> Option<&numeric_literals::IntegerLiteral> {
        match self {
            Self::Integer(literal) => Some(literal),
            Self::QualifiedScalar { scalar, .. } => scalar.integer_literal(),
            _ => None,
        }
    }

    /// Canonical spelling used as an application key; the parameter type
    /// distinguishes `1` from `true`.
    pub fn spelled(&self) -> String {
        match self {
            Self::Integer(literal) => literal.canonical_spelling().to_string(),
            Self::Boolean(value) => value.to_string(),
            Self::QualifiedScalar { scalar, .. } => scalar.spelled(),
            Self::Aggregate { value, .. } => value.atom(),
            Self::SourceExpression { identity, .. } => identity.clone(),
        }
    }

    pub fn insert_expression(
        &self,
        program: &mut TypedTrees,
    ) -> Served<crate::source_state::expression::ExpressionHandle> {
        Ok(match self {
            Self::Integer(literal) => program
                .expression_table
                .insert(ExpressionNode::Integer(literal.clone())),
            Self::Boolean(value) => program
                .expression_table
                .insert(ExpressionNode::Boolean(*value)),
            Self::QualifiedScalar { carrier, scalar } => {
                let decoded = match scalar.as_ref() {
                    Self::Integer(literal) => {
                        let landing = literal
                            .landing()
                            .ok_or(Stop::Defect("qualified scalar integer has no landing"))?;
                        let value = literal
                            .value_bignum()
                            .ok_or(Stop::Defect("qualified scalar integer has no value"))?;
                        application_identity::const_value::DecodedCanonicalConstValue::Integer {
                            integer_type: landing.landed_type,
                            value,
                        }
                    }
                    Self::Boolean(value) => {
                        application_identity::const_value::DecodedCanonicalConstValue::Boolean(
                            *value,
                        )
                    }
                    _ => return Err(Stop::Defect("qualified scalar is neither integer nor bool")),
                };
                program
                    .materialize_canonical_const_expression(*carrier, &decoded)
                    .ok_or(unserved(
                        "a domain-qualified static scalar could not be materialized in its \
                         declared carrier",
                    ))?
            }
            Self::Aggregate { carrier, value } => {
                let decoded = value
                    .decode_encoding()
                    .ok_or(Stop::Defect("checked static value has no encoding"))?;
                program
                    .materialize_canonical_const_expression(*carrier, &decoded)
                    .ok_or(unserved(
                        "a static value could not be materialized in its declared carrier",
                    ))?
            }
            Self::SourceExpression {
                expression,
                lexical_owner,
                ..
            } => {
                let copy = program.expression_table.copy_graph(None, *expression);
                for &(_, copied) in &copy.correspondence {
                    if program.expression_table.call_node(copied).is_some() {
                        program
                            .retain_call_static_argument_context(copied, *lexical_owner)
                            .map_err(unserved)?;
                    }
                }
                copy.root
            }
        })
    }

    pub fn expression_with_plan(
        &self,
        program: &mut TypedTrees,
    ) -> Served<(
        ExpressionNode,
        Option<crate::source_state::expression::ResolvedDomainCast>,
    )> {
        Ok(match self {
            Self::Integer(literal) => (ExpressionNode::Integer(literal.clone()), None),
            Self::Boolean(value) => (ExpressionNode::Boolean(*value), None),
            Self::QualifiedScalar { carrier, scalar } => {
                let decoded = match scalar.as_ref() {
                    Self::Integer(literal) => {
                        let landing = literal
                            .landing()
                            .ok_or(Stop::Defect("qualified scalar integer has no landing"))?;
                        let value = literal
                            .value_bignum()
                            .ok_or(Stop::Defect("qualified scalar integer has no value"))?;
                        application_identity::const_value::DecodedCanonicalConstValue::Integer {
                            integer_type: landing.landed_type,
                            value,
                        }
                    }
                    Self::Boolean(value) => {
                        application_identity::const_value::DecodedCanonicalConstValue::Boolean(
                            *value,
                        )
                    }
                    _ => return Err(Stop::Defect("qualified scalar is neither integer nor bool")),
                };
                program
                    .materialize_canonical_const_value_with_plan(*carrier, &decoded)
                    .ok_or(unserved(
                        "a domain-qualified static scalar could not be materialized in its \
                         declared carrier",
                    ))?
            }
            Self::Aggregate { carrier, value } => {
                let decoded = value
                    .decode_encoding()
                    .ok_or(Stop::Defect("checked static value has no encoding"))?;
                program
                    .materialize_canonical_const_value_with_plan(*carrier, &decoded)
                    .ok_or(unserved(
                        "a static value could not be materialized in its declared carrier",
                    ))?
            }
            Self::SourceExpression {
                expression,
                lexical_owner,
                ..
            } => {
                let copy = program.expression_table.copy_graph(None, *expression);
                for &(_, copied) in &copy.correspondence {
                    if program.expression_table.call_node(copied).is_some() {
                        program
                            .retain_call_static_argument_context(copied, *lexical_owner)
                            .map_err(unserved)?;
                    }
                }
                let plan = program
                    .expression_table
                    .resolved_domain_cast(copy.root)
                    .cloned();
                (program.expression_table.expression(copy.root).clone(), plan)
            }
        })
    }

    pub fn materialize_into(
        &self,
        program: &mut TypedTrees,
        target: crate::source_state::expression::ExpressionHandle,
    ) -> Served<()> {
        let (node, plan) = self.expression_with_plan(program)?;
        *program.expression_table.expression_mut(target) = node;
        if let Some(plan) = plan {
            program
                .expression_table
                .set_resolved_domain_cast(target, plan);
        }
        Ok(())
    }

    pub fn materialize_inserted(
        &self,
        program: &mut TypedTrees,
    ) -> Served<crate::source_state::expression::ExpressionHandle> {
        let (node, plan) = self.expression_with_plan(program)?;
        let handle = program.expression_table.insert(node);
        if let Some(plan) = plan {
            program
                .expression_table
                .set_resolved_domain_cast(handle, plan);
        }
        Ok(handle)
    }
}

fn is_callable_info_type(program: &TypedTrees, reference: TypeReferenceHandle) -> bool {
    use language_core::core_vocabulary::{CoreVocabulary, ReflectionDeclaration};
    if !program
        .type_reference_table
        .contains_type_reference(reference)
    {
        return false;
    }
    let symbol = match program.type_reference_table.type_reference(reference) {
        TypeReferenceNode::Named { symbol, .. }
        | TypeReferenceNode::Generic {
            base_symbol: symbol,
            ..
        } => *symbol,
        _ => return false,
    };
    program.core_vocabulary(symbol)
        == Some(CoreVocabulary::Reflection(
            ReflectionDeclaration::CallableInfo,
        ))
}

fn callable_info_array_length(
    program: &TypedTrees,
    reference: TypeReferenceHandle,
    earlier: &[Operand],
) -> Option<usize> {
    use crate::types::FixedArrayLength;
    if !program
        .type_reference_table
        .contains_type_reference(reference)
    {
        return None;
    }
    let TypeReferenceNode::FixedArray {
        element_type,
        length,
    } = program.type_reference_table.type_reference(reference)
    else {
        return None;
    };
    if !is_callable_info_type(program, *element_type) {
        return None;
    }
    match *length {
        FixedArrayLength::Literal(count) => Some(count),
        FixedArrayLength::ConstParameter { symbol, .. } => earlier
            .iter()
            .find(|operand| operand.parameter == symbol)
            .and_then(|operand| match &operand.closed_value {
                Some(Value::Integer(literal)) => {
                    literal.value_u64().and_then(|v| usize::try_from(v).ok())
                }
                _ => None,
            }),
        FixedArrayLength::Expression(length_ref) => {
            if let Some(literal) = program.static_const_literal_from_type_reference(length_ref) {
                return literal.value_u64().and_then(|v| usize::try_from(v).ok());
            }
            let binder = match program.type_reference_table.type_reference(length_ref) {
                TypeReferenceNode::Named { symbol, .. } if symbol.is_valid() => *symbol,
                TypeReferenceNode::ConstExpression(expr) => {
                    match program.expression_table.expression(*expr) {
                        ExpressionNode::Name(path) => path.resolved_symbol()?,
                        ExpressionNode::Integer(literal) => {
                            return literal.value_u64().and_then(|v| usize::try_from(v).ok());
                        }
                        _ => return None,
                    }
                }
                _ => return None,
            };
            earlier
                .iter()
                .find(|operand| operand.parameter == binder)
                .and_then(|operand| match &operand.closed_value {
                    Some(Value::Integer(literal)) => {
                        literal.value_u64().and_then(|v| usize::try_from(v).ok())
                    }
                    _ => None,
                })
        }
        _ => None,
    }
}

fn validate_callable_info_expression(
    program: &TypedTrees,
    expression: crate::expression::ExpressionHandle,
    supplying_owner: SymbolHandle,
) -> Served<String> {
    use language_core::core_vocabulary::{CoreVocabulary, ReflectionDeclaration};
    if !program.expression_table.expression_is_valid(expression) {
        return Err(unserved(
            "a callable description operand lost its retained expression",
        ));
    }
    let ExpressionNode::Call(call) = program.expression_table.expression(expression) else {
        return Err(Stop::Rejected(
            "a `CallableInfo` static argument must be a `|reflect|::callable(..)` description"
                .to_owned(),
        ));
    };
    let query = program
        .machine_by_symbol(call.target_symbol)
        .or_else(|| program.machine_holding_state(call.target_symbol));
    if !query.is_some_and(|query| {
        program.core_vocabulary(query.symbol)
            == Some(CoreVocabulary::Reflection(ReflectionDeclaration::Callable))
    }) {
        return Err(Stop::Rejected(
            "a `CallableInfo` static argument must be a `|reflect|::callable(..)` description"
                .to_owned(),
        ));
    }
    let [operand] = program.expression_table.expression_handles(call.arguments) else {
        return Err(Stop::Rejected(
            "callable description requires exactly one declaration path".to_owned(),
        ));
    };
    let selected = program
        .declaration_operand_from_expression(*operand)
        .map_err(|reason| Stop::Rejected(reason.to_owned()))?;
    let author_span = program
        .symbols
        .symbol_provenance_source_span(supplying_owner)
        .ok_or(unserved(
            "callable description requires its retained lexical author",
        ))?;
    if !selected.symbol.is_valid()
        || !program
            .symbols
            .source_reference_may_select_symbol(author_span, selected.symbol)
    {
        return Err(Stop::Rejected(
            "callable description is outside its author's declaration scope".to_owned(),
        ));
    }
    let (requirement, identities) = crate::reflection::construction::callable_description_identity(
        program,
        &selected,
        supplying_owner,
    )
    .map_err(|reason| Stop::Rejected(reason.to_owned()))?;
    let mut revision = String::with_capacity(identities[2].len() * 2);
    for &byte in &identities[2] {
        use std::fmt::Write as _;
        let _ = write!(&mut revision, "{byte:02x}");
    }
    Ok(format!(
        "callable({},{},{},{revision})",
        if requirement { "req" } else { "machine" },
        String::from_utf8_lossy(&identities[0]),
        String::from_utf8_lossy(&identities[1]),
    ))
}

fn read_callable_info_operand(
    program: &mut TypedTrees,
    parameter: SymbolHandle,
    carrier: TypeReferenceHandle,
    argument: &StaticMachineArgument,
    supplying_owner: SymbolHandle,
    earlier: &[Operand],
) -> Served<(Identity, TypeReferenceHandle, Option<Value>)> {
    if only_a_name(program, argument)
        && argument.symbol.is_valid()
        && program.symbols.symbols().nodes().is_valid(argument.symbol)
        && program.symbols.get(argument.symbol).kind == SymbolKind::TypeParameter
    {
        let reference = program
            .static_operand_type_reference(argument)
            .map_err(unserved)?;
        return Ok((Identity::Declaration(argument.symbol), reference, None));
    }
    if !argument.type_reference.is_valid()
        || !program
            .type_reference_table
            .contains_type_reference(argument.type_reference)
    {
        return Err(Stop::Rejected(format!(
            "static argument for `{}` requires a checked callable description",
            program.symbols.name(parameter),
        )));
    }
    let TypeReferenceNode::ConstExpression(expression) = *program
        .type_reference_table
        .type_reference(argument.type_reference)
    else {
        return Err(Stop::Rejected(format!(
            "static argument for `{}` requires a checked callable description expression",
            program.symbols.name(parameter),
        )));
    };
    let identity = if let Some(expected_len) = callable_info_array_length(program, carrier, earlier)
    {
        let ExpressionNode::ArrayLiteral(elements) =
            program.expression_table.expression(expression)
        else {
            return Err(Stop::Rejected(format!(
                "static argument for `{}` must be an array literal of `{expected_len}` callable descriptions",
                program.symbols.name(parameter),
            )));
        };
        let elements = program.expression_table.expression_handles(*elements);
        if elements.len() != expected_len {
            return Err(Stop::Rejected(format!(
                "static argument for `{}` supplies {} callable descriptions, but the declared length is {expected_len}",
                program.symbols.name(parameter),
                elements.len(),
            )));
        }
        let mut keys = Vec::with_capacity(elements.len());
        for &element in elements {
            keys.push(validate_callable_info_expression(
                program,
                element,
                supplying_owner,
            )?);
        }
        format!("callables([{}])", keys.join(","))
    } else {
        validate_callable_info_expression(program, expression, supplying_owner)?
    };
    Ok((
        Identity::Value(identity.clone()),
        argument.type_reference,
        Some(Value::SourceExpression {
            expression,
            lexical_owner: supplying_owner,
            identity,
        }),
    ))
}

/// Parsed form of a static value argument.
enum Scalar {
    /// Closed value of the parameter's type.
    Closed(Value),
    /// Forwarded value parameter of the enclosing generic machine.
    Parameter(SymbolHandle),
    /// Open constant expression mentioning an enclosing static parameter (such
    /// as `Base + 4`), kept as a typed expression until specialization.
    OpenExpression(TypeReferenceHandle),
}

/// Recover the array type formed when this operand was bound. Both the
/// generic body and the published specialization must check the type against
/// the same earlier arguments before using it in place of the open declaration.
pub fn applied_array_carrier(
    program: &TypedTrees,
    declared: TypeReferenceHandle,
    reference: TypeReferenceHandle,
    earlier: impl Iterator<Item = (SymbolHandle, TypeReferenceHandle)>,
) -> Result<TypeReferenceHandle, &'static str> {
    if !program.contains_type_reference(declared) || !program.contains_type_reference(reference) {
        return Err("a static argument lost its carrier or operand");
    }
    if !matches!(
        program.type_reference_node(declared),
        TypeReferenceNode::FixedArray { .. }
    ) {
        return Ok(declared);
    }
    let actual = match *program.type_reference_node(reference) {
        TypeReferenceNode::ConstExpression(expression) => program
            .expression_table
            .constructed_value_type_reference(expression),
        TypeReferenceNode::Named { symbol, .. } => program
            .const_declaration_by_symbol(symbol)
            .map_or(TypeReferenceHandle::invalid(), |value| value.declared_type),
        _ => return Ok(declared),
    };
    if !actual.is_valid() || actual == declared {
        return Ok(declared);
    }
    if !program.contains_type_reference(actual)
        || !program.same_formed_member_type(declared, actual, &earlier.collect::<Vec<_>>())
    {
        return Err("a static array operand has another applied carrier");
    }
    Ok(actual)
}

/// Reads a static value argument for `parameter_type`: a fixed-width integer
/// literal, `true`/`false` for `bool`, a parameter name in scope, or an open
/// constant expression. Mismatched literal types fail; completed constants use
/// their canonical values without running a machine.
fn closed_scalar(
    program: &TypedTrees,
    parameter_type: TypeReferenceHandle,
    argument: &StaticMachineArgument,
) -> Served<Scalar> {
    let reason =
        match program.prepare_callable_scalar_argument_for_carrier(parameter_type, argument) {
            Ok(value) => {
                return match value {
                    ExpressionNode::Integer(literal) => Ok(Scalar::Closed(Value::Integer(literal))),
                    ExpressionNode::Boolean(value) => Ok(Scalar::Closed(Value::Boolean(value))),
                    _ => Err(Stop::Defect("prepared callable scalar is not a scalar")),
                };
            }
            Err(reason) => reason,
        };
    let symbol = argument.symbol;
    if only_a_name(program, argument)
        && symbol.is_valid()
        && program.symbols.symbols().nodes().is_valid(symbol)
        && program.symbols.get(symbol).kind == SymbolKind::TypeParameter
    {
        return Ok(Scalar::Parameter(symbol));
    }
    if argument.application.is_none()
        && argument.evidence_projection.is_none()
        && argument.const_literal.is_none()
        && argument.type_reference.is_valid()
        && program
            .type_reference_table
            .contains_type_reference(argument.type_reference)
        && matches!(
            program
                .type_reference_table
                .type_reference(argument.type_reference),
            TypeReferenceNode::ConstExpression(_)
        )
        && !crate::source_state::domain::static_argument_is_closed(program, argument)
    {
        return Ok(Scalar::OpenExpression(argument.type_reference));
    }
    Err(unserved(reason))
}

/// A value read in the caller belongs to that call, even when several calls
/// enter the same specialized body. An open expression over static binders
/// stays available for substitution.
fn runtime_value_argument(
    program: &TypedTrees,
    argument: &StaticMachineArgument,
) -> Option<(SymbolHandle, crate::expression::ExpressionHandle)> {
    use crate::source_state::{SubtreeEdges, SubtreeVisit};
    if argument.application.is_some()
        || argument.evidence_projection.is_some()
        || argument.const_literal.is_some()
    {
        return None;
    }
    let runtime_subject = |symbol: SymbolHandle| {
        program.symbols.symbols().nodes().is_valid(symbol)
            && matches!(
                program.symbols.get(symbol).kind,
                SymbolKind::Local | SymbolKind::Parameter
            )
    };
    if runtime_subject(argument.symbol) && only_a_name(program, argument) {
        return Some((argument.symbol, Default::default()));
    }
    if !program.contains_type_reference(argument.type_reference) {
        return None;
    }
    let TypeReferenceNode::ConstExpression(expression) = program
        .type_reference_table
        .type_reference(argument.type_reference)
    else {
        return None;
    };
    program
        .subtree_any(*expression, SubtreeEdges::VALUES, |_, node| {
            if matches!(node, ExpressionNode::Name(path) if runtime_subject(path.symbol)) {
                SubtreeVisit::Found
            } else {
                SubtreeVisit::Descend
            }
        })
        .then_some((SymbolHandle::invalid(), *expression))
}

/// Returns true if the argument is just a bare name, so replacing its symbol
/// replaces the whole argument (ignoring a duplicate `Named` type reference).
fn only_a_name(program: &TypedTrees, argument: &StaticMachineArgument) -> bool {
    let named_again = !argument.type_reference.is_valid()
        || matches!(
            program.type_reference_table.type_reference(argument.type_reference),
            TypeReferenceNode::Named { symbol, .. } if *symbol == argument.symbol
        );
    argument.application.is_none() && argument.evidence_projection.is_none() && named_again
}

/// Resolves a static callable operand, expanding `(machine satisfies Trait::member)`
/// or a `const` alias holding one.
fn resolve_callable_operand(
    program: &TypedTrees,
    argument: &StaticMachineArgument,
) -> Served<(SymbolHandle, StaticMachineArgument)> {
    if argument.symbol.is_valid()
        && program.symbols.symbols().nodes().is_valid(argument.symbol)
        && program.symbols.get(argument.symbol).kind == SymbolKind::Const
        && let Some(bound) = program
            .named_bound_callable_selection(argument.symbol)
            .map_err(Stop::Rejected)?
    {
        let mut selected = bound.selected.clone();
        if selected.requirement_binding.is_none() {
            selected.requirement_binding = bound.requirement_binding.clone();
        }
        if !selected.authored_machine_application.is_valid() {
            selected.authored_machine_application = bound.application;
        }
        selected.authored_selection = argument.authored_selection;
        let chosen = named_callable(program, &selected)?;
        return Ok((chosen, selected));
    }
    let chosen = named_callable(program, argument)?;
    Ok((chosen, argument.clone()))
}

/// Keeps a named callable's declaration as the key; parameters stay open until supplied.
fn named_callable(program: &TypedTrees, argument: &StaticMachineArgument) -> Served<SymbolHandle> {
    let symbol = argument.symbol;
    let retained_matches = !argument.type_reference.is_valid()
        || match program
            .type_reference_table
            .type_reference(argument.type_reference)
        {
            TypeReferenceNode::Named {
                symbol: retained, ..
            } => *retained == symbol,
            TypeReferenceNode::Generic {
                base_symbol: retained,
                arguments,
                ..
            } if arguments.is_empty() => *retained == symbol,
            TypeReferenceNode::ConstExpression(expression)
                if argument.requirement_binding.is_some()
                    && program.expression_table.expression_is_valid(*expression) =>
            {
                matches!(
                    program.expression_table.expression(*expression),
                    crate::source_state::expression::ExpressionNode::MachineValue(value)
                        if value.selected.symbol == symbol
                )
            }
            _ => false,
        };
    if argument.evidence_projection.is_some()
        || argument.const_literal.is_some()
        || !symbol.is_valid()
        || !program.symbols.symbols().nodes().is_valid(symbol)
        || !retained_matches
        || !matches!(
            program.symbols.get(symbol).kind,
            SymbolKind::Machine | SymbolKind::State | SymbolKind::MachineParameter
        )
    {
        return Err(unserved(
            "a static callable argument must retain its exact named machine",
        ));
    }
    Ok(symbol)
}

/// Matches a bare-name implementation argument against the parameter's trait
/// bound (substituted with `earlier` operands). Applied implementations and
/// projections are not handled here.
///
/// Per conformances.md ("Resulting-value identity"): "A name or unused
/// constructor argument creates no additional identity", so equal values key
/// by `implementation_value_head`.
fn applied_implementation<'a>(
    program: &'a TypedTrees,
    argument: &StaticMachineArgument,
) -> Option<&'a crate::source_state::trait_definition::Conformance> {
    let application = argument.application.as_ref()?;
    if application.member.is_valid()
        || argument.evidence_projection.is_some()
        || argument.const_literal.is_some()
        || !argument.symbol.is_valid()
        || !program.symbols.symbols().nodes().is_valid(argument.symbol)
    {
        return None;
    }
    let named = program.conformance_by_symbol(argument.symbol)?;
    (application.lifetime_arguments.len() == named.lifetime_parameters.len()
        && application.arguments.len() == program.conformance_type_parameters(named).len())
    .then_some(named)
}

fn closed_implementation_application(
    program: &TypedTrees,
    argument: &StaticMachineArgument,
) -> bool {
    applied_implementation(program, argument)
        .is_some_and(|named| program.implementation_is_closed_value(named.symbol))
}

fn named_implementation(
    program: &mut TypedTrees,
    parameter: SymbolHandle,
    argument: &StaticMachineArgument,
    earlier: &[Operand],
) -> Served<SymbolHandle> {
    let symbol = argument.symbol;
    let closed_applied = closed_implementation_application(program, argument);
    if (!only_a_name(program, argument) && !closed_applied)
        || argument.const_literal.is_some()
        || !symbol.is_valid()
        || !program.symbols.symbols().nodes().is_valid(symbol)
    {
        return Err(unserved(
            "a static implementation argument must name an implementation without its own application",
        ));
    }
    match program.symbols.get(symbol).kind {
        SymbolKind::ConformanceParameter => Ok(symbol),
        SymbolKind::Conformance => {
            let owner = program.symbols.get(parameter).parent;
            let mut bounds = program
                .callable_conformance_bounds(owner)
                .unwrap_or_default()
                .iter()
                .filter(|bound| bound.binder == parameter);
            let (Some(bound), None) = (bounds.next(), bounds.next()) else {
                return Err(unserved(
                    "an implementation binder needs exactly one declared conformance bound",
                ));
            };
            let bound = bound.clone();
            let Some(named) = program.conformance_by_symbol(symbol).cloned() else {
                return Err(unserved(
                    "a static implementation must be plain and match its binder's exact trait",
                ));
            };
            let written = program
                .type_reference_table
                .type_reference_handles(named.arguments)
                .to_vec();
            let plain = named.trait_symbol == bound.trait_symbol
                && bound.lifetime_arguments.is_empty()
                && named.trait_lifetime_arguments.is_empty()
                && (closed_applied
                    || (named.lifetime_parameters.is_empty()
                        && program.conformance_type_parameters(&named).is_empty()))
                && written.len() == bound.arguments.len()
                && bound_arguments_match(program, owner, &bound.arguments, &written, earlier)?;
            if !plain {
                return Err(unserved(
                    "a static implementation must be plain and match its binder's exact trait",
                ));
            }
            Ok(program.implementation_value_head(symbol))
        }
        _ => Err(unserved(
            "a static implementation argument names neither an implementation nor its parameter",
        )),
    }
}

/// Checks whether an implementation's trait arguments match the parameter's
/// bound after substituting `earlier` operands. Open binders never match.
fn bound_arguments_match(
    program: &mut TypedTrees,
    owner: SymbolHandle,
    bound: &[TypeReferenceHandle],
    written: &[TypeReferenceHandle],
    earlier: &[Operand],
) -> Served<bool> {
    if bound.is_empty() {
        return Ok(true);
    }
    let substitutions = if earlier.is_empty() {
        Vec::new()
    } else {
        earlier
            .iter()
            .filter_map(|operand| match operand.value {
                StaticMachineBindingValue::Type(reference)
                | StaticMachineBindingValue::Const(reference)
                    if reference.is_valid() =>
                {
                    Some((operand.parameter, reference))
                }
                _ => None,
            })
            .collect::<Vec<_>>()
    };
    for (&bound, &written) in bound.iter().zip(written) {
        if substitutions.is_empty() && bound == written {
            continue;
        }
        let applied = if substitutions.is_empty() {
            bound
        } else {
            program
                .substitute_type_parameters(bound, owner, &substitutions)
                .map_err(unserved)?
        };
        if applied != written
            && program.normalized_type_identity(applied)
                != program.normalized_type_identity(written)
        {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Resolution result for a static record operand before specialization.
enum StaticRecordSelection {
    Parameter(SymbolHandle),
    /// Generic implementation applied to explicit static arguments
    /// (`Selected<Base + 4>` or `Selected<7>`).
    AppliedImplementation,
    Target(crate::source_state::trait_definition::StaticRecordTarget),
}

/// Checks a selected operation record against the receiving parameter's schema.
pub fn require_static_record_schema(
    program: &TypedTrees,
    required: &crate::source_state::trait_definition::AppliedTraitScope<'_>,
    symbol: SymbolHandle,
) -> Served<()> {
    if !program.symbols.symbols().nodes().is_valid(symbol) {
        return Err(unserved(
            "a static record operand has no named record declaration",
        ));
    }
    selected_static_record(program, required, symbol, true).map(|_| ())
}

fn conformance_schema_mismatch_message(
    program: &TypedTrees,
    parameter: SymbolHandle,
    conformance_symbol: SymbolHandle,
    required: &crate::source_state::trait_definition::AppliedTraitScope<'_>,
) -> String {
    let raw_name = program.symbols.name(conformance_symbol);
    let conformance_name = raw_name
        .split("$specialized$")
        .next()
        .filter(|name| !name.is_empty())
        .unwrap_or(raw_name);
    format!(
        "cannot bind `{}` to conformance `{}`: expected a complete `{}` implementation with the instantiated trait arguments (a static record operand has another declared schema)",
        program.symbols.name(parameter),
        conformance_name,
        required.declaration.name.as_str(),
    )
}

pub fn infer_owner_lifetime_bindings<'program>(
    program: &'program TypedTrees,
    owner: SymbolHandle,
    supplying_owner: SymbolHandle,
    required: &crate::source_state::trait_definition::AppliedTraitScope<'program>,
    actual: &crate::source_state::trait_definition::AppliedTraitScope<'program>,
) -> Option<Vec<crate::source_state::static_applications::StaticMachineLifetimeBinding>> {
    use crate::source_state::static_applications::StaticMachineLifetimeBinding;
    use crate::source_state::type_identity::{
        AppliedTypeIdentityScope, LifetimeParameterIdentity,
        applied_lifetime_parameter_identity_with_supplier,
        apply_resolved_lifetime_parameter_identity, lifetime_parameter_identity,
        lifetime_parameter_name,
    };

    let projected_actual;
    let actual = if actual.declaration.symbol == required.declaration.symbol {
        actual
    } else if let Some(inherited) = actual.declaring_scope(program, required.declaration.symbol) {
        projected_actual = inherited;
        &projected_actual
    } else if let Some(base) = &required.declaration.refines {
        // An implementation selected for a transparent refinement conforms
        // to its base; the refinement's regions reach the base through
        // its written application.
        let base = required.refined_base_scope(program, base)?;
        return infer_owner_lifetime_bindings(program, owner, supplying_owner, &base, actual);
    } else {
        return Some(Vec::new());
    };
    let owner_declaration = program.lifetime_declaration_owner(owner);
    let mut bindings: Vec<(
        LifetimeParameterIdentity,
        LifetimeParameterIdentity,
        StaticMachineLifetimeBinding,
    )> = Vec::new();

    let mut record_match = |req_region: LifetimeParameterIdentity,
                            act_region: LifetimeParameterIdentity|
     -> Option<()> {
        if req_region.declaration != owner_declaration {
            return Some(());
        }
        let formal = lifetime_parameter_name(program, req_region)?;
        let argument = lifetime_parameter_name(program, act_region)?;
        if lifetime_parameter_identity(program, supplying_owner, argument.as_str())
            != Some(act_region)
        {
            return None;
        }
        if let Some((_, previous, _)) = bindings
            .iter()
            .find(|(existing, _, _)| *existing == req_region)
        {
            return (*previous == act_region).then_some(());
        }
        bindings.push((
            req_region,
            act_region,
            StaticMachineLifetimeBinding {
                parameter: formal.clone(),
                argument: argument.clone(),
            },
        ));
        Some(())
    };

    fn resolve_reference_lifetime(
        program: &TypedTrees,
        reference: TypeReferenceHandle,
        slot: usize,
        name: &str,
        fallback_owner: SymbolHandle,
        scopes: &[AppliedTypeIdentityScope<'_>],
    ) -> Option<LifetimeParameterIdentity> {
        let table = &program.type_reference_table;
        if let Some(region) = table
            .operand_lifetimes(reference)
            .get(slot)
            .copied()
            .filter(|region| region.declaration.is_valid())
        {
            return apply_resolved_lifetime_parameter_identity(program, region, scopes)
                .map(|(resolved, _)| resolved);
        }
        let operand_owner = table.operand_lifetime_owner(reference);
        let owner = if operand_owner.is_valid() {
            operand_owner
        } else {
            fallback_owner
        };
        applied_lifetime_parameter_identity_with_supplier(program, owner, name, scopes)
            .map(|(resolved, _)| resolved)
    }

    #[allow(clippy::too_many_arguments)]
    fn walk_type_pair(
        program: &TypedTrees,
        req_ref: TypeReferenceHandle,
        req_owner: SymbolHandle,
        req_scopes: &[AppliedTypeIdentityScope<'_>],
        act_ref: TypeReferenceHandle,
        act_owner: SymbolHandle,
        act_scopes: &[AppliedTypeIdentityScope<'_>],
        depth: usize,
        record: &mut impl FnMut(LifetimeParameterIdentity, LifetimeParameterIdentity) -> Option<()>,
    ) -> Option<()> {
        if depth >= 64
            || !program
                .type_reference_table
                .contains_type_reference(req_ref)
            || !program
                .type_reference_table
                .contains_type_reference(act_ref)
        {
            return Some(());
        }
        let req_node = program.type_reference_table.type_reference(req_ref);
        let act_node = program.type_reference_table.type_reference(act_ref);
        if let TypeReferenceNode::Constrained { base_type, .. } = req_node {
            return walk_type_pair(
                program,
                *base_type,
                req_owner,
                req_scopes,
                act_ref,
                act_owner,
                act_scopes,
                depth + 1,
                record,
            );
        }
        if let TypeReferenceNode::Constrained { base_type, .. } = act_node {
            return walk_type_pair(
                program,
                req_ref,
                req_owner,
                req_scopes,
                *base_type,
                act_owner,
                act_scopes,
                depth + 1,
                record,
            );
        }
        match (req_node, act_node) {
            (
                TypeReferenceNode::Reference {
                    lifetime: req_lt,
                    referee: req_inner,
                    ..
                },
                TypeReferenceNode::Reference {
                    lifetime: act_lt,
                    referee: act_inner,
                    ..
                },
            ) => {
                if let (Some(req_name), Some(act_name)) = (req_lt, act_lt)
                    && let Some(req_region) = resolve_reference_lifetime(
                        program,
                        req_ref,
                        0,
                        req_name.as_str(),
                        req_owner,
                        req_scopes,
                    )
                    && let Some(act_region) = resolve_reference_lifetime(
                        program,
                        act_ref,
                        0,
                        act_name.as_str(),
                        act_owner,
                        act_scopes,
                    )
                {
                    record(req_region, act_region)?;
                }
                walk_type_pair(
                    program,
                    *req_inner,
                    req_owner,
                    req_scopes,
                    *act_inner,
                    act_owner,
                    act_scopes,
                    depth + 1,
                    record,
                )
            }
            (
                TypeReferenceNode::Generic {
                    base_symbol: req_base,
                    lifetime_arguments: req_lts,
                    arguments: req_args,
                    ..
                },
                TypeReferenceNode::Generic {
                    base_symbol: act_base,
                    lifetime_arguments: act_lts,
                    arguments: act_args,
                    ..
                },
            ) if req_base == act_base && req_lts.len() == act_lts.len() => {
                for (slot, (req_name, act_name)) in req_lts.iter().zip(act_lts.iter()).enumerate() {
                    if let Some(req_region) = resolve_reference_lifetime(
                        program,
                        req_ref,
                        slot,
                        req_name.as_str(),
                        req_owner,
                        req_scopes,
                    ) && let Some(act_region) = resolve_reference_lifetime(
                        program,
                        act_ref,
                        slot,
                        act_name.as_str(),
                        act_owner,
                        act_scopes,
                    ) {
                        record(req_region, act_region)?;
                    }
                }
                let req_children = program
                    .type_reference_table
                    .type_reference_handles(*req_args);
                let act_children = program
                    .type_reference_table
                    .type_reference_handles(*act_args);
                if req_children.len() == act_children.len() {
                    for (&req_child, &act_child) in req_children.iter().zip(act_children.iter()) {
                        walk_type_pair(
                            program,
                            req_child,
                            req_owner,
                            req_scopes,
                            act_child,
                            act_owner,
                            act_scopes,
                            depth + 1,
                            record,
                        )?;
                    }
                }
                Some(())
            }
            (
                TypeReferenceNode::Slice {
                    element_type: req_el,
                },
                TypeReferenceNode::Slice {
                    element_type: act_el,
                },
            )
            | (
                TypeReferenceNode::FixedArray {
                    element_type: req_el,
                    ..
                },
                TypeReferenceNode::FixedArray {
                    element_type: act_el,
                    ..
                },
            ) => walk_type_pair(
                program,
                *req_el,
                req_owner,
                req_scopes,
                *act_el,
                act_owner,
                act_scopes,
                depth + 1,
                record,
            ),
            _ => Some(()),
        }
    }

    let ok = required.with_identity_scopes(program, |req_scopes| {
        actual.with_identity_scopes(program, |act_scopes| {
            for parameter in &required.declaration.lifetime_parameters {
                let (req_region, _) = applied_lifetime_parameter_identity_with_supplier(
                    program,
                    required.declaration.symbol,
                    parameter.as_str(),
                    req_scopes,
                )?;
                let (act_region, _) = applied_lifetime_parameter_identity_with_supplier(
                    program,
                    actual.declaration.symbol,
                    parameter.as_str(),
                    act_scopes,
                )?;
                record_match(req_region, act_region)?;
            }
            for parameter in program.trait_type_parameters(required.declaration) {
                let Some((req_ref, req_outer)) =
                    required.supplied_parameter_application(program, parameter.symbol)
                else {
                    continue;
                };
                if program.trait_argument_uses_index_value(&parameter.kind, req_ref) {
                    continue;
                }
                let Some((act_ref, act_outer)) =
                    actual.supplied_parameter_application(program, parameter.symbol)
                else {
                    continue;
                };
                walk_type_pair(
                    program,
                    req_ref,
                    required.argument_owner,
                    &req_scopes[..req_outer],
                    act_ref,
                    actual.argument_owner,
                    &act_scopes[..act_outer],
                    0,
                    &mut record_match,
                )?;
            }
            Some(())
        })
    });
    ok?;
    Some(
        bindings
            .into_iter()
            .map(|(_, _, binding)| binding)
            .collect(),
    )
}

#[allow(clippy::too_many_arguments)]
fn require_applied_implementation_schema<'program>(
    program: &'program TypedTrees,
    owner: SymbolHandle,
    parameter: SymbolHandle,
    conformance_symbol: SymbolHandle,
    reference: TypeReferenceHandle,
    supplying_owner: SymbolHandle,
    raw_required: &crate::source_state::trait_definition::AppliedTraitScope<'program>,
    earlier_bindings: &[(SymbolHandle, TypeReferenceHandle)],
    explicit_lifetimes: &[crate::source_state::static_applications::StaticMachineLifetimeBinding],
) -> Served<()> {
    let actual =
        crate::source_state::trait_definition::AppliedTraitScope::from_conformance_type_reference(
            program,
            reference,
            supplying_owner,
        )
        .ok_or_else(|| unserved("a static record operand lost its complete schema application"))?;
    let inferred_lifetimes;
    let lifetime_bindings = if explicit_lifetimes.is_empty() {
        let Some(inferred) =
            infer_owner_lifetime_bindings(program, owner, supplying_owner, raw_required, &actual)
        else {
            return Err(Stop::Rejected(conformance_schema_mismatch_message(
                program,
                parameter,
                conformance_symbol,
                raw_required,
            )));
        };
        inferred_lifetimes = inferred;
        inferred_lifetimes.as_slice()
    } else {
        explicit_lifetimes
    };
    let instantiated_required;
    let required = if !earlier_bindings.is_empty() || !lifetime_bindings.is_empty() {
        instantiated_required = raw_required
            .clone()
            .under_invocation(
                program,
                owner,
                supplying_owner,
                earlier_bindings,
                lifetime_bindings,
            )
            .ok_or_else(|| {
                Stop::Rejected(conformance_schema_mismatch_message(
                    program,
                    parameter,
                    conformance_symbol,
                    raw_required,
                ))
            })?;
        &instantiated_required
    } else {
        raw_required
    };
    if actual
        .matched_schema_scope(program, required, true)
        .is_none()
    {
        return Err(Stop::Rejected(conformance_schema_mismatch_message(
            program,
            parameter,
            conformance_symbol,
            required,
        )));
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn named_static_record(
    program: &TypedTrees,
    parameter: SymbolHandle,
    declared_type: TypeReferenceHandle,
    argument: &StaticMachineArgument,
    reference: TypeReferenceHandle,
    supplying_owner: SymbolHandle,
    earlier: &[Operand],
    explicit_lifetimes: &[crate::source_state::static_applications::StaticMachineLifetimeBinding],
) -> Served<StaticRecordSelection> {
    let applied = applied_implementation(program, argument);
    if (!only_a_name(program, argument) && applied.is_none())
        || argument.const_literal.is_some()
        || !program.symbols.symbols().nodes().is_valid(argument.symbol)
    {
        return Err(unserved(
            "a static record operand needs its exact named value",
        ));
    }
    let owner = program.symbols.get(parameter).parent;
    let raw_required = program
        .static_record_schema(declared_type, owner)
        .ok_or(unserved(
            "a static record parameter lost its exact declared schema",
        ))?;
    let earlier_bindings = earlier
        .iter()
        .filter_map(|operand| match &operand.value {
            StaticMachineBindingValue::Type(reference)
            | StaticMachineBindingValue::Const(reference) => reference
                .is_valid()
                .then_some((operand.parameter, *reference)),
            _ => None,
        })
        .collect::<Vec<_>>();
    let closed_schema = crate::source_state::domain::index_argument_is_closed_with_substitutions(
        program,
        declared_type,
        &earlier_bindings,
    );
    if let Some(conformance) = applied
        && !program.implementation_is_closed_value(conformance.symbol)
    {
        require_applied_implementation_schema(
            program,
            owner,
            parameter,
            conformance.symbol,
            reference,
            supplying_owner,
            &raw_required,
            &earlier_bindings,
            explicit_lifetimes,
        )?;
        return Ok(StaticRecordSelection::AppliedImplementation);
    }
    let inferred_lifetimes = if explicit_lifetimes.is_empty()
        && program.symbols.get(argument.symbol).kind == SymbolKind::TypeParameter
        && let Some(declaration) = program.data_type_parameter_by_symbol(argument.symbol)
        && let crate::source_state::data::TypeParameterKind::Const { type_reference } =
            declaration.kind
        && let Some(actual) = program
            .static_record_schema(type_reference, program.symbols.get(argument.symbol).parent)
    {
        infer_owner_lifetime_bindings(program, owner, supplying_owner, &raw_required, &actual)
            .unwrap_or_default()
    } else {
        Vec::new()
    };
    let lifetime_bindings = if explicit_lifetimes.is_empty() {
        inferred_lifetimes.as_slice()
    } else {
        explicit_lifetimes
    };
    let required = if !earlier_bindings.is_empty() || !lifetime_bindings.is_empty() {
        raw_required
            .clone()
            .under_invocation(
                program,
                owner,
                supplying_owner,
                &earlier_bindings,
                lifetime_bindings,
            )
            .unwrap_or(raw_required)
    } else {
        raw_required
    };
    selected_static_record(program, &required, argument.symbol, closed_schema).map_err(|stop| {
        match stop {
            Stop::Rejected(reason)
                if reason == "a static record operand has another declared schema"
                    && program.conformance_by_symbol(argument.symbol).is_some() =>
            {
                Stop::Rejected(conformance_schema_mismatch_message(
                    program,
                    parameter,
                    argument.symbol,
                    &required,
                ))
            }
            other => other,
        }
    })
}

fn selected_static_record(
    program: &TypedTrees,
    required: &crate::source_state::trait_definition::AppliedTraitScope<'_>,
    symbol: SymbolHandle,
    closed_schema: bool,
) -> Served<StaticRecordSelection> {
    if program.symbols.get(symbol).kind == SymbolKind::TypeParameter {
        let declaration = program
            .data_type_parameter_by_symbol(symbol)
            .ok_or(unserved("a forwarded static record has no declared binder"))?;
        let crate::source_state::data::TypeParameterKind::Const { type_reference } =
            declaration.kind
        else {
            return Err(unserved("a forwarded static record is not a const value"));
        };
        let actual = program
            .static_record_schema(type_reference, program.symbols.get(symbol).parent)
            .ok_or(unserved(
                "a forwarded static record lost its declared schema",
            ))?;
        if actual
            .matched_schema_scope(program, required, closed_schema)
            .is_none()
        {
            return Err(Stop::Rejected(
                "a forwarded static record has another declared schema".into(),
            ));
        }
        return Ok(StaticRecordSelection::Parameter(symbol));
    }
    match program.resolve_static_record_target(symbol, required, closed_schema) {
        Ok((target, _, _)) => Ok(StaticRecordSelection::Target(target)),
        Err(reason) => {
            if program
                .trait_definition_by_symbol(symbol)
                .is_some_and(|trait_| trait_.is_boundary)
                || program.conformance_by_symbol(symbol).is_some()
                || program.const_declaration_by_symbol(symbol).is_some()
            {
                Err(Stop::Rejected(reason))
            } else {
                Err(unserved(reason))
            }
        }
    }
}

/// Checks `[copy]` and `[linear]` multiplicity bounds on a type argument
/// (ownership.md, generics.md). Later closed-body checking only checks body
/// uses, not the declared contract callers rely on. Unbounded (affine) binders
/// accept any type.
pub fn type_argument_meets_bounds(
    program: &TypedTrees,
    binder: &crate::source_state::data::TypeParameter,
    reference: TypeReferenceHandle,
) -> Served<()> {
    use language_core::Multiplicity;
    let required = binder.bounds.multiplicity;
    if required == Multiplicity::Affine {
        return Ok(());
    }
    // Exclusive references carry a loan even when their referent is copyable.
    let actual = program.stored_value_multiplicity(reference);
    if actual == required {
        return Ok(());
    }
    let property = |multiplicity| match multiplicity {
        Multiplicity::Unrestricted => "`[copy]`",
        Multiplicity::Linear => "`[linear]`",
        Multiplicity::Affine => "neither `[copy]` nor `[linear]`",
    };
    Err(Stop::Rejected(format!(
        "type argument `{}` for `{}` has {} but the binder requires {}",
        program.display_type_reference(reference),
        program.symbols.name(binder.symbol),
        property(actual),
        property(required),
    )))
}

/// Resolves a type argument while preserving enclosing binders and scope;
/// code generation waits until static-argument closure succeeds.
pub fn named_type(
    program: &mut TypedTrees,
    argument: &StaticMachineArgument,
    supplying_owner: SymbolHandle,
) -> Served<TypeReferenceHandle> {
    if argument.type_reference.is_valid() {
        let reference = argument.type_reference;
        if !program
            .type_reference_table
            .contains_type_reference(reference)
        {
            return Err(unserved("a static type operand lost its retained type"));
        }
        match program.type_reference_table.type_reference(reference) {
            TypeReferenceNode::ConstExpression(_) => {
                return Err(unserved("a static type operand names a value"));
            }
            TypeReferenceNode::Named { symbol, .. }
                if program
                    .data_type_parameter_by_symbol(*symbol)
                    .is_some_and(|parameter| {
                        *symbol != argument.symbol || parameter.kind != TypeParameterKind::Type
                    }) =>
            {
                return Err(unserved(
                    "a static type operand changes its declared type binder",
                ));
            }
            TypeReferenceNode::Named { symbol, .. } => {
                require_written_lifetime_arity(program, argument, *symbol)?;
            }
            _ => {}
        }
        program
            .require_declared_application_operands(&[reference], supplying_owner)
            .map_err(unserved)?;
        let closed_view = data_applications::prepare(program, reference)
            .map_err(|reason| Stop::Rejected(format!("static type operand: {reason}")))?;
        if !closed_view && crate::source_state::domain::index_argument_is_closed(program, reference)
        {
            return Err(unserved(
                "a closed static type operand has no retained data view",
            ));
        }
        return Ok(reference);
    }
    let only_a_name = only_a_name(program, argument) && argument.const_literal.is_none();
    let symbol = argument.symbol;
    if !only_a_name || !symbol.is_valid() || !program.symbols.symbols().nodes().is_valid(symbol) {
        return Err(unserved(
            "a static type operand has no exact declaration name",
        ));
    }
    require_written_lifetime_arity(program, argument, symbol)?;
    let plain = match program.symbols.get(symbol).kind {
        SymbolKind::BuiltinType | SymbolKind::TypeParameter => true,
        SymbolKind::Data => program
            .unique_data_definition_by_symbol(symbol)
            .is_some_and(|data| {
                program.data_type_parameters(data).is_empty() && data.lifetime_parameters.is_empty()
            }),
        _ => false,
    };
    let Some(name) = argument.path.last().filter(|_| plain) else {
        return Err(unserved(
            "a static type operand names an unapplied data or lifetime parameter",
        ));
    };
    let reference = program
        .type_reference_table
        .insert(TypeReferenceNode::Named {
            symbol,
            name: name.clone(),
        });
    program
        .require_declared_application_operands(&[reference], supplying_owner)
        .map_err(unserved)?;
    Ok(reference)
}

/// Rejects borrow-carrying data type arguments written without lifetimes, such
/// as `forward::<Loan>` for `data Loan<'lender>` (lifetimes.md: named data
/// applications "must match the declaration's lifetime arity and use binders
/// declared in the lexical owner").
fn require_written_lifetime_arity(
    program: &TypedTrees,
    argument: &StaticMachineArgument,
    symbol: SymbolHandle,
) -> Served<()> {
    let Some(written) = argument.path.last() else {
        return Ok(());
    };
    let Some(definition) = program.unique_data_definition_by_symbol(symbol) else {
        return Ok(());
    };
    let count = definition.lifetime_parameters.len();
    if count == 0 {
        return Ok(());
    }
    let binders = definition
        .lifetime_parameters
        .iter()
        .map(|lifetime| format!("'{}", lifetime.as_str()))
        .collect::<Vec<_>>()
        .join(", ");
    let (arguments, binder) = if count == 1 {
        ("argument", "binder")
    } else {
        ("arguments", "binders")
    };
    Err(Stop::Rejected(format!(
        "type argument `{written}` supplies no lifetime arguments, but `{written}` takes \
         {count} lifetime {arguments}; write `{written}<{binders}>` with a lifetime {binder} \
         declared by the enclosing machine"
    )))
}

/// Records which parameter each static argument binds on `application`.
pub fn bind(
    program: &mut TypedTrees,
    application: StaticMachineApplicationHandle,
    operands: &[Operand],
) -> Served<()> {
    if operands.is_empty() {
        program
            .expression_table
            .set_static_machine_application_bindings(application, &[]);
        return Ok(());
    }
    let supplier = program
        .expression_table
        .static_machine_application(application)
        .lexical_owner;
    let bindings = operands
        .iter()
        .map(|operand| {
            Ok(StaticMachineBinding {
                parameter: operand.parameter,
                value: operand.supplied_value(program, supplier)?,
            })
        })
        .collect::<Served<Vec<_>>>()?;
    program
        .expression_table
        .set_static_machine_application_bindings(application, &bindings);
    Ok(())
}
