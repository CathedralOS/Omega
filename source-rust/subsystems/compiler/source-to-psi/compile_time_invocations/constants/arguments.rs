//! Evaluates expression const arguments (`Buffer<capacity()>`) the same way
//! as constant initializers, assigning each the canonical value typing gives a literal.
//!
//! Each expression is wrapped in a zero-argument machine, checked against its
//! parameter type, and executed; [`constant_arguments::settle_const_argument`]
//! writes the resulting value back onto the type argument.

use prepared_source::{PreparedValue, TargetInputs, ValueInputs};
use std::sync::Arc;
use typed_trees::constant_arguments;

use crate::source_state::TypedTrees;
use crate::source_state::constant_recipes::{
    ConstantExpressionContext, RetainedConstantPosition, RetainedConstantRecipe,
    retain_constant_recipes,
};
use crate::source_state::data::TypeParameterKind;
use crate::source_state::expression::ExpressionHandle;
use crate::source_state::references::DeclarationSelection;
use crate::source_state::types::{FixedArrayLength, TypeReferenceHandle, TypeReferenceNode};
use diagnostics::Diagnostic;
use symbols::SymbolHandle;

use super::super::demanded_values::{DemandedValues, JudgedCall, RoundDemand, RoundProgram};
use super::super::typed_invocation::TypedInvocationDeclaration;
use super::{decoded, insert};
use crate::compile_time_invocations::{
    InvocationTarget, PreparedBuildMachineProgram, SourceCompletionAccounting,
};

/// Static argument bound to an earlier parameter of the same application, used
/// to resolve dependent const parameter types (`<T, const N: T>` or
/// `<const M: u8, const N: u8 in At<M>>`).
#[derive(Clone)]
enum CarrierBinding {
    Integer(Arc<numeric_literals::IntegerLiteral>),
    TypeRef(TypeReferenceHandle),
    NamedSymbol(SymbolHandle),
}

/// Const argument expression waiting to be evaluated for a type or machine application.
struct Job {
    argument: TypeReferenceHandle,
    expression: ExpressionHandle,
    /// Declared parameter type before substituting sibling parameters.
    carrier: TypeReferenceHandle,
    /// Parameter bindings of the enclosing application used to resolve `carrier`.
    substitutions: Vec<(SymbolHandle, CarrierBinding)>,
    /// Demanded declaration containing the application; owns this evaluation.
    owner: SymbolHandle,
    /// Sorted declarations holding this application; each stays blocked until
    /// this argument evaluates.
    holders: Vec<SymbolHandle>,
    /// Symbols named by the expression, including called machines.
    roots: Vec<SymbolHandle>,
    /// Enclosing application and parameter name, if not an array extent.
    application: Option<(SymbolHandle, String)>,
}

impl Job {
    fn description(&self, program: &TypedTrees) -> String {
        match &self.application {
            Some((applied, parameter)) => {
                format!(
                    "const argument for `{parameter}` of `{}`",
                    program.symbols.name(*applied)
                )
            }
            None => "computed array extent".to_owned(),
        }
    }
}

/// Returns true if a closed data or fixed-array type has data/case `requires`
/// clauses or nested declared domains that need ordinary checked evaluation.
fn carrier_requires_predicate_check(
    program: &TypedTrees,
    reference: TypeReferenceHandle,
    visiting: &mut Vec<SymbolHandle>,
) -> bool {
    let types = &program.type_reference_table;
    if !types.contains_type_reference(reference) {
        return false;
    }
    if program
        .constant_domain_qualifications(reference)
        .is_some_and(|domains| !domains.is_empty())
    {
        return true;
    }
    let base = types.unconstrained_type_reference(reference);
    match types.type_reference(base) {
        TypeReferenceNode::FixedArray { element_type, .. } => {
            carrier_requires_predicate_check(program, *element_type, visiting)
        }
        TypeReferenceNode::Named { .. } | TypeReferenceNode::Generic { .. } => {
            let Some(data) = program.closed_data_definition(base) else {
                return false;
            };
            if visiting.contains(&data.symbol) {
                return false;
            }
            if !data.requires_facts.is_empty() {
                return true;
            }
            visiting.push(data.symbol);
            let requires = program
                .data_members(data)
                .iter()
                .any(|member| match member {
                    crate::source_state::data::DataMember::Field(field) => {
                        carrier_requires_predicate_check(program, field.type_reference, visiting)
                    }
                    crate::source_state::data::DataMember::Variant(variant) => {
                        !variant.requires_facts.is_empty()
                            || program.data_payload_fields(variant).iter().any(|field| {
                                carrier_requires_predicate_check(
                                    program,
                                    field.type_reference,
                                    visiting,
                                )
                            })
                    }
                });
            visiting.pop();
            requires
        }
        _ => false,
    }
}

/// Discovery only needs to know that all length inputs are bound. A closed
/// call may still be waiting for the same evaluation round as other extents.
fn array_length_is_bound(
    program: &TypedTrees,
    length: &FixedArrayLength,
    substitutions: &[(SymbolHandle, CarrierBinding)],
) -> bool {
    use crate::source_state::domain::{index_argument_is_closed, index_argument_is_in_scope};
    let closed = |binding: &CarrierBinding| match *binding {
        CarrierBinding::Integer(_) => true,
        CarrierBinding::TypeRef(argument) => index_argument_is_closed(program, argument),
        CarrierBinding::NamedSymbol(symbol) => {
            program.const_declaration_by_symbol(symbol).is_some()
        }
    };
    match *length {
        FixedArrayLength::ConstParameter { symbol, .. } => {
            program.const_declaration_by_symbol(symbol).is_some()
                || substitutions
                    .iter()
                    .any(|(parameter, binding)| *parameter == symbol && closed(binding))
        }
        FixedArrayLength::Expression(argument) => {
            if index_argument_is_closed(program, argument) {
                return true;
            }
            let bound = substitutions
                .iter()
                .filter_map(|(symbol, binding)| closed(binding).then_some(*symbol))
                .collect::<Vec<_>>();
            index_argument_is_in_scope(program, argument, &[], &[], &bound)
        }
        _ => false,
    }
}

/// Checks whether `carrier` (after unwrapping domains and applying
/// `substitutions`) is a supported closed const type: builtin integer, `bool`
/// (when `allow_aggregate`), closed fixed array of eligible elements, or closed
/// copyable `data` type.
///
/// Returns `Some(true)` if even bare literals require checked evaluation (for
/// declared domain membership or data/case/nested predicates).
fn resolved_const_carrier(
    program: &TypedTrees,
    carrier: TypeReferenceHandle,
    substitutions: &[(SymbolHandle, CarrierBinding)],
    allow_aggregate: bool,
) -> Option<bool> {
    let types = &program.type_reference_table;
    if !types.contains_type_reference(carrier) {
        return None;
    }
    let domains = program.constant_domain_qualifications(carrier)?;
    let has_declared_domains = !domains.is_empty();
    if has_declared_domains {
        let type_ref_subs: Vec<(SymbolHandle, TypeReferenceHandle)> = substitutions
            .iter()
            .filter_map(|&(param, ref binding)| match *binding {
                CarrierBinding::TypeRef(reference) => Some((param, reference)),
                CarrierBinding::NamedSymbol(_) | CarrierBinding::Integer(_) => None,
            })
            .collect();
        if !crate::source_state::domain::index_argument_is_closed_with_substitutions(
            program,
            carrier,
            &type_ref_subs,
        ) {
            return None;
        }
    }
    let base = types.unconstrained_type_reference(carrier);
    match types.type_reference(base) {
        TypeReferenceNode::Named { symbol, .. } => {
            if let Some((_, binding)) = substitutions.iter().find(|(param, _)| *param == *symbol) {
                return match *binding {
                    CarrierBinding::Integer(_) => None,
                    CarrierBinding::TypeRef(actual) => {
                        let inner = resolved_const_carrier(program, actual, &[], allow_aggregate)?;
                        Some(has_declared_domains || inner)
                    }
                    CarrierBinding::NamedSymbol(actual) => {
                        if !program.symbols.symbols().nodes().is_valid(actual)
                            || program.symbols.get(actual).kind
                                == symbols::SymbolKind::TypeParameter
                        {
                            return None;
                        }
                        if let Some(atom) = program.symbols.builtin_type_atom(actual) {
                            let eligible = matches!(atom, symbols::BuiltinTypeAtom::Integer(_))
                                || (allow_aggregate && atom == symbols::BuiltinTypeAtom::Bool);
                            return eligible.then_some(has_declared_domains);
                        }
                        if allow_aggregate
                            && let Some(named_ref) = types.find_named_type_reference(actual)
                            && crate::source_state::canonical_const_carrier_is_supported(
                                program, named_ref,
                            )
                        {
                            return Some(
                                has_declared_domains
                                    || carrier_requires_predicate_check(
                                        program,
                                        named_ref,
                                        &mut Vec::new(),
                                    ),
                            );
                        }
                        None
                    }
                };
            }
            if let Some(atom) = program.symbols.builtin_type_atom(*symbol) {
                let eligible = matches!(atom, symbols::BuiltinTypeAtom::Integer(_))
                    || (allow_aggregate && atom == symbols::BuiltinTypeAtom::Bool);
                return eligible.then_some(has_declared_domains);
            }
            if allow_aggregate
                && crate::source_state::canonical_const_carrier_is_supported(program, base)
            {
                return Some(
                    has_declared_domains
                        || carrier_requires_predicate_check(program, base, &mut Vec::new()),
                );
            }
            None
        }
        TypeReferenceNode::Generic { .. } if allow_aggregate => {
            if crate::source_state::canonical_const_carrier_is_supported(program, base) {
                Some(
                    has_declared_domains
                        || carrier_requires_predicate_check(program, base, &mut Vec::new()),
                )
            } else {
                None
            }
        }
        TypeReferenceNode::FixedArray {
            element_type,
            length,
        } if allow_aggregate => {
            if program.closed_fixed_array_length(base).is_none()
                && !array_length_is_bound(program, length, substitutions)
            {
                return None;
            }
            let element_requires =
                resolved_const_carrier(program, *element_type, substitutions, true)?;
            Some(has_declared_domains || element_requires)
        }
        _ => None,
    }
}

fn pending_argument(
    program: &TypedTrees,
    jobs: &mut Vec<Job>,
    argument: TypeReferenceHandle,
    carrier: TypeReferenceHandle,
    application: Option<(SymbolHandle, &str)>,
    substitutions: &[(SymbolHandle, CarrierBinding)],
) {
    let types = &program.type_reference_table;
    if !types.contains_type_reference(argument) {
        return;
    }
    let Some(requires_checked_evaluation) =
        resolved_const_carrier(program, carrier, substitutions, application.is_some())
    else {
        return;
    };
    let expression = match program.unevaluated_const_argument(argument) {
        Some(expression) => expression,
        None => {
            // A bare literal written for a domain-qualified or predicate-bearing
            // parameter has not been checked against that destination; judge it
            // through the ordinary checker so it is refused unless it satisfies
            // the declared domain and predicates.
            if requires_checked_evaluation
                && let TypeReferenceNode::ConstExpression(expression) =
                    *types.type_reference(argument)
                && !program
                    .expression_table
                    .materialization_source(expression)
                    .is_valid()
                && crate::source_state::domain::index_argument_is_closed(program, argument)
            {
                expression
            } else {
                return;
            }
        }
    };
    if program.pending_const_range_endpoints.contains(&expression)
        || program
            .constant_recipe_for_const_application(argument)
            .is_valid()
        || jobs.iter().any(|known| known.argument == argument)
    {
        return;
    }
    jobs.push(Job {
        argument,
        expression,
        carrier,
        substitutions: substitutions.to_vec(),
        owner: SymbolHandle::invalid(),
        holders: Vec::new(),
        roots: Vec::new(),
        application: application.map(|(symbol, parameter)| (symbol, parameter.to_owned())),
    });
}

fn callable_parameters(
    program: &TypedTrees,
    declaration: SymbolHandle,
) -> Option<Vec<crate::source_state::data::TypeParameter>> {
    if !program.symbols.symbols().nodes().is_valid(declaration) {
        return None;
    }
    if let Some(machine) = program
        .machine_by_symbol(declaration)
        .or_else(|| program.machine_holding_state(declaration))
    {
        return Some(program.machine_callable_parameters(machine));
    }
    if let Some((_, signature)) = program.trait_machine_signature(declaration) {
        return Some(
            program
                .tables
                .data_type_parameters
                .span_or_empty(signature.type_parameters)
                .to_vec(),
        );
    }
    if let Some(conformance) = program.conformance_by_symbol(declaration) {
        return Some(program.conformance_type_parameters(conformance).to_vec());
    }
    None
}

/// A copied array length may become a closed calculation when its record is
/// specialized. Bare integer operations use their operands' declared type,
/// including when the evaluator must reject overflow. Wholly anonymous
/// calculations receive the count's `u64` destination.
fn array_extent_carrier(
    program: &TypedTrees,
    expression: ExpressionHandle,
) -> Option<TypeReferenceHandle> {
    use crate::source_state::const_integer::Operators;
    use crate::source_state::expression::ExpressionNode;
    use typed_trees::{SubtreeEdges, SubtreeVisit};

    let carrier = program
        .expression_table
        .constructed_value_type_reference(expression);
    if program.contains_type_reference(carrier) {
        return Some(carrier);
    }

    let types = &program.type_reference_table;
    let mut operand_carrier = None;
    let unsupported = program.subtree_any(expression, SubtreeEdges::VALUES, |_, node| {
        let carrier = match node {
            ExpressionNode::Binary(binary) if Operators::WithQuotients.accepts(binary) => {
                return SubtreeVisit::Descend;
            }
            ExpressionNode::Integer(literal) => {
                let Some(landing) = literal.landing() else {
                    return SubtreeVisit::Prune;
                };
                let atom = crate::source_state::types::builtin_type_atom(landing.landed_type);
                program
                    .symbols
                    .builtin_atom_symbol(atom)
                    .map(|symbol| (symbol, landing.domain))
            }
            // A specialized signature can contain a copied expression with
            // no result type. Its captured constant still has an exact symbol.
            ExpressionNode::Name(path) => program
                .const_declaration_by_symbol(path.symbol)
                .and_then(|constant| {
                    let carrier = constant.declared_type;
                    let base = types.unconstrained_type_reference(carrier);
                    let symbol = types.type_head_symbol(base)?;
                    Some((symbol, types.arithmetic_domain(carrier)))
                }),
            _ => None,
        };
        let Some(carrier) = carrier else {
            return SubtreeVisit::Found;
        };
        if operand_carrier
            .replace(carrier)
            .is_some_and(|previous| previous != carrier)
        {
            return SubtreeVisit::Found;
        }
        SubtreeVisit::Prune
    });
    if unsupported {
        return None;
    }
    match operand_carrier {
        Some((symbol, domain)) => types.find_arithmetic_result_type_reference(symbol, domain),
        None => {
            let count = program
                .symbols
                .builtin_atom_symbol(symbols::BuiltinTypeAtom::U64)?;
            types.find_named_type_reference(count)
        }
    }
}

struct DemandedConstCollector<'a> {
    program: &'a TypedTrees,
    demanded: &'a DeclarationSelection,
    seen_types: arena::HandleSet<TypeReferenceNode>,
    seen_expressions: arena::HandleSet<crate::source_state::expression::ExpressionNode>,
    const_expressions: arena::HandleSet<TypeReferenceNode>,
    visited_types: Vec<TypeReferenceHandle>,
    visited_expressions: Vec<ExpressionHandle>,
    alias_applications: Vec<(SymbolHandle, arena::HandleSpan<TypeReferenceHandle>)>,
}

impl<'a> DemandedConstCollector<'a> {
    fn collect(program: &'a TypedTrees, demanded: &'a DeclarationSelection) -> Self {
        let mut collector = Self {
            program,
            demanded,
            seen_types: arena::HandleSet::new(),
            seen_expressions: arena::HandleSet::new(),
            const_expressions: arena::HandleSet::new(),
            visited_types: Vec::new(),
            visited_expressions: Vec::new(),
            alias_applications: Vec::new(),
        };
        crate::source_state::references::visit_program(program, &mut collector);
        collector
    }
}

impl Extend<SymbolHandle> for DemandedConstCollector<'_> {
    fn extend<T: IntoIterator<Item = SymbolHandle>>(&mut self, _: T) {}
}

impl crate::source_state::references::TypedReferences for DemandedConstCollector<'_> {
    fn collects_symbols(&self) -> bool {
        false
    }

    fn declaration(&mut self, symbol: SymbolHandle) -> bool {
        self.demanded
            .contains(self.program.refusal_declaration(symbol))
    }

    fn applied_data_members(&mut self, program: &TypedTrees, reference: TypeReferenceHandle) {
        if let Some(data) = program.data_application_definition(reference) {
            for field in program.data_member_fields(program.data_members(data)) {
                crate::source_state::references::visit_type_reference(
                    program,
                    self,
                    field.type_reference,
                );
            }
        }
    }

    fn type_alias_application(
        &mut self,
        _: &TypedTrees,
        application: &crate::source_state::type_aliases::TypeAliasApplication,
    ) -> bool {
        self.alias_applications
            .push((application.declaration, application.arguments));
        true
    }

    fn type_reference(&mut self, reference: TypeReferenceHandle) -> bool {
        if !self.seen_types.insert(reference) {
            return false;
        }
        if !self
            .program
            .type_reference_table
            .contains_type_reference(reference)
        {
            return true;
        }
        match self.program.type_reference_table.type_reference(reference) {
            TypeReferenceNode::ConstExpression(_) => {
                self.const_expressions.insert(reference);
            }
            TypeReferenceNode::FixedArray {
                length: FixedArrayLength::Expression(_),
                ..
            }
            | TypeReferenceNode::Generic { .. }
            | TypeReferenceNode::Constrained { .. } => {
                self.visited_types.push(reference);
            }
            _ => {}
        }
        true
    }

    fn expression(&mut self, expression: ExpressionHandle) -> bool {
        if !self.seen_expressions.insert(expression) {
            return false;
        }
        if self
            .program
            .expression_table
            .expression_is_valid(expression)
        {
            match self.program.expression_table.expression(expression) {
                crate::source_state::expression::ExpressionNode::Call(call)
                    if !call.machine_arguments.is_empty()
                        && !self
                            .program
                            .expression_table
                            .static_machine_application_is_valid(
                                call.authored_machine_application,
                            ) =>
                {
                    self.visited_expressions.push(expression);
                }
                crate::source_state::expression::ExpressionNode::Name(path)
                    if path.static_application.is_valid() =>
                {
                    self.visited_expressions.push(expression);
                }
                crate::source_state::expression::ExpressionNode::MachineValue(_)
                | crate::source_state::expression::ExpressionNode::Cast(_) => {
                    self.visited_expressions.push(expression);
                }
                _ => {}
            }
        }
        true
    }
}

/// Collects closed non-literal const argument expressions (plus bare literals
/// for domain-qualified or predicate-bearing parameters) whose resolved type
/// is eligible for checked evaluation. When `demanded` names a finite
/// declaration closure, restricts discovery to operands reachable from those
/// declarations.
fn pending(program: &TypedTrees, demanded: Option<&DeclarationSelection>) -> Vec<Job> {
    let mut selected = demanded
        .filter(|selection| selection.explicit_symbols().is_some())
        .map(|selection| DemandedConstCollector::collect(program, selection));
    if let Some(collector) = selected.as_mut() {
        if collector.const_expressions.is_empty() {
            return Vec::new();
        }
        if collector.visited_types.len() > 1 {
            collector
                .visited_types
                .sort_unstable_by_key(|handle| (handle.arena_index(), handle.generation()));
        }
        if collector.visited_expressions.len() > 1 {
            collector
                .visited_expressions
                .sort_unstable_by_key(|handle| (handle.arena_index(), handle.generation()));
        }
    }
    let selected = selected.as_ref();
    let mut found = Vec::new();
    let mut array_arguments = Vec::new();
    let mut generic_arguments = Vec::new();
    let expression = |argument: &TypeReferenceHandle| {
        if let Some(collector) = selected
            && !collector.const_expressions.contains(argument)
        {
            return None;
        }
        match program.type_reference_table.type_reference(*argument) {
            TypeReferenceNode::ConstExpression(expression) => Some(*expression),
            _ => None,
        }
    };
    let has_expression = |arguments: &[TypeReferenceHandle]| {
        arguments
            .iter()
            .any(|argument| expression(argument).is_some())
    };
    let mut collect_with_extra =
        |declaration: SymbolHandle,
         parameters: arena::RootRows<'_, crate::source_state::data::TypeParameter>,
         arguments: &[TypeReferenceHandle],
         extra_substitutions: &[(SymbolHandle, CarrierBinding)]| {
            if parameters.len() != arguments.len() {
                return;
            }
            let mut substitutions =
                Vec::with_capacity(extra_substitutions.len() + parameters.len());
            substitutions.extend_from_slice(extra_substitutions);
            substitutions.extend(
                parameters
                    .iter()
                    .zip(arguments)
                    .map(|(parameter, &argument)| {
                        (parameter.symbol, CarrierBinding::TypeRef(argument))
                    }),
            );
            for (parameter, argument) in parameters.iter().zip(arguments) {
                if let TypeParameterKind::Const { type_reference }
                | TypeParameterKind::Value { type_reference } = parameter.kind
                    && expression(argument).is_some()
                {
                    generic_arguments.push(*argument);
                    pending_argument(
                        program,
                        &mut found,
                        *argument,
                        type_reference,
                        Some((declaration, parameter.name.as_str())),
                        &substitutions,
                    );
                }
            }
        };
    let mut visit_type_node = |node: &TypeReferenceNode| match node {
        TypeReferenceNode::FixedArray {
            length: FixedArrayLength::Expression(argument),
            ..
        } => {
            if let Some(expression) = expression(argument) {
                array_arguments.push((*argument, expression));
            }
        }
        TypeReferenceNode::Generic {
            base_symbol,
            arguments,
            ..
        } => {
            let arguments = program
                .type_reference_table
                .type_reference_handles(*arguments);
            if has_expression(arguments) && program.symbols.symbols().nodes().is_valid(*base_symbol)
            {
                let builtin = program.integer_family_parameter(*base_symbol);
                let parameters = match builtin.as_ref() {
                    Some(parameter) => arena::RootRows::from_slice(std::slice::from_ref(parameter)),
                    None => program.declaration_type_parameters(*base_symbol),
                };
                collect_with_extra(*base_symbol, parameters, arguments, &[]);
            }
        }
        TypeReferenceNode::Constrained {
            base_type,
            constraints,
        } => {
            for constraint in program.type_reference_table.constraints(*constraints) {
                if let crate::source_state::types::TypeConstraintNode::Domain(domain) = constraint
                    && domain.subject
                        == crate::source_state::types::DomainConstraintSubject::Declared
                    && has_expression(&domain.arguments)
                    && let Some(definition) = program.domain_definition(domain.symbol)
                {
                    let all_params = program.domain_type_parameters(definition);
                    let index_params =
                        crate::source_state::domain::index_parameters(program, definition);
                    let extra_buf;
                    let extra: &[(SymbolHandle, CarrierBinding)] = if all_params.len()
                        == index_params.len() + 1
                    {
                        extra_buf = [(all_params[0].symbol, CarrierBinding::TypeRef(*base_type))];
                        &extra_buf[..]
                    } else {
                        &[]
                    };
                    collect_with_extra(domain.symbol, index_params, &domain.arguments, extra);
                }
            }
        }
        _ => {}
    };
    if let Some(collector) = selected {
        for &handle in &collector.visited_types {
            visit_type_node(program.type_reference_table.type_reference(handle));
        }
    } else {
        for (_, node) in program.type_reference_table.type_reference_rows() {
            visit_type_node(node);
        }
    }
    drop(visit_type_node);
    if let Some(collector) = selected {
        for &(declaration, arguments) in &collector.alias_applications {
            let arguments = program
                .type_reference_table
                .type_reference_handles(arguments);
            if has_expression(arguments) && program.symbols.symbols().nodes().is_valid(declaration)
            {
                let builtin = program.integer_family_parameter(declaration);
                let parameters = match builtin.as_ref() {
                    Some(parameter) => arena::RootRows::from_slice(std::slice::from_ref(parameter)),
                    None => program.declaration_type_parameters(declaration),
                };
                collect_with_extra(declaration, parameters, arguments, &[]);
            }
        }
    }
    // A conformance or an inherited requirement owns its argument list
    // directly. Those applications need the same values as a generic type.
    let mut trait_arguments = |symbol, arguments: &[TypeReferenceHandle]| {
        if has_expression(arguments)
            && let Some(declaration) = program.trait_definition_by_symbol(symbol)
        {
            collect_with_extra(
                symbol,
                program.trait_type_parameters(declaration),
                arguments,
                &[],
            );
        }
    };
    for implementation in program.conformances() {
        if demanded.is_some_and(|selection| {
            !selection.contains(program.refusal_declaration(implementation.symbol))
        }) {
            continue;
        }
        trait_arguments(
            implementation.trait_symbol,
            program
                .type_reference_table
                .type_reference_handles(implementation.arguments),
        );
    }
    for declaration in program.traits() {
        if demanded.is_some_and(|selection| {
            !selection.contains(program.refusal_declaration(declaration.symbol))
        }) {
            continue;
        }
        for parent in declaration
            .refines
            .iter()
            .chain(program.trait_requirements(declaration))
        {
            trait_arguments(
                parent.symbol,
                program
                    .type_reference_table
                    .type_reference_handles(parent.arguments),
            );
        }
    }
    for machine in program.machines() {
        if demanded.is_some_and(|selection| {
            !selection.contains(program.refusal_declaration(machine.symbol))
        }) {
            continue;
        }
        for edge in program.machine_trait_conformances(machine) {
            trait_arguments(
                edge.symbol,
                program
                    .type_reference_table
                    .type_reference_handles(edge.arguments),
            );
        }
    }
    for (_, parameter) in program.data_type_parameters.iter() {
        if let TypeParameterKind::Machine {
            contract:
                crate::source_state::data::MachineParameterContract::Nominal {
                    receiving_trait,
                    receiving_arguments,
                    trait_definition,
                    trait_arguments: declaring_arguments,
                    ..
                },
        } = &parameter.kind
        {
            trait_arguments(*receiving_trait, receiving_arguments);
            trait_arguments(*trait_definition, declaring_arguments);
        }
    }
    drop(trait_arguments);
    // Both statement and expression calls retain their authored arguments in
    // this table. Visit each tuple once, including nested machine applications.
    // Inline selections without a table entry still live on their operands.
    use crate::source_state::expression::StaticMachineArgument;
    type Application<'a> = (SymbolHandle, &'a [StaticMachineArgument]);
    fn visit_static_arg<'a>(
        program: &'a TypedTrees,
        selected: Option<&DemandedConstCollector<'_>>,
        current: &'a StaticMachineArgument,
        queue: &mut Vec<Application<'a>>,
    ) {
        if let Some(application) = &current.application {
            visit_application(
                program,
                selected,
                current.symbol,
                &application.arguments,
                queue,
            );
            if let Some(member) = program.expression_table.static_member(application.member) {
                visit_static_arg(program, selected, member, queue);
            }
        }
    }
    fn visit_application<'a>(
        program: &'a TypedTrees,
        selected: Option<&DemandedConstCollector<'_>>,
        declaration: SymbolHandle,
        args: &'a [StaticMachineArgument],
        queue: &mut Vec<Application<'a>>,
    ) {
        if args.iter().any(|arg| {
            arg.type_reference.is_valid()
                && selected.is_none_or(|collector| {
                    collector.const_expressions.contains(&arg.type_reference)
                })
                && matches!(
                    program
                        .type_reference_table
                        .type_reference(arg.type_reference),
                    TypeReferenceNode::ConstExpression(_)
                )
        }) {
            queue.push((declaration, args));
        }
        for arg in args {
            visit_static_arg(program, selected, arg, queue);
        }
    }
    let mut pending_static_apps = Vec::new();
    for (handle, app) in program.expression_table.static_machine_applications() {
        let declaration = if app.binding_declaration.is_valid() {
            app.binding_declaration
        } else {
            app.registration_operation
        };
        visit_application(
            program,
            selected,
            declaration,
            program
                .expression_table
                .static_machine_application_arguments(handle),
            &mut pending_static_apps,
        );
    }
    let mut visit_expression_entry = |handle: ExpressionHandle| {
        let node = program.expression_table.expression(handle);
        match node {
            crate::source_state::expression::ExpressionNode::Call(call)
                if !call.machine_arguments.is_empty()
                    && !program
                        .expression_table
                        .static_machine_application_is_valid(call.authored_machine_application) =>
            {
                visit_application(
                    program,
                    selected,
                    call.target_symbol,
                    &call.machine_arguments,
                    &mut pending_static_apps,
                );
            }
            crate::source_state::expression::ExpressionNode::Name(path)
                if path.static_application.is_valid() =>
            {
                if let Some(selected_member) = program
                    .expression_table
                    .static_member(path.static_application)
                {
                    visit_static_arg(program, selected, selected_member, &mut pending_static_apps);
                }
            }
            crate::source_state::expression::ExpressionNode::MachineValue(value) => {
                visit_static_arg(program, selected, &value.selected, &mut pending_static_apps);
            }
            crate::source_state::expression::ExpressionNode::Cast(cast) => {
                let mut collect_domain = |symbol, identity, argument_span| {
                    let arguments = program
                        .type_reference_table
                        .type_reference_handles(argument_span);
                    if !has_expression(arguments) {
                        return;
                    }
                    let Some(definition) = program.domain_definition(symbol) else {
                        return;
                    };
                    let all_params = program.domain_type_parameters(definition);
                    let index_params =
                        crate::source_state::domain::index_parameters(program, definition);
                    let extra_buf;
                    let extra: &[(SymbolHandle, CarrierBinding)] = if all_params.len()
                        == index_params.len() + 1
                    {
                        let carrier = program
                            .domain_arguments_for_instance(symbol, identity)
                            .and_then(|retained| retained.first().copied())
                            .or_else(|| {
                                let base = if cast.operand_type.is_valid() {
                                    cast.operand_type
                                } else {
                                    cast.result_type
                                };
                                base.is_valid().then(|| {
                                    program
                                        .type_reference_table
                                        .unconstrained_type_reference(base)
                                })
                            });
                        if let Some(carrier) = carrier {
                            extra_buf = [(all_params[0].symbol, CarrierBinding::TypeRef(carrier))];
                            &extra_buf[..]
                        } else {
                            &[]
                        }
                    } else {
                        &[]
                    };
                    collect_with_extra(symbol, index_params, arguments, extra);
                };
                collect_domain(
                    cast.semantic_domain_symbol,
                    cast.semantic_domain_id,
                    cast.semantic_domain_arguments,
                );
                if let Some(plan) = program.expression_table.resolved_domain_cast(handle) {
                    for entry in plan.added_domains.iter().chain(&plan.removed_domains) {
                        collect_domain(entry.symbol, entry.semantic_id, entry.arguments);
                    }
                }
            }
            _ => {}
        }
    };
    if let Some(collector) = selected {
        for &handle in &collector.visited_expressions {
            visit_expression_entry(handle);
        }
    } else {
        for (handle, _) in program.expression_table.expression_entries() {
            visit_expression_entry(handle);
        }
    }
    drop(visit_expression_entry);
    for (declaration, static_args) in pending_static_apps {
        let Some(parameters) = callable_parameters(program, declaration) else {
            continue;
        };
        if parameters.len() != static_args.len() {
            continue;
        }
        let substitutions: Vec<(SymbolHandle, CarrierBinding)> = parameters
            .iter()
            .zip(static_args)
            .filter_map(|(parameter, arg)| {
                // A bare integer can be stored solely on the operand. Land it
                // on the declared scalar type before using it in another binder.
                if !arg.type_reference.is_valid()
                    && arg.const_literal.is_some()
                    && let TypeParameterKind::Const { type_reference }
                    | TypeParameterKind::Value { type_reference } = parameter.kind
                    && let Ok(crate::source_state::expression::ExpressionNode::Integer(value)) =
                        program.prepare_callable_scalar_argument_for_carrier(type_reference, arg)
                {
                    return Some((parameter.symbol, CarrierBinding::Integer(Arc::new(value))));
                }
                if arg.type_reference.is_valid() {
                    Some((
                        parameter.symbol,
                        CarrierBinding::TypeRef(arg.type_reference),
                    ))
                } else if arg.symbol.is_valid() {
                    Some((parameter.symbol, CarrierBinding::NamedSymbol(arg.symbol)))
                } else {
                    None
                }
            })
            .collect();
        for (parameter, arg) in parameters.iter().zip(static_args) {
            if let TypeParameterKind::Const { type_reference }
            | TypeParameterKind::Value { type_reference } = parameter.kind
                && arg.type_reference.is_valid()
                && expression(&arg.type_reference).is_some()
            {
                generic_arguments.push(arg.type_reference);
                pending_argument(
                    program,
                    &mut found,
                    arg.type_reference,
                    type_reference,
                    Some((declaration, parameter.name.as_str())),
                    &substitutions,
                );
            }
        }
    }
    // Array extents from a generic argument keep that parameter's declared
    // type; only written array expressions supply their own.
    if !array_arguments.is_empty() {
        let coordinate =
            |argument: TypeReferenceHandle| (argument.arena_index(), argument.generation());
        if generic_arguments.len() > 1 {
            generic_arguments.sort_unstable_by_key(|&argument| coordinate(argument));
        }
        for (argument, expression) in array_arguments {
            if generic_arguments
                .binary_search_by_key(&coordinate(argument), |&argument| coordinate(argument))
                .is_err()
                && let Some(carrier) = array_extent_carrier(program, expression)
            {
                pending_argument(program, &mut found, argument, carrier, None, &[]);
            }
        }
    }
    found
}

/// The symbols an expression names, with the machines it calls.
#[derive(Default)]
struct Named(Vec<SymbolHandle>);
impl Extend<SymbolHandle> for Named {
    fn extend<T: IntoIterator<Item = SymbolHandle>>(&mut self, symbols: T) {
        self.0.extend(symbols);
    }
}
impl crate::source_state::references::TypedReferences for Named {
    fn derived_declaration_references(&self) -> bool {
        false
    }
    fn callable_use(&mut self, symbol: SymbolHandle) {
        self.0.push(symbol);
    }
}

/// Resolves `job.carrier` by substituting any parameters of the enclosing
/// application (`<T, const N: T>` or `<const M: u8, const N: u8 in At<M>>`).
fn resolve_job_carrier(program: &mut TypedTrees, job: &Job) -> Result<TypeReferenceHandle, String> {
    let Some((applied, _)) = &job.application else {
        return Ok(job.carrier);
    };
    if job.substitutions.is_empty() {
        return Ok(job.carrier);
    }
    let substitutions: Vec<(SymbolHandle, TypeReferenceHandle)> = job
        .substitutions
        .iter()
        .map(|&(param, ref binding)| match *binding {
            CarrierBinding::Integer(ref literal) => {
                let expression = program.expression_table.insert(
                    crate::source_state::expression::ExpressionNode::Integer(
                        literal.as_ref().clone(),
                    ),
                );
                (
                    param,
                    program
                        .type_reference_table
                        .insert(TypeReferenceNode::ConstExpression(expression)),
                )
            }
            CarrierBinding::TypeRef(reference) => (param, reference),
            CarrierBinding::NamedSymbol(symbol) => {
                let name =
                    crate::source_state::name::Identifier::generated(program.symbols.name(symbol));
                let reference = program
                    .type_reference_table
                    .insert(TypeReferenceNode::Named { symbol, name });
                (param, reference)
            }
        })
        .collect();
    program
        .substitute_type_parameters(job.carrier, *applied, &substitutions)
        .map_err(str::to_owned)
}

/// The zero-argument machine whose value is `job`'s expression, added to
/// `probe`: `machine @const-argument<..>() -> Carrier { expression }`.
fn entry(probe: &mut TypedTrees, job: &Job) -> Result<SymbolHandle, String> {
    let name = match &job.application {
        Some((applied, parameter)) => format!(
            "@const-argument<{}::{parameter}>",
            probe.symbols.display_path(*applied, "::"),
        ),
        None => format!(
            "@array-extent<{}::{}>",
            probe.symbols.display_path(job.owner, "::"),
            probe
                .expression_table
                .source_span(job.expression)
                .span
                .start
        ),
    };
    let carrier = resolve_job_carrier(probe, job)?;
    let mut current = probe
        .type_reference_table
        .unconstrained_type_reference(carrier);
    while let TypeReferenceNode::FixedArray { element_type, .. } =
        probe.type_reference_table.type_reference(current)
    {
        if probe.closed_fixed_array_length(current).is_none() {
            return Err(
                "the declared array length did not evaluate to a nonnegative integer".into(),
            );
        }
        current = probe
            .type_reference_table
            .unconstrained_type_reference(*element_type);
    }
    TypedInvocationDeclaration::new(probe, job.owner, &name)
        .define(probe, carrier, Vec::new())
        .return_expression(probe, job.expression)
}

/// Every const argument written as an expression in a declaration the
/// request demands, with the inputs stage 04 prepares for each.
pub(in super::super) struct Arguments<'input> {
    providers: crate::compile_time_invocations::ConstantProviderInputs<'input>,
    jobs: Vec<Job>,
    values: Vec<ValueInputs>,
    /// The program the current round judges its arguments in, when it has
    /// more than one.
    round: Option<ArgumentRound>,
}

/// One copy of a round's program holding the generated entry of every
/// argument the round evaluates (`entry`). The callers of their calls are
/// frozen together in it.
struct ArgumentRound {
    number: usize,
    program: PreparedBuildMachineProgram,
    /// Each argument's generated entry, by its value number.
    entries: Vec<(usize, SymbolHandle)>,
}

impl<'input> Arguments<'input> {
    pub(in super::super) fn demanded(
        program: &TypedTrees,
        demanded: &DeclarationSelection,
        providers: crate::compile_time_invocations::ConstantProviderInputs<'input>,
    ) -> Self {
        let found = pending(program, Some(demanded));
        if found.is_empty() {
            return Self {
                providers,
                jobs: Vec::new(),
                values: Vec::new(),
                round: None,
            };
        }
        let owners = crate::source_state::references::collect_program_operand_owners(program);
        let jobs = found
            .into_iter()
            .filter_map(|job| {
                let mut holders = Vec::new();
                let mut owner = None;
                for candidate in owners
                    .type_owners(job.argument)
                    .filter(|candidate| candidate.is_valid())
                {
                    let decl = program.refusal_declaration(candidate);
                    insert(&mut holders, decl);
                    if owner.is_none() && demanded.contains(decl) {
                        owner = Some(decl);
                    }
                }
                // The application is its declaration's to carry; an argument no
                // demanded declaration holds is not asked for by this request.
                let owner = owner?;
                let mut named = Named::default();
                crate::source_state::references::visit_expression(
                    program,
                    &mut named,
                    job.expression,
                );
                crate::source_state::references::visit_type_reference(
                    program,
                    &mut named,
                    job.carrier,
                );
                for (_, binding) in &job.substitutions {
                    match *binding {
                        CarrierBinding::Integer(_) => {}
                        CarrierBinding::TypeRef(reference) => {
                            crate::source_state::references::visit_type_reference(
                                program, &mut named, reference,
                            );
                        }
                        CarrierBinding::NamedSymbol(symbol) => {
                            named.0.push(symbol);
                        }
                    }
                }
                Some(Job {
                    owner,
                    holders,
                    roots: named.0,
                    ..job
                })
            })
            .collect::<Vec<_>>();
        let values = jobs
            .iter()
            .map(|job| {
                ValueInputs::new(
                    program,
                    PreparedValue::StaticArgument {
                        owner: job.owner,
                        site: job.argument,
                        expression: job.expression,
                        carrier: job.carrier,
                    },
                    Vec::new(),
                    TargetInputs::None,
                )
            })
            .collect();
        Self {
            providers,
            jobs,
            values,
            round: None,
        }
    }

    pub(in super::super) fn into_inputs(self) -> Vec<ValueInputs> {
        self.values
    }

    fn evaluate_job(
        &mut self,
        value: usize,
        round: &RoundProgram,
        program: &mut TypedTrees,
        accounting: &mut SourceCompletionAccounting,
    ) -> Result<(), String> {
        let job = &self.jobs[value];
        if super::request_references(program, job.expression).uses_native_code_layout(program) {
            return Err(super::LATE_NATIVE_CODE_LAYOUT_ERROR.to_owned());
        }
        let shared = self
            .round
            .as_ref()
            .filter(|shared| shared.number == round.number())
            .and_then(|shared| {
                let (_, entry) = shared.entries.iter().find(|(owner, _)| *owner == value)?;
                let plan = shared.program.plan_entry(job.owner, *entry, &[]).ok()?;
                shared.program.judge_shared(&plan)
            });
        // Without a shared caller, or when the shared judgment fails, the
        // argument is judged in a copy holding only its own entry, so its
        // refusal is the one it gets alone.
        let mut invocation = match shared {
            Some(invocation) => invocation,
            None => {
                let mut probe = TypedTrees::clone(round.source());
                let entry = entry(&mut probe, job)?;
                let prepared = round.calls().extended_to(Arc::new(probe));
                prepared.entry(job.owner, entry, &[])?
            }
        };
        let dispatch = super::providers::bind(
            &job.description(program),
            round.calls(),
            &mut invocation,
            self.providers,
        )
        .map_err(|errors| diagnostics::join_messages(&errors))?;
        let module = invocation.accepted().module();
        use crate::compile_time_invocations::PreparedBuildMachineEntry;
        if job.application.is_none()
            && (PreparedBuildMachineEntry::uses_target_layout(module)
                || matches!(
                    dispatch,
                    super::providers::Dispatch::AwaitingTarget
                        | super::providers::Dispatch::Selected {
                            varies_across_build: true,
                            ..
                        }
                ))
        {
            let symbol = self::entry(program, job)?;
            let contexts =
                program
                    .constant_expression_contexts
                    .insert_many([ConstantExpressionContext {
                        owner: job.owner,
                        result_type: job.carrier,
                        evaluation_entry: symbol,
                        evaluation_expression: job.expression,
                    }]);
            let source_span = program.expression_table.source_span(job.expression);
            retain_constant_recipes(
                program,
                [RetainedConstantRecipe {
                    position: RetainedConstantPosition::ConstApplication {
                        site: job.argument,
                        root: job.expression,
                    },
                    contexts,
                    machine: job.owner,
                    source_span,
                    ..Default::default()
                }],
            );
            self.values[value].targets = TargetInputs::Deferred;
            return Ok(());
        }
        let result = invocation.invoke_recorded(
            InvocationTarget {
                name: dispatch.target(),
                layout_target: None,
                carrier_layout: None,
                address_model: None,
            },
            accounting,
        )?;
        let carrier = resolve_job_carrier(program, job)?;
        let value = decoded(program, carrier, &result)?;
        let base_carrier = if program
            .constant_domain_qualifications(carrier)
            .is_some_and(|domains| !domains.is_empty())
        {
            program
                .type_reference_table
                .unconstrained_type_reference(carrier)
        } else {
            carrier
        };
        let (literal, plan) = program
            .materialize_canonical_const_value_with_plan(base_carrier, &value)
            .ok_or("evaluated argument does not match its declared type")?;
        constant_arguments::settle_const_argument(program, job.argument, literal)?;
        if let TypeReferenceNode::ConstExpression(settled) =
            *program.type_reference_table.type_reference(job.argument)
        {
            if let Some(plan) = plan {
                program
                    .expression_table
                    .set_resolved_domain_cast(settled, plan);
            }
            program
                .expression_table
                .set_constructed_value_type_reference(settled, base_carrier);
        }
        Ok(())
    }
}

impl DemandedValues for Arguments<'_> {
    fn len(&self) -> usize {
        self.jobs.len()
    }

    fn holders(&self, value: usize) -> &[SymbolHandle] {
        &self.jobs[value].holders
    }

    fn roots(&self, value: usize) -> &[SymbolHandle] {
        &self.jobs[value].roots
    }

    fn direct_dependencies(&self, program: &TypedTrees, add: &mut dyn FnMut(usize, usize)) {
        // Even a length with a known numeric value (such as 1 + 1) can
        // still need checked evaluation before it appears in the argument's
        // return type. Only link expressions demanded in this request.
        let types = &program.type_reference_table;
        let key = |handle: TypeReferenceHandle| (handle.arena_index(), handle.generation());
        let mut positions = None;
        for (reader, job) in self.jobs.iter().enumerate() {
            let mut carrier = types.unconstrained_type_reference(job.carrier);
            // In <T, const A: T> the array is written at the call site.
            if let TypeReferenceNode::Named { symbol, .. } = types.type_reference(carrier)
                && let Some((_, CarrierBinding::TypeRef(actual))) =
                    job.substitutions.iter().find(|(param, _)| param == symbol)
            {
                carrier = types.unconstrained_type_reference(*actual);
            }
            if !matches!(
                types.type_reference(carrier),
                TypeReferenceNode::FixedArray { .. }
            ) {
                continue;
            }
            // An extent can read an expression in the declaration (width())
            // or a sibling binding supplied at this call (N in N + 1).
            let inputs = crate::source_state::references::type_reference_inputs(program, carrier);
            let supplied = job.substitutions.iter().filter_map(|(parameter, binding)| {
                if let CarrierBinding::TypeRef(reference) = binding
                    && inputs.symbols.contains(parameter)
                {
                    Some(*reference)
                } else {
                    None
                }
            });
            for argument in inputs.types.into_iter().chain(supplied) {
                if !matches!(
                    types.type_reference(argument),
                    TypeReferenceNode::ConstExpression(_)
                ) {
                    continue;
                }
                let positions = positions.get_or_insert_with(|| {
                    let mut rows: Vec<_> = self
                        .jobs
                        .iter()
                        .enumerate()
                        .map(|(position, job)| (key(job.argument), position))
                        .collect();
                    rows.sort_unstable();
                    rows
                });
                if let Ok(index) = positions.binary_search_by_key(&key(argument), |row| row.0) {
                    add(reader, positions[index].1);
                }
            }
        }
    }

    /// Adds every argument of the round to one copy of its program and
    /// freezes their callers together there. The calls are not judged in
    /// the round's own program, so this kind names none to it.
    fn plan_round(
        &mut self,
        values: &mut [RoundDemand],
        round: &RoundProgram,
        _program: &TypedTrees,
    ) {
        self.round = None;
        if values.len() < 2 {
            return;
        }
        let mut probe = TypedTrees::clone(round.source());
        let mut entries = Vec::with_capacity(values.len());
        for demand in values {
            let value = demand.value;
            // A failed entry can leave part of a declaration in the copy, so
            // every argument of the round is then judged alone.
            let Ok(symbol) = entry(&mut probe, &self.jobs[value]) else {
                return;
            };
            entries.push((value, symbol));
        }
        let mut program = round.calls().extended_to(Arc::new(probe));
        let plans = entries
            .iter()
            .filter_map(|&(value, symbol)| {
                program.plan_entry(self.jobs[value].owner, symbol, &[]).ok()
            })
            .collect::<Vec<_>>();
        program.share_round_calls(plans);
        self.round = Some(ArgumentRound {
            number: round.number(),
            program,
            entries,
        });
    }

    fn reaches(&mut self, program: &TypedTrees, value: usize, reached: &[SymbolHandle]) {
        self.values[value].constants = reached
            .iter()
            .copied()
            .filter(|&symbol| program.symbols.get(symbol).kind == symbols::SymbolKind::Const)
            .collect();
    }

    fn description(&self, program: &TypedTrees, value: usize) -> String {
        let job = &self.jobs[value];
        format!(
            "the {} in `{}`",
            job.description(program),
            program.symbols.name(job.owner)
        )
    }

    fn source_span(&self, program: &TypedTrees, value: usize) -> Option<source_text::SourceSpan> {
        Some(
            program
                .expression_table
                .source_span(self.jobs[value].expression),
        )
    }

    /// The holders carry a type-expression or array-extent row until the
    /// argument settles, and a later value may read them.
    fn serves_recorded_requests(&self) -> bool {
        true
    }

    fn evaluate(
        &mut self,
        value: usize,
        round: &RoundProgram,
        _judged: Option<JudgedCall<'_>>,
        program: &mut TypedTrees,
        accounting: &mut SourceCompletionAccounting,
    ) -> Result<(), Vec<Diagnostic>> {
        self.evaluate_job(value, round, program, accounting)
            .map_err(|reason| {
                let job = &self.jobs[value];
                vec![
                    Diagnostic::error(format!("{}: {reason}", job.description(program)))
                        .with_refusal_kind(
                            diagnostics::DriverRefusalKind::ConstArgumentEvaluationFailed,
                        )
                        .with_source_span(program.expression_table.source_span(job.expression)),
                ]
            })
    }
}
