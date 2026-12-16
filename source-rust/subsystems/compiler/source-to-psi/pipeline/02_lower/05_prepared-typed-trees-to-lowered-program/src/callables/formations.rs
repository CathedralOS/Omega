//! Check an installed continuation's calling shape before its body is
//! judged. Keeping that judgment separate lets a known source mismatch reject
//! even when the body contains a construct the lowering route does not serve.
//! These checks introduce no storage, facts, effect permission or evidence.

use crate::source_state::TypedTrees;
use crate::source_state::callable_signature_shapes::{
    BoundCallableShape, CallableShapeMismatch, CallableSignatureShape,
    compare_callable_signature_shapes,
};
use crate::source_state::deferred_refusals::{DeferredRefusal, DeferredRequest};
use crate::source_state::product_operand::ProductEntryDeclaration;
use crate::source_state::references::{TypedReferences, visit_type_reference};
use crate::source_state::types::{TypeReferenceHandle, TypeReferenceNode};
use symbols::SymbolHandle;

use terminal_check_tables::compilation::{
    CallableFormationCause, CallableFormationDefect, CallableFormationFailure,
};

pub fn check_bound_callable_shapes(
    typed: &TypedTrees,
    bindings: &[BoundCallableShape],
) -> Result<Vec<CallableFormationFailure>, CallableFormationDefect> {
    if bindings.is_empty() {
        return Ok(Vec::new());
    }
    let mut failures = Vec::new();
    let mut types = TypeResolution::new(typed);
    let mut projected = Vec::new();
    let mut visible = Vec::new();
    for binding in bindings {
        let defect = |detail: &str| CallableFormationDefect {
            slot: binding.slot.clone(),
            detail: detail.to_owned(),
        };
        let schema = crate::source_symbols::rejoin_declaration(
            &binding.semantic_schema,
            &typed.symbols,
            typed.traits().iter().map(|owner| owner.symbol),
        )
        .map_err(defect)?;
        let Some(schema_owner) = typed
            .trait_definition_by_symbol(schema)
            .filter(|schema| schema.is_boundary)
        else {
            return Err(defect(
                "bound continuation schema is not a boundary declaration",
            ));
        };
        let requirement = crate::source_symbols::rejoin_declaration(
            &binding.requirement,
            &typed.symbols,
            typed.traits().iter().flat_map(|owner| {
                typed
                    .trait_machine_signatures(owner)
                    .iter()
                    .map(|signature| signature.symbol)
            }),
        )
        .map_err(defect)?;
        let required = typed
            .trait_machine_signature_by_symbol(schema_owner, requirement)
            .ok_or_else(|| defect("bound continuation requirement has no declared signature"))?;
        let parameters = typed.state_signature_parameters(required);
        projected.clear();
        let mut previous = None;
        for occurrence in &binding.visible_parameters {
            let parameter = parameters
                .get(occurrence.ordinal)
                .filter(|parameter| parameter.symbol == occurrence.symbol)
                .ok_or_else(|| {
                    defect("bound continuation projection lost its exact parameter occurrence")
                })?;
            if previous.is_some_and(|previous| occurrence.ordinal <= previous) {
                return Err(defect(
                    "bound continuation projection does not preserve declaration order",
                ));
            }
            previous = Some(occurrence.ordinal);
            projected.push(parameter.clone());
        }
        let declaration =
            ProductEntryDeclaration::from_declared_owner(typed, binding.implementation)
                .ok_or_else(|| {
                    defect("bound continuation has no exact complete product declaration")
                })?;
        let failure = |cause, detail| CallableFormationFailure {
            slot: binding.slot.clone(),
            implementation: binding.implementation,
            source_span: typed
                .symbols
                .symbol_source_span(binding.implementation)
                .or(binding.source_span),
            cause,
            detail,
        };
        let name = declaration.name;
        let Some(actual) = declaration.entry else {
            failures.push(failure(
                CallableFormationCause::NoEntry,
                format!("entry machine `{name}` has no executable entry state"),
            ));
            continue;
        };
        // Access views retain their independent establishment obligations. Their
        // exclusion from the visible arrival parameters creates no backing.
        visible.clear();
        visible.extend(
            actual
                .parameters
                .iter()
                .filter(|parameter| {
                    typed
                        .access_view_plan_for_input_type_reference(parameter.type_reference)
                        .is_none()
                })
                .cloned(),
        );
        for (parameters, result, owner) in [
            (&projected, required.return_type, requirement),
            (&visible, actual.return_type, binding.implementation),
        ] {
            let references = parameters
                .iter()
                .map(|parameter| parameter.type_reference)
                .chain(result.is_valid().then_some(result));
            for reference in references {
                if let Err(detail) = types.resolve(reference) {
                    let Some(row) = types.undeclared_type(owner) else {
                        return Err(defect(detail));
                    };
                    let mut detail = format!("{}: {}", row.request.construct(), row.detail);
                    // An alias owns its own name. Only a direct failure
                    // belongs to the signature being compared here.
                    if row.declaration == owner {
                        let (declaration, part) = if owner == requirement {
                            (schema, "the trait")
                        } else {
                            (owner, "the signature")
                        };
                        crate::read::append_declaration_context(
                            &mut detail,
                            typed,
                            declaration,
                            part,
                        );
                    }
                    let mut rejected = failure(CallableFormationCause::UndeclaredType, detail);
                    rejected.source_span = Some(row.source_span);
                    failures.push(rejected);
                    return Ok(failures);
                }
            }
        }
        let mismatches = compare_callable_signature_shapes(
            CallableSignatureShape {
                generic_arity: typed.state_signature_type_parameters(required).len(),
                parameters: projected.as_slice().into(),
                return_type: required.return_type,
            },
            CallableSignatureShape {
                generic_arity: declaration.type_parameters.len(),
                parameters: visible.as_slice().into(),
                return_type: actual.return_type,
            },
            |actual, required| Ok::<_, CallableFormationDefect>(types.matches(actual, required)),
        )?;
        for mismatch in mismatches {
            let detail = match mismatch {
                CallableShapeMismatch::GenericArity { .. } => format!(
                    "entry machine `{name}` is generic; a root slot must bind one exact machine"
                ),
                CallableShapeMismatch::ParameterArity { actual, .. } => format!(
                    "{}, but `{name}` declares {actual} visible parameters",
                    binding.arrival_description
                ),
                CallableShapeMismatch::ParameterMode { position } => format!(
                    "root slot `{}` requires visible parameter {position} of entry machine `{name}` to have the required calling mode",
                    binding.slot
                ),
                CallableShapeMismatch::ParameterType { position } => format!(
                    "root slot `{}` requires visible parameter {position} of entry machine `{name}` to have exact type `{}`, got `{}`",
                    binding.slot,
                    typed.display_type_reference_with_constraints(
                        projected[position].type_reference
                    ),
                    typed.display_type_reference_with_constraints(visible[position].type_reference)
                ),
                CallableShapeMismatch::ReturnType => {
                    match (
                        required.return_type.is_valid(),
                        actual.return_type.is_valid(),
                    ) {
                        (false, true) => format!(
                            "entry machine `{name}` returns a value, but `ProgramEntry` has no result"
                        ),
                        (true, true) => format!(
                            "root slot `{}` requires entry machine `{name}` to return exact type `{}`, got `{}`",
                            binding.slot,
                            typed.display_type_reference_with_constraints(required.return_type),
                            typed.display_type_reference_with_constraints(actual.return_type)
                        ),
                        (true, false) => format!(
                            "root slot `{}` requires entry machine `{name}` to return exact type `{}`",
                            binding.slot,
                            typed.display_type_reference_with_constraints(required.return_type)
                        ),
                        (false, false) => format!(
                            "root slot `{}` entry machine `{name}` return type mismatch",
                            binding.slot
                        ),
                    }
                }
            };
            failures.push(failure(CallableFormationCause::Shape(mismatch), detail));
        }
    }
    Ok(failures)
}

#[derive(Default)]
struct VisitedBitset {
    inline: [u64; 4],
    overflow: Vec<u64>,
}

impl VisitedBitset {
    fn mark_if_unvisited(&mut self, slot: usize) -> bool {
        let word_idx = slot >> 6;
        let mask = 1u64 << (slot & 63);
        let word = if word_idx < self.inline.len() {
            &mut self.inline[word_idx]
        } else {
            let overflow_idx = word_idx - self.inline.len();
            if self.overflow.len() <= overflow_idx {
                self.overflow.resize(overflow_idx + 1, 0);
            }
            &mut self.overflow[overflow_idx]
        };
        if (*word & mask) != 0 {
            return false;
        }
        *word |= mask;
        true
    }
}

// The type table owns one arena for this immutable binding check. Validate
// each handle's generation before indexing its dense slot, so a foreign handle
// cannot reuse another type's visit mark. Shared children are resolved once
// across parameters, the result, and the later identity comparisons.
struct TypeResolution<'a> {
    typed: &'a TypedTrees,
    visited: VisitedBitset,
    error: Option<&'static str>,
    unresolved: bool,
    alias_violation: Option<&'a DeferredRefusal>,
}
impl Extend<SymbolHandle> for TypeResolution<'_> {
    fn extend<T: IntoIterator<Item = SymbolHandle>>(&mut self, symbols: T) {
        if symbols
            .into_iter()
            .any(|symbol| !self.typed.symbols.symbols().nodes().is_valid(symbol))
        {
            self.error = Some("callable type names an unresolved declaration");
        }
    }
}
impl TypeResolution<'_> {
    fn child(&mut self, child: TypeReferenceHandle) {
        if !self
            .typed
            .type_reference_table
            .contains_type_reference(child)
        {
            self.error = Some("callable type contains an unresolved child type");
        }
    }
    fn arguments(&mut self, children: &[TypeReferenceHandle], expected: usize) {
        if children.len() != expected {
            self.error = Some("callable type has a foreign argument span");
        }
        for child in children {
            self.child(*child);
        }
    }
}
impl TypedReferences for TypeResolution<'_> {
    fn declaration_description_dependency(&mut self, declaration: SymbolHandle) {
        self.extend([declaration]);
    }

    fn type_alias_application(
        &mut self,
        _: &TypedTrees,
        application: &crate::source_state::type_aliases::TypeAliasApplication,
    ) -> bool {
        self.arguments(
            self.typed
                .type_reference_table
                .type_reference_handles(application.arguments),
            application.arguments.len(),
        );
        self.error.is_none()
    }

    fn type_reference(&mut self, reference: TypeReferenceHandle) -> bool {
        if !self
            .typed
            .type_reference_table
            .contains_type_reference(reference)
        {
            self.error = Some("callable type has a foreign reference");
            return false;
        }
        if !self
            .visited
            .mark_if_unvisited(reference.arena_index() as usize)
        {
            return false;
        }
        // The expanded type can hide the alias that wrote the name.
        // Follow the application records at each depth of this same walk.
        if !self.typed.deferred_refusals.is_empty() && self.alias_violation.is_none() {
            self.alias_violation = self
                .typed
                .type_reference_table
                .type_alias_applications(reference)
                .find_map(|alias| undeclared_type(self.typed, alias.declaration));
        }
        let node = self.typed.type_reference_table.type_reference(reference);
        match node {
            TypeReferenceNode::Callable { contract } => {
                if !self.typed.runtime_callable_contracts.is_valid(*contract) {
                    self.error = Some("callable type has no current signature contract");
                    return false;
                }
                let retained = self.typed.runtime_callable_contract(*contract);
                self.extend([retained.lexical_owner, retained.signature.symbol]);
                if let Err(reason) = self
                    .typed
                    .runtime_callable_contract_identity(*contract, &[])
                {
                    self.error = Some(reason.reason());
                    return false;
                }
                // The shared type visitor descends through the complete
                // signature in its formal scope, including contract operands,
                // static arguments, progress and invocation declarations.
            }
            TypeReferenceNode::Named { symbol, .. } => {
                // A checked const argument (such as a `FixedLayout` policy on
                // `LayoutStorage<T, Policy>`) is a canonical value, not a type
                // declaration; its constant origins are visited by the shared
                // reference walker.
                if *symbol != SymbolHandle::invalid()
                    || (self
                        .typed
                        .static_const_literal_from_type_reference(reference)
                        .is_none()
                        && crate::source_state::canonical_const_argument_value(
                            self.typed, reference,
                        )
                        .is_none())
                {
                    if *symbol == SymbolHandle::invalid() {
                        self.unresolved = true;
                    }
                    self.extend([*symbol]);
                }
            }
            TypeReferenceNode::Generic {
                base_symbol,
                arguments,
                ..
            } => {
                if *base_symbol == SymbolHandle::invalid() {
                    self.unresolved = true;
                }
                self.extend([*base_symbol]);
                self.arguments(
                    self.typed
                        .type_reference_table
                        .type_reference_handles(*arguments),
                    arguments.len(),
                );
            }
            TypeReferenceNode::Constrained {
                base_type,
                constraints,
            } => {
                self.child(*base_type);
                let clauses = self.typed.type_reference_table.constraints(*constraints);
                if clauses.len() != constraints.len() {
                    self.error = Some("callable type has a foreign constraint span");
                }
                for constraint in clauses {
                    match constraint {
                        crate::source_state::types::TypeConstraintNode::Domain(domain) => {
                            self.extend([domain.symbol]);
                            for argument in &domain.arguments {
                                self.child(*argument);
                            }
                        }
                        crate::source_state::types::TypeConstraintNode::ArithmeticDomain(_) => {}
                    }
                }
            }
            TypeReferenceNode::Reference { referee, .. } => self.child(*referee),
            TypeReferenceNode::Slice { element_type } => self.child(*element_type),
            TypeReferenceNode::FixedArray {
                element_type,
                length,
            } => {
                self.child(*element_type);
                match length {
                    crate::source_state::types::FixedArrayLength::Expression(reference) => {
                        self.child(*reference)
                    }
                    crate::source_state::types::FixedArrayLength::ConstParameter {
                        symbol, ..
                    } => self.extend([*symbol]),
                    crate::source_state::types::FixedArrayLength::ConstCall { machine, .. } => {
                        self.extend([*machine])
                    }
                    crate::source_state::types::FixedArrayLength::Literal(_) => {}
                }
            }
            TypeReferenceNode::ConstExpression(_) => {
                self.error = Some("callable type retains an unevaluated constant expression");
                return false;
            }
            TypeReferenceNode::Unit => {}
        }
        self.error.is_none()
    }
}

fn undeclared_type(typed: &TypedTrees, owner: SymbolHandle) -> Option<&DeferredRefusal> {
    typed
        .deferred_refusals_of(owner)
        .find(|row| row.request == DeferredRequest::UndeclaredTypeName)
}

impl<'a> TypeResolution<'a> {
    fn new(typed: &'a TypedTrees) -> Self {
        Self {
            typed,
            visited: Default::default(),
            error: None,
            unresolved: false,
            alias_violation: None,
        }
    }

    // A stale handle or a missing name without a recorded typing
    // violation remains a formation defect.
    fn undeclared_type(&self, owner: SymbolHandle) -> Option<&'a DeferredRefusal> {
        if !self.unresolved {
            return None;
        }
        self.alias_violation
            .or_else(|| undeclared_type(self.typed, owner))
    }

    fn resolve(&mut self, reference: TypeReferenceHandle) -> Result<(), &'static str> {
        if !self
            .typed
            .type_reference_table
            .contains_type_reference(reference)
        {
            return Err("callable parameter has no resolved type");
        }
        self.alias_violation = None;
        visit_type_reference(self.typed, self, reference);
        self.error.map_or(Ok(()), Err)
    }

    fn matches(&self, actual: TypeReferenceHandle, required: TypeReferenceHandle) -> bool {
        // Both signatures were resolved above. Only the absent result lane denotes
        // no result; a missing parameter type never reaches this comparison.
        if !actual.is_valid() || !required.is_valid() {
            return actual.is_valid() == required.is_valid();
        }
        self.typed.normalized_type_identity(actual) == self.typed.normalized_type_identity(required)
    }
}

#[cfg(test)]
mod tests {
    use super::VisitedBitset;

    #[test]
    fn visited_bitset_tracks_inline_and_overflow_slots() {
        let mut visited = VisitedBitset::default();
        for slot in [0usize, 63, 64, 255] {
            assert!(visited.mark_if_unvisited(slot));
            assert!(!visited.mark_if_unvisited(slot));
        }
        assert!(visited.overflow.is_empty());

        for slot in [256usize, 319, 320, 513] {
            assert!(visited.mark_if_unvisited(slot));
            assert!(!visited.mark_if_unvisited(slot));
        }
        assert!(!visited.overflow.is_empty());
    }
}
