//! Validate evaluated named constants against their source calls and canonical values.
#[cfg(feature = "legacy-typed-trees")]
mod arguments;
#[cfg(feature = "legacy-typed-trees")]
mod initializers;
#[cfg(feature = "legacy-typed-trees")]
mod providers;
pub(crate) mod side_table;
#[cfg(feature = "legacy-typed-trees")]
pub(super) use arguments::Arguments;
#[cfg(feature = "legacy-typed-trees")]
pub(super) use initializers::{Initializers, retain_evaluation_entries};

#[cfg(feature = "legacy-typed-trees")]
use crate::source_state::TypedTrees;
#[cfg(feature = "legacy-typed-trees")]
use crate::source_state::data::DataField;
#[cfg(feature = "legacy-typed-trees")]
use crate::source_state::expression::ExpressionHandle;
#[cfg(feature = "legacy-typed-trees")]
use crate::source_state::references::{DeclarationSelection, TypedReferences};
#[cfg(feature = "legacy-typed-trees")]
use application_identity::const_value::DecodedCanonicalConstValue;
#[cfg(feature = "legacy-typed-trees")]
use symbols::SymbolHandle;

#[cfg(feature = "legacy-typed-trees")]
use build_model::values::BuildTimeValue;
#[cfg(feature = "legacy-typed-trees")]
use source_completion_accounting::{
    PureEvaluationRecord, PureTerminalEvaluationReceipt, SourceCompletionAccounting,
};

#[cfg(feature = "legacy-typed-trees")]
pub(super) fn key(symbol: SymbolHandle) -> (u32, u64) {
    (symbol.arena_index(), u64::from(symbol.generation()))
}

// Sorted symbol lists keep full arena handles (including generation), so local
// arrays index into those lists rather than by global symbol ID.
#[cfg(feature = "legacy-typed-trees")]
fn family_position(family: &[SymbolHandle], symbol: SymbolHandle) -> Option<usize> {
    family
        .binary_search_by_key(&key(symbol), |symbol| key(*symbol))
        .ok()
}
#[cfg(feature = "legacy-typed-trees")]
pub(super) fn insert(family: &mut Vec<SymbolHandle>, symbol: SymbolHandle) -> bool {
    let target_key = key(symbol);
    if let Some(&last_symbol) = family.last() {
        match key(last_symbol).cmp(&target_key) {
            std::cmp::Ordering::Less => {
                family.push(symbol);
                return true;
            }
            std::cmp::Ordering::Equal => return false,
            std::cmp::Ordering::Greater => {}
        }
    }
    match family.binary_search_by_key(&target_key, |existing| key(*existing)) {
        Ok(_) => false,
        Err(insert_at) => {
            family.insert(insert_at, symbol);
            true
        }
    }
}
#[cfg(feature = "legacy-typed-trees")]
fn insert_expression(family: &mut Vec<ExpressionHandle>, expression: ExpressionHandle) -> bool {
    let expression_key = |handle: ExpressionHandle| (handle.arena_index(), handle.generation());
    let target_key = expression_key(expression);
    if let Some(&last_expression) = family.last() {
        match expression_key(last_expression).cmp(&target_key) {
            std::cmp::Ordering::Less => {
                family.push(expression);
                return true;
            }
            std::cmp::Ordering::Equal => return false,
            std::cmp::Ordering::Greater => {}
        }
    }
    match family.binary_search_by_key(&target_key, |existing| expression_key(*existing)) {
        Ok(_) => false,
        Err(insert_at) => {
            family.insert(insert_at, expression);
            true
        }
    }
}

/// Declarations reached while evaluating each constant, sorted by constant.
/// Demand ordering builds this map before evaluation and ensures each constant
/// waits for every declaration it depends on.
#[derive(Debug, Default)]
#[cfg(feature = "legacy-typed-trees")]
pub struct ConstantReaches {
    rows: Vec<(SymbolHandle, Vec<SymbolHandle>)>,
}

#[cfg(feature = "legacy-typed-trees")]
impl ConstantReaches {
    pub(super) fn new(rows: impl IntoIterator<Item = (SymbolHandle, Vec<SymbolHandle>)>) -> Self {
        let mut rows = rows.into_iter().collect::<Vec<_>>();
        rows.sort_unstable_by_key(|(constant, _)| key(*constant));
        Self { rows }
    }

    pub(super) fn rows(&self) -> &[(SymbolHandle, Vec<SymbolHandle>)] {
        &self.rows
    }

    fn of(&self, constant: SymbolHandle) -> Option<&[SymbolHandle]> {
        self.rows
            .binary_search_by_key(&key(constant), |(constant, _)| key(*constant))
            .ok()
            .map(|index| self.rows[index].1.as_slice())
    }
}

/// Verifies that every declaration in `reached` matches between `source` (at
/// evaluation time) and `program`: written types, selected storage layouts,
/// domain access plans, and constant values.
///
/// Demand ordering evaluates a constant only after its dependencies finish. If
/// a later round mutates something the constant read, this check rejects it.
/// Declarations outside `reached` may change in later rounds.
#[cfg(feature = "legacy-typed-trees")]
fn reached_declarations_unchanged(
    source: &TypedTrees,
    program: &TypedTrees,
    reached: &[SymbolHandle],
) -> Result<(), &'static str> {
    const TYPE: &str = "constant receipt read a type that changed after the constant was evaluated";
    const LAYOUT: &str =
        "constant receipt read a layout that changed after the constant was evaluated";
    let selection = DeclarationSelection::from_symbols(reached.iter().copied());
    let references =
        crate::source_state::references::collect_selected_program_references(program, &selection);
    for &reference in &references.type_references {
        if !source
            .type_reference_table
            .contains_type_reference(reference)
            || source.type_reference_table.type_reference(reference)
                != program.type_reference_table.type_reference(reference)
        {
            return Err(TYPE);
        }
    }

    // A data declaration can have multiple storage layouts; check only the
    // layouts this constant's computation actually used.
    if !source.plan_laid_layouts.is_empty() || !program.plan_laid_layouts.is_empty() {
        let inputs =
            crate::source_state::references::selected_storage_type_references(program, &selection);
        for reference in inputs {
            if !source
                .type_reference_table
                .contains_type_reference(reference)
            {
                return Err(TYPE);
            }
            match (
                source.plan_laid_layout_for_type(reference),
                program.plan_laid_layout_for_type(reference),
            ) {
                (None, None) => {}
                (Some(before), Some(after))
                    if before == after
                        && before.target_layouts(source) == after.target_layouts(program) => {}
                _ => return Err(LAYOUT),
            }
        }
    }
    for &symbol in reached {
        if let Some(domain) = program.domain_definition(symbol) {
            let earlier = source
                .domain_definition(symbol)
                .map(|earlier| &earlier.access_policy);
            if earlier != Some(&domain.access_policy) {
                return Err(
                    "constant receipt read an access plan that changed after the constant was \
                     evaluated",
                );
            }
        }
        if let Some(constant) = program.const_declaration_by_symbol(symbol)
            && source.const_declaration_by_symbol(symbol) != Some(constant)
        {
            return Err(
                "internal compiler error: constant record read another constant that changed after evaluation",
            );
        }
    }
    Ok(())
}

#[cfg(feature = "legacy-typed-trees")]
fn retained_constant_request_matches(
    original: &crate::source_state::constant::ConstDeclaration,
    constant: &crate::source_state::constant::ConstDeclaration,
) -> bool {
    let crate::source_state::constant::ConstDeclaration {
        symbol,
        is_public,
        declared_type,
        initializer_source_span,
        pending_target_observation,
        evaluated_value: _,
        authored_initializer,
        materialized_initializer: _,
        evaluation_entry,
        evaluation_expression,
        evaluated_record_conformance,
    } = original;
    *symbol == constant.symbol
        && *is_public == constant.is_public
        && *declared_type == constant.declared_type
        && *initializer_source_span == constant.initializer_source_span
        && *pending_target_observation == constant.pending_target_observation
        && *authored_initializer == constant.authored_initializer
        && *evaluation_entry == constant.evaluation_entry
        && *evaluation_expression == constant.evaluation_expression
        && (!evaluated_record_conformance.is_valid()
            || *evaluated_record_conformance == constant.evaluated_record_conformance)
}

/// Verify each evaluated constant against its evaluation record: requester,
/// source program, and returned value must match.
#[cfg(feature = "legacy-typed-trees")]
pub fn validate_constant_evaluations(
    program: &TypedTrees,
    accounting: &SourceCompletionAccounting,
    reaches: &ConstantReaches,
) -> Result<(), String> {
    accounting.validate_charges()?;
    let mut wanted = program
        .const_declarations()
        .iter()
        .map(|constant| constant.symbol)
        .collect::<Vec<_>>();
    if wanted.len() > 1 {
        wanted.sort_unstable_by_key(|symbol| key(*symbol));
    }
    for symbol in &wanted {
        if !program.symbols.symbols().nodes().is_valid(*symbol) {
            return Err("constant source has a stale declaration".into());
        }
    }
    // Target-independent constants have one record; layout-dependent constants
    // have one record per target that reads them.
    let mut receipts = vec![Vec::new(); wanted.len()];
    let mut any_receipt = false;
    // Skip layout-policy runs that list the constant as requester; they run a
    // policy plan rather than the constant's initializer machine.
    let initializer = |machine: SymbolHandle| {
        program.symbols.symbols().nodes().is_valid(machine)
            && family_position(&wanted, program.symbols.get(machine).generated_from).is_some()
    };
    let mut original_source = None;
    for record in accounting.receipts() {
        let PureEvaluationRecord::Invocation(receipt) = record else {
            continue;
        };
        let requester_index = family_position(&wanted, receipt.requester());
        if let Some(source) = accounting.constant_input(receipt)? {
            if program.identity.get() != source.identity.get() {
                return Err("internal compiler error: constant evaluation record belongs to a different source owner".into());
            }
            if requester_index.is_none() {
                return Err("constant receipt lost its requesting declaration".into());
            }
            if original_source.is_none() {
                original_source = Some(source);
            }
        }
        if let Some(index) = requester_index
            && (initializer(receipt.machine())
                || program
                    .const_declaration_by_symbol(receipt.requester())
                    .is_some_and(|constant| {
                        !program.tables.machines.is_valid(constant.evaluation_entry)
                    }))
        {
            let target = receipt.admission().target();
            let rows: &mut Vec<&PureTerminalEvaluationReceipt> = &mut receipts[index];
            if rows.iter().any(|row| {
                let other = row.admission().target();
                other.is_none() || target.is_none() || other == target
            }) {
                return Err("constant result has ambiguous invocation custody".into());
            }
            rows.push(receipt);
            any_receipt = true;
        }
    }
    let mut computations = vec![false; wanted.len()];
    let mut any_computation = false;
    if !wanted.is_empty() {
        for machine in program.machines() {
            if !program.symbols.symbols().nodes().is_valid(machine.symbol) {
                return Err("constant source has an invalid machine declaration".into());
            }
            if let Some(index) =
                family_position(&wanted, program.symbols.get(machine.symbol).generated_from)
            {
                computations[index] = true;
                any_computation = true;
            }
        }
    }
    if !any_computation
        && !any_receipt
        && program.const_declarations().iter().all(|constant| {
            !constant.evaluation_entry.is_valid() && !constant.evaluation_expression.is_valid()
        })
    {
        return Ok(());
    }
    // Constant evaluation may append expressions to materialize results, but
    // earlier expressions must stay unchanged.
    if let Some(source) = original_source
        && !program
            .expression_table
            .retains_input_storage(&source.expression_table)
    {
        return Err(
            "internal compiler error: constant record has changed expression input storage".into(),
        );
    }
    for constant in program.const_declarations() {
        let index =
            family_position(&wanted, constant.symbol).ok_or("constant declaration family drift")?;
        if !constant.evaluation_entry.is_valid() {
            if constant.evaluation_expression.is_valid()
                || computations[index]
                || !receipts[index].is_empty()
            {
                return Err("constant result lost its initializer computation custody".into());
            }
            continue;
        }
        if !program.tables.machines.is_valid(constant.evaluation_entry) {
            return Err("constant result has a stale initializer entry".into());
        }
        let entry = program.tables.machines.get(constant.evaluation_entry);
        // Skip unevaluated constants; retaining the initializer must not force
        // evaluation when nothing reads it.
        if constant.evaluated_value.is_none() {
            if !receipts[index].is_empty() {
                return Err("constant invocation receipt lost its materialized result".into());
            }
            continue;
        }
        if receipts[index].is_empty() {
            return Err(
                "internal compiler error: constant result has no accepted invocation record".into(),
            );
        }
        let mut constant_reached: Option<&[SymbolHandle]> = None;
        let mut request_refs: Option<References> = None;
        for receipt in &receipts[index] {
            if receipt.machine() != entry.symbol {
                return Err("constant result has swapped invocation custody".into());
            }
            let source = accounting
                .constant_input(receipt)?
                .ok_or("constant receipt lost its original requesting declaration")?
                .as_ref();
            if program.identity.get() != source.identity.get() {
                return Err("internal compiler error: constant evaluation record belongs to a different source owner".into());
            }
            // `source` is the program snapshot from the round that evaluated
            // this constant (`Initializers` binds them). Later rounds may update
            // unrelated declarations, so compare only this constant's reached
            // declarations, its own declaration, and its initializer expressions.
            let reached = match constant_reached {
                Some(reached) => reached,
                None => {
                    let reached = reaches
                        .of(constant.symbol)
                        .or_else(|| accounting.constant_reach(constant.symbol))
                        .ok_or(
                            "internal compiler error: constant evaluation record has no recorded reach",
                        )?;
                    constant_reached = Some(reached);
                    reached
                }
            };
            reached_declarations_unchanged(source, program, reached)?;
            let original = source
                .const_declaration_by_symbol(constant.symbol)
                .ok_or("constant receipt lost its original requesting declaration")?;
            if !retained_constant_request_matches(original, constant) {
                return Err("internal compiler error: constant evaluation record belongs to another initializer request".into());
            }
            if !program
                .expression_table
                .expression_is_valid(constant.authored_initializer)
                || !program
                    .expression_table
                    .expression_is_valid(constant.materialized_initializer)
            {
                return Err("constant lost its authored or materialized expression".into());
            }
            let references = request_refs
                .get_or_insert_with(|| request_references(program, constant.authored_initializer));
            for &expression in &references.expressions {
                if !source.expression_table.expression_is_valid(expression)
                    || source.expression_table.expression(expression)
                        != program.expression_table.expression(expression)
                    || source.expression_table.source_span(expression)
                        != program.expression_table.source_span(expression)
                {
                    return Err("internal compiler error: constant evaluation record references a stale computation".into());
                }
            }
            let source_completion_accounting::PureTerminalEvaluationOutcome::Materialized {
                value,
                ..
            } = receipt.outcome()
            else {
                return Err("internal compiler error: constant evaluation record did not produce a constant value".into());
            };
            let value = decoded(program, constant.declared_type, value)?;
            let expected =
                application_identity::const_value::CanonicalConstIdentity::from_declaration_value(
                    &value,
                )
                .ok_or("internal compiler error: constant evaluation result has no normalized encoding")?;
            if constant
                .evaluated_value
                .as_ref()
                .and_then(|value| value.encoding())
                != Some(expected.encoding.as_str())
            {
                return Err("constant value differs from its accepted invocation outcome".into());
            }
            if !program.canonical_const_materialization_matches(
                constant.declared_type,
                constant.materialized_initializer,
                &value,
            ) {
                return Err("constant materialization differs from its invocation outcome".into());
            }
        }
    }
    Ok(())
}

#[cfg(feature = "legacy-typed-trees")]
pub(super) const LATE_NATIVE_CODE_LAYOUT_ERROR: &str = "late native code-layout metadata is unavailable to same-product semantic constant, type, layout, or optimization evaluation";

#[derive(Default)]
#[cfg(feature = "legacy-typed-trees")]
struct References {
    symbols: Vec<SymbolHandle>,
    calls: Vec<SymbolHandle>,
    visited_machines: Vec<SymbolHandle>,
    expressions: Vec<ExpressionHandle>,
}
#[cfg(feature = "legacy-typed-trees")]
impl Extend<SymbolHandle> for References {
    fn extend<T: IntoIterator<Item = SymbolHandle>>(&mut self, symbols: T) {
        for symbol in symbols {
            insert(&mut self.symbols, symbol);
        }
    }
}
#[cfg(feature = "legacy-typed-trees")]
impl TypedReferences for References {
    fn derived_declaration_references(&self) -> bool {
        false
    }
    fn callable_use(&mut self, symbol: SymbolHandle) {
        self.calls.push(symbol);
    }
    fn expression(&mut self, expression: ExpressionHandle) -> bool {
        insert_expression(&mut self.expressions, expression)
    }
}

#[cfg(feature = "legacy-typed-trees")]
fn request_references(program: &TypedTrees, expression: ExpressionHandle) -> References {
    let mut references = References::default();
    crate::source_state::references::visit_expression(program, &mut references, expression);
    references.follow_calls(program)
}

#[cfg(feature = "legacy-typed-trees")]
impl References {
    pub(super) fn for_constant_initializer(
        program: &TypedTrees,
        entry: SymbolHandle,
        authored: ExpressionHandle,
    ) -> Self {
        let mut references = Self {
            calls: vec![entry],
            ..Default::default()
        };
        if program.expression_table.expression_is_valid(authored) {
            crate::source_state::references::visit_expression(program, &mut references, authored);
        }
        references.follow_calls(program)
    }

    fn follow_calls(mut self, program: &TypedTrees) -> Self {
        self.follow_calls_in_place(program);
        self
    }

    fn follow_calls_in_place(&mut self, program: &TypedTrees) {
        while let Some(callee) = self.calls.pop() {
            let Some(machine) = program
                .machine_by_symbol(callee)
                .or_else(|| program.machine_holding_state(callee))
            else {
                continue;
            };
            if insert(&mut self.visited_machines, machine.symbol) {
                crate::source_state::references::visit_machine(program, self, machine);
            }
        }
    }

    /// True if any expression reached by this constant or its transitive helper
    /// machines queries late native `code_layout::<...>()`.
    pub(super) fn uses_native_code_layout(&self, program: &TypedTrees) -> bool {
        self.expressions.iter().any(|&expr| {
            program.expression_table.expression_is_valid(expr)
                && matches!(
                    program.expression_table.expression(expr),
                    crate::source_state::expression::ExpressionNode::Call(call)
                        if call.native_code_layout.is_some()
                            || (program
                                .symbols
                                .builtin_function_for_symbol(call.target_symbol)
                                == Some(symbols::BuiltinFunction::CodeLayout)
                                && !call.receiver.is_valid())
                )
        })
    }

    /// Filter Build and default provider selections down to the boundary traits,
    /// requirements, and operator families transitively reached by this
    /// evaluation entry. Unrelated providers that reference the constant being
    /// evaluated must not be lowered while evaluating it.
    pub(super) fn reached_providers(
        &mut self,
        program: &TypedTrees,
        overrides: &[provider_choice_inputs::ProviderSelection],
        defaults: &[provider_choice_inputs::ProviderSelection],
    ) -> (
        Vec<provider_choice_inputs::ProviderSelection>,
        Vec<provider_choice_inputs::ProviderSelection>,
    ) {
        use provider_choice_inputs::ProviderSelectionSubject;

        if overrides.is_empty() && defaults.is_empty() {
            return (Vec::new(), Vec::new());
        }

        let mut override_used = vec![false; overrides.len()];
        let mut default_used = vec![false; defaults.len()];
        let mut reached = Vec::new();
        let mut expanded = Vec::new();
        let mut seen_symbol_count = 0usize;

        let add_symbol_and_owners = |reached: &mut Vec<SymbolHandle>,
                                     expanded: &mut Vec<SymbolHandle>,
                                     symbol: SymbolHandle| {
            if !symbol.is_valid()
                || !program.symbols.symbols().nodes().is_valid(symbol)
                || !insert(expanded, symbol)
            {
                return;
            }
            insert(reached, symbol);
            let parent = program.symbols.get(symbol).parent;
            if parent.is_valid() && program.symbols.symbols().nodes().is_valid(parent) {
                insert(reached, parent);
            }
            if let Some(closed) = program.closed_requirement_application(symbol) {
                insert(reached, closed.template);
                insert(reached, closed.declaring_trait);
            }
        };

        let enqueue_conformance = |calls: &mut Vec<SymbolHandle>, symbol: SymbolHandle| {
            if let Some(conformance) = program.conformance_by_symbol(symbol) {
                for row in &conformance.rows {
                    if row.realization_machine.is_valid() {
                        calls.push(row.realization_machine);
                    }
                }
            }
        };

        let enqueue_provider =
            |calls: &mut Vec<SymbolHandle>,
             selection: &provider_choice_inputs::ProviderSelection| {
                let provider = selection.provider_type.symbol;
                if !provider.is_valid() {
                    return;
                }
                let head = program.implementation_value_head(provider);
                calls.push(provider);
                enqueue_conformance(calls, provider);
                if head != provider && head.is_valid() {
                    calls.push(head);
                    enqueue_conformance(calls, head);
                }
            };

        let subject_reached =
            |reached: &[SymbolHandle], subject: &ProviderSelectionSubject| -> bool {
                let contains = |symbol: SymbolHandle| {
                    symbol.is_valid() && family_position(reached, symbol).is_some()
                };
                match subject {
                    ProviderSelectionSubject::BoundaryTrait(id) => contains(id.symbol),
                    ProviderSelectionSubject::BoundaryRequirement(id) => {
                        contains(id.symbol)
                            || (id.symbol.is_valid()
                                && program.symbols.symbols().nodes().is_valid(id.symbol)
                                && contains(program.symbols.get(id.symbol).parent))
                    }
                    ProviderSelectionSubject::BoundaryOperatorFamily(family) => {
                        family.coordinates().iter().any(|coord| {
                            contains(coord.symbol)
                                || (coord.symbol.is_valid()
                                    && program.symbols.symbols().nodes().is_valid(coord.symbol)
                                    && contains(program.symbols.get(coord.symbol).parent))
                        })
                    }
                }
            };

        loop {
            if self.symbols.len() > seen_symbol_count {
                for &symbol in &self.symbols {
                    add_symbol_and_owners(&mut reached, &mut expanded, symbol);
                }
                seen_symbol_count = self.symbols.len();
            }
            let mut added = false;
            for (index, selection) in overrides.iter().enumerate() {
                if !override_used[index] && subject_reached(&reached, &selection.subject) {
                    override_used[index] = true;
                    enqueue_provider(&mut self.calls, selection);
                    added = true;
                }
            }
            for (index, selection) in defaults.iter().enumerate() {
                if !default_used[index] && subject_reached(&reached, &selection.subject) {
                    default_used[index] = true;
                    enqueue_provider(&mut self.calls, selection);
                    added = true;
                }
            }
            if !added {
                break;
            }
            self.follow_calls_in_place(program);
        }

        let filtered_overrides = overrides
            .iter()
            .zip(override_used)
            .filter(|&(_, used)| used)
            .map(|(selection, _)| selection.clone())
            .collect();
        let filtered_defaults = defaults
            .iter()
            .zip(default_used)
            .filter(|&(_, used)| used)
            .map(|(selection, _)| selection.clone())
            .collect();
        (filtered_overrides, filtered_defaults)
    }
}

/// Decode an evaluated snapshot against the constant's declared type.
/// Rejects references and capability-bearing types.
#[cfg(feature = "legacy-typed-trees")]
pub(super) fn decoded(
    program: &TypedTrees,
    carrier: crate::source_state::types::TypeReferenceHandle,
    value: &BuildTimeValue,
) -> Result<DecodedCanonicalConstValue, String> {
    if !program
        .type_reference_table
        .contains_type_reference(carrier)
        || program.stored_value_multiplicity(carrier) != language_core::Multiplicity::Unrestricted
    {
        return Err("constant result must have an unrestricted type".into());
    }
    decode_snapshot(program, carrier, value)
}

#[cfg(feature = "legacy-typed-trees")]
fn decode_snapshot(
    program: &TypedTrees,
    carrier: crate::source_state::types::TypeReferenceHandle,
    value: &BuildTimeValue,
) -> Result<DecodedCanonicalConstValue, String> {
    use crate::source_state::types::{PrimitiveType, TypeReferenceNode};
    let unsupported =
        || "no product route yet: constant result needs its pure snapshot materializer".to_owned();
    // Snapshots store only raw values, not domain proofs, so materialization
    // re-applies each domain via `as +D`. Only unrestricted domains allow that;
    // restricted domains need an issuer, which a constant cannot grant (constants.md).
    for domain in program
        .constant_domain_qualifications(carrier)
        .ok_or_else(unsupported)?
    {
        let definition = program
            .domain_definition(domain.symbol)
            .ok_or("constant result names a domain without its declaration")?;
        if definition.issuance() != crate::source_state::domain::DomainIssuance::Unrestricted {
            return Err(format!(
                "a constant grants no authority, and `{}` restricts who may issue it: \
                 the constant would re-establish it from the evaluated value; \
                 declare the constant with the bare carrier and qualify it through an issuer",
                definition.name.as_str(),
            ));
        }
    }
    let underlying = program
        .unwrapped_type_reference(carrier)
        .ok_or("constant result has no exact type")?;
    // `LayoutStorage<T, Policy>` stores `T`'s fields at planned offsets
    // (layouts/plans.md, "Representation applications"), so its snapshot holds `T`'s fields.
    if let Some(storage) = program.layout_storage_arguments(underlying) {
        let BuildTimeValue::Struct { type_name, fields } = value else {
            return Err("constant result is not a record of its declared layout storage".into());
        };
        if *type_name != program.normalized_type_identity_text(underlying) {
            return Err("constant result differs from its declared layout storage".into());
        }
        let declaration = program
            .closed_data_definition(storage.semantic_type)
            .ok_or("constant layout storage lost its closed semantic record")?;
        let fields = decode_snapshot_fields(
            program,
            program
                .data_members(declaration)
                .iter()
                .map(|member| member.as_field()),
            fields,
        )?;
        return Ok(DecodedCanonicalConstValue::Record {
            type_name: declaration.name.as_str().to_owned(),
            fields,
        });
    }
    if let Some(declaration) = program.closed_data_definition(underlying) {
        let members = program.data_members(declaration);
        return match value {
            BuildTimeValue::Struct { type_name, fields } => {
                if *type_name != program.normalized_type_identity_text(underlying) {
                    return Err("constant result differs from its declared record type".into());
                }
                let fields = decode_snapshot_fields(
                    program,
                    members.iter().map(|member| member.as_field()),
                    fields,
                )?;
                Ok(DecodedCanonicalConstValue::Record {
                    type_name: declaration.name.as_str().to_owned(),
                    fields,
                })
            }
            BuildTimeValue::Case { variant, payload } => {
                // Match the variant name strictly within the declared enum.
                let mut matching = members
                    .iter()
                    .filter_map(|member| member.as_variant())
                    .filter(|case| case.member_identity().spelling() == *variant);
                let (Some(case), None) = (matching.next(), matching.next()) else {
                    return Err("constant result has no exact case of its declared type".into());
                };
                let fields = decode_snapshot_fields(
                    program,
                    program.data_payload_fields(case).iter().map(Some),
                    payload,
                )?;
                Ok(DecodedCanonicalConstValue::Variant {
                    type_name: declaration.name.as_str().to_owned(),
                    case_name: case.name.as_str().to_owned(),
                    fields,
                })
            }
            _ => Err(unsupported()),
        };
    }
    let symbol = match program.type_reference_table.type_reference(underlying) {
        TypeReferenceNode::FixedArray { element_type, .. } => {
            let BuildTimeValue::Array(elements) = value else {
                return Err("constant result is not an array of its declared type".into());
            };
            let length = program
                .closed_fixed_array_length(underlying)
                .ok_or("array type has no evaluated extent")?;
            if elements.len() != length {
                return Err("constant result differs from its declared array extent".into());
            }
            let values = elements
                .iter()
                .map(|element| decode_snapshot(program, *element_type, element))
                .collect::<Result<_, _>>()?;
            return Ok(DecodedCanonicalConstValue::Array {
                type_name: program.display_type_reference(carrier),
                values,
            });
        }
        TypeReferenceNode::Named { symbol, .. } => *symbol,
        // Keep the selected callable's declaration identity so materialization
        // resolves it back to one source machine and checks its type.
        TypeReferenceNode::Callable { contract } => {
            let BuildTimeValue::StaticCallable {
                owner,
                callable,
                requirement,
            } = value
            else {
                return Err(
                    "constant result is not a selection of its declared callable type".into(),
                );
            };
            let expected_symbol = program
                .runtime_callable_contract(*contract)
                .signature
                .symbol;
            let declaration =
                application_identity::type_identity::encoding::callable_declaration_path(
                    owner, callable,
                );
            let canonical_requirement = if let Some((owner_trait, signature)) =
                program.trait_machine_signature(expected_symbol)
            {
                let expected_origin = program
                    .runtime_callable_index_identity(
                        *contract,
                        crate::source_state::type_identity::IndexIdentityArgument::Subject(
                            expected_symbol,
                        ),
                        &[],
                    )
                    .map_err(|reason| {
                        format!("constant callable requirement identity: {reason}")
                    })?;
                if requirement.as_deref() != Some(expected_origin.as_str()) {
                    return Err(
                        "constant callable result is not bound to its declared trait requirement"
                            .into(),
                    );
                }
                Some(program.trait_requirement_callable_identity_text(owner_trait, signature))
            } else if let Some(actual_requirement) = requirement.as_deref() {
                if let Some(machine_symbol) = program.resolve_static_callable_machine(&declaration)
                    && let Some((_, row)) = program.owned_conformance_realization(machine_symbol)
                    && let Some((owner_trait, signature)) =
                        program.trait_machine_signature(row.requirement)
                    && program
                        .runtime_callable_index_identity(
                            *contract,
                            crate::source_state::type_identity::IndexIdentityArgument::Subject(
                                row.requirement,
                            ),
                            &[],
                        )
                        .is_ok_and(|origin| origin == actual_requirement)
                {
                    Some(program.trait_requirement_callable_identity_text(owner_trait, signature))
                } else {
                    requirement.clone()
                }
            } else {
                None
            };
            return Ok(DecodedCanonicalConstValue::StaticCallable {
                declaration,
                application: None,
                requirement: canonical_requirement,
            });
        }
        _ => return Err(unsupported()),
    };
    let atom = program
        .symbols
        .builtin_type_atom(symbol)
        .ok_or_else(unsupported)?;
    let primitive = match atom {
        symbols::BuiltinTypeAtom::Bool => PrimitiveType::Bool,
        atom => {
            PrimitiveType::from_builtin_atom(atom).ok_or("constant result has no builtin type")?
        }
    };
    match (primitive, value) {
        (PrimitiveType::Bool, BuildTimeValue::Bool(value)) => {
            Ok(DecodedCanonicalConstValue::Boolean(*value))
        }
        (
            PrimitiveType::F32,
            BuildTimeValue::Float(semantic_vocabulary::IeeeFloatValue::Binary32(bits)),
        ) => Ok(DecodedCanonicalConstValue::Float {
            format: numeric_literals::FloatFormat::F32,
            bits: u64::from(*bits),
        }),
        (
            PrimitiveType::F64,
            BuildTimeValue::Float(semantic_vocabulary::IeeeFloatValue::Binary64(bits)),
        ) => Ok(DecodedCanonicalConstValue::Float {
            format: numeric_literals::FloatFormat::F64,
            bits: *bits,
        }),
        (_, BuildTimeValue::UndeterminedNaN(_)) => {
            Err("cannot evaluate floating-point constant with undetermined NaN bits".into())
        }
        (primitive, BuildTimeValue::Int(value)) if primitive.accepts_integer_literal() => {
            Ok(DecodedCanonicalConstValue::Integer {
                integer_type: primitive
                    .landed_landing()
                    .ok_or("constant result must have an integer type")?,
                // BuildTimeValue::Int retains the complete u64 bit pattern.
                value: if primitive.is_signed_integer() {
                    bignum::BigInt::from(*value)
                } else {
                    bignum::BigInt::from(*value as u64)
                },
            })
        }
        _ => Err(unsupported()),
    }
}

#[cfg(feature = "legacy-typed-trees")]
fn decode_snapshot_fields<'a>(
    program: &TypedTrees,
    declared: impl ExactSizeIterator<Item = Option<&'a DataField>>,
    values: &[(String, BuildTimeValue)],
) -> Result<Vec<(String, DecodedCanonicalConstValue)>, String> {
    if declared.len() != values.len() {
        return Err("constant result differs from its declared field count".into());
    }
    declared
        .zip(values)
        .map(|(field, (identity, value))| {
            let field = field.ok_or("constant result does not match its declared record shape")?;
            if field.member_identity().spelling() != *identity {
                return Err("constant result differs from its declared field identity".into());
            }
            Ok((
                field.name.as_str().to_owned(),
                decode_snapshot(program, field.type_reference, value)?,
            ))
        })
        .collect()
}

#[cfg(all(test, feature = "legacy-typed-trees"))]
#[cfg(feature = "legacy-typed-trees")]
mod tests;
