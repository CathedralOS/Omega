//! Expand typed visitors into ordinary calls. Each call gets the exact field
//! type and its description. Runtime visitors borrow each field for its call;
//! declaration inspection also describes erased fields without borrowing them.
//! The callback must satisfy the library's published interface.

use super::callable_binder::{Bound, satisfies_binder};
use crate::source_state::TypedTrees;
use crate::source_state::data::{
    DataField, DataMember, MachineParameterContract, TypeParameterKind,
};
use crate::source_state::expression::{
    ExpressionHandle, ExpressionNode, MemberSelection, StaticMachineArgument,
    TableBorrowExpression, TableCallExpression, TableMemberExpression, TableNamePath,
};
use crate::source_state::machine::Machine;
use crate::source_state::name::Identifier;
use crate::source_state::signature::StateSignature;
use crate::source_state::state::State;
use crate::source_state::statement::{StatementHandle, StatementNode, TableCall, TableLocalData};
use crate::source_state::types::{TypeReferenceHandle, TypeReferenceNode};
use language_core::ReferenceAccess;
use language_core::core_vocabulary::{CoreVocabulary, ReflectionDeclaration};
use symbols::{SymbolHandle, SymbolKind};
use typed_trees::static_operand_binding::{Served, Stop, named_type, unserved};

mod active_cases;

/// Cached target symbols (machine and entry state) for the core reflection
/// visitor declarations present in the program, avoiding per-call symbol and
/// vocabulary lookups in `elaborate`.
pub(super) struct ReflectionTargets {
    entries: Vec<(SymbolHandle, ReflectionOperation)>,
    min_arena_index: u32,
    max_arena_index: u32,
}

impl ReflectionTargets {
    pub(super) fn collect(program: &TypedTrees) -> Self {
        let mut entries = Vec::new();
        for machine in program.machines() {
            let Some(operation) = reflection_operation_for_machine(program, machine.symbol) else {
                continue;
            };
            entries.push((machine.symbol, operation));
            for state in program.machine_states(machine) {
                entries.push((state.symbol, operation));
            }
        }
        Self::from_entries(entries)
    }

    fn from_entries(mut entries: Vec<(SymbolHandle, ReflectionOperation)>) -> Self {
        if entries.len() > 1
            && !entries.windows(2).all(|pair| {
                (pair[0].0.arena_index(), pair[0].0.generation())
                    <= (pair[1].0.arena_index(), pair[1].0.generation())
            })
        {
            entries
                .sort_unstable_by_key(|&(symbol, _)| (symbol.arena_index(), symbol.generation()));
        }
        let (min_arena_index, max_arena_index) = match (entries.first(), entries.last()) {
            (Some(&(first, _)), Some(&(last, _))) => (first.arena_index(), last.arena_index()),
            _ => (u32::MAX, 0),
        };
        Self {
            entries,
            min_arena_index,
            max_arena_index,
        }
    }

    pub(super) fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    fn lookup(&self, target: SymbolHandle) -> Option<ReflectionOperation> {
        if !target.is_valid() || self.entries.is_empty() {
            return None;
        }
        let arena_index = target.arena_index();
        if arena_index < self.min_arena_index || arena_index > self.max_arena_index {
            return None;
        }
        self.entries
            .binary_search_by_key(&(arena_index, target.generation()), |&(symbol, _)| {
                (symbol.arena_index(), symbol.generation())
            })
            .ok()
            .map(|entry_index| self.entries[entry_index].1)
    }
}

/// Expand reflection visitors into checked calls. A refusal belongs to the
/// machine that names the visitor, so an unused generic body can remain open.
pub(super) fn elaborate(
    program: &mut TypedTrees,
    position: usize,
    targets: &ReflectionTargets,
) -> Result<(), (Stop, source_text::SourceSpan)> {
    if targets.is_empty() {
        return Ok(());
    }
    // Almost no state calls a visitor, so the scan borrows the program and
    // clones the machine, state and call only once it has found one.
    let state_count = program.machine_states(&program.machines()[position]).len();
    for state_index in 0..state_count {
        // Statements strictly before `site_index` were already verified to have
        // no reflection call and are copied verbatim ahead of the replacement.
        let mut scan_start = 0usize;
        while let Some((site_index, site, operation)) =
            reflection_site(program, position, state_index, scan_start, targets)
        {
            let (holder_symbol, state_handle, state) = {
                let machine = &program.machines()[position];
                let state_handle = machine.states.handle_at(state_index as u32);
                let state = program.machine_states(machine)[state_index].clone();
                (machine.symbol, state_handle, state)
            };
            let StatementNode::Call(call) = program.statement_table.statement(site) else {
                unreachable!("a reflection visitor was selected as a call");
            };
            let call = call.clone();
            let replacement = match operation {
                ReflectionOperation::Record(operation) => {
                    close(program, holder_symbol, &state, site, &call, operation)
                }
                ReflectionOperation::ActiveCases(access) => {
                    let machine = program.machines()[position].clone();
                    active_cases::expand(program, &machine, &state, site, &call, access)
                }
            };
            match replacement {
                Ok(replacement) => {
                    replace(program, state_handle, &state, site, replacement);
                    scan_start = site_index;
                }
                Err(stop) => return Err((stop, call.source_span)),
            }
        }
    }
    Ok(())
}

/// The first statement of the state at or after `scan_start` that calls a
/// reflection visitor.
fn reflection_site(
    program: &TypedTrees,
    position: usize,
    state_index: usize,
    scan_start: usize,
    targets: &ReflectionTargets,
) -> Option<(usize, StatementHandle, ReflectionOperation)> {
    let state = &program.machine_states(&program.machines()[position])[state_index];
    state
        .statement_nodes
        .handles()
        .enumerate()
        .skip(scan_start)
        .find_map(|(statement_index, handle)| {
            let StatementNode::Call(call) = program.statement_table.statement(handle) else {
                return None;
            };
            Some((statement_index, handle, targets.lookup(call.target_symbol)?))
        })
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum RecordQuery {
    Inspect,
    Visit(ReferenceAccess),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ReflectionOperation {
    Record(RecordQuery),
    ActiveCases(ReferenceAccess),
}

fn reflection_operation_for_machine(
    program: &TypedTrees,
    machine: SymbolHandle,
) -> Option<ReflectionOperation> {
    use ReflectionOperation::{ActiveCases, Record};
    match program.core_vocabulary(machine)? {
        CoreVocabulary::Reflection(ReflectionDeclaration::InspectRecordFields) => {
            Some(Record(RecordQuery::Inspect))
        }
        CoreVocabulary::Reflection(ReflectionDeclaration::VisitRuntimeFields) => {
            Some(Record(RecordQuery::Visit(ReferenceAccess::Shared)))
        }
        CoreVocabulary::Reflection(ReflectionDeclaration::VisitRuntimeFieldsMut) => {
            Some(Record(RecordQuery::Visit(ReferenceAccess::Mutable)))
        }
        CoreVocabulary::Reflection(ReflectionDeclaration::VisitActiveFields) => {
            Some(ActiveCases(ReferenceAccess::Shared))
        }
        CoreVocabulary::Reflection(ReflectionDeclaration::VisitActiveFieldsMut) => {
            Some(ActiveCases(ReferenceAccess::Mutable))
        }
        _ => None,
    }
}

/// The machine a call target names: the machine or its entry state.
fn declaration(program: &TypedTrees, target: SymbolHandle) -> Option<&Machine> {
    if !target.is_valid() || !program.symbols.symbols().nodes().is_valid(target) {
        return None;
    }
    program
        .machine_by_symbol(target)
        .or_else(|| program.machine_holding_state(target))
}

/// The statements that replace one `inspect_record_fields` call.
fn close(
    program: &mut TypedTrees,
    holder_symbol: SymbolHandle,
    state: &State,
    site: StatementHandle,
    call: &TableCall,
    operation: RecordQuery,
) -> Served<Vec<StatementNode>> {
    let query = declaration(program, call.target_symbol)
        .ok_or(unserved("a field inspection lost its declaration"))?;
    let parameters = program.machine_callable_parameters(query);
    let query_symbol = query.symbol;
    let [subject_binder, visitor_binder, context_binder] = parameters.as_slice() else {
        return Err(unserved(
            "a field inspection has an unexpected binder roster",
        ));
    };
    let TypeParameterKind::Machine {
        contract: MachineParameterContract::Structural(binder),
    } = &visitor_binder.kind
    else {
        return Err(unserved(
            "a field inspection needs its structural callback binder",
        ));
    };
    if subject_binder.kind != TypeParameterKind::Type
        || context_binder.kind != TypeParameterKind::Type
    {
        return Err(unserved(
            "a field inspection has an unexpected binder roster",
        ));
    }
    let (subject, visitor, written_context) = {
        let arguments = if call.authored_machine_application.is_valid() {
            program
                .expression_table
                .static_machine_application_arguments(call.authored_machine_application)
        } else {
            &call.machine_arguments
        };
        let (subject_arg, visitor_arg, written_context_arg) = match arguments {
            [subject, visitor] => (subject, visitor, None),
            [subject, visitor, context] => (subject, visitor, Some(context)),
            _ => {
                return Err(unserved(
                    "a field inspection needs its subject and callback",
                ));
            }
        };
        let visitor = callback(program, visitor_arg)?;
        (subject_arg.clone(), visitor, written_context_arg.cloned())
    };
    let record = record_fields(program, holder_symbol, &subject)?;
    let operands = program.statement_table.expression_handles(call.arguments);
    let (subject_operand, operand) = match (operation, operands) {
        (RecordQuery::Inspect, [context]) => (None, *context),
        (RecordQuery::Visit(access), [subject, context]) => (Some((*subject, access)), *context),
        _ => {
            return Err(unserved(
                "a field traversal has an unexpected operand roster",
            ));
        }
    };
    let context = context_type(program, state, operand, written_context.as_ref())?;
    let included = |field: &&DataField| {
        matches!(operation, RecordQuery::Inspect) || !field.relevance.is_erased()
    };
    let applications = record
        .fields
        .iter()
        .filter(included)
        .map(|field| field.type_reference)
        .collect::<Vec<_>>();
    satisfies_binder(
        program,
        binder,
        &visitor.machine,
        &format!("reflect::{}", program.symbols.name(query_symbol)),
        &[
            (subject_binder.symbol, Bound::Type(record.type_reference)),
            (context_binder.symbol, Bound::Type(context)),
        ],
        Some(&applications),
    )?;
    let field_info = description_type(program, binder, ReflectionDeclaration::FieldInfo)?;
    let field_query = field_query_entry(program, query_symbol)?;
    let lexical_owner = if call.authored_machine_application.is_valid() {
        program
            .expression_table
            .static_machine_application(call.authored_machine_application)
            .lexical_owner
    } else {
        SymbolHandle::invalid()
    };
    if !lexical_owner.is_valid() {
        return Err(unserved("a field inspection lost its lexical author"));
    }

    let span = call.source_span;
    let capture_locals = 1 + usize::from(subject_operand.is_some());
    let mut replacement = Vec::with_capacity(capture_locals + 2 * applications.len());
    // Capture operands once, in their authored left-to-right order.
    let subject_local = subject_operand.map(|(operand, access)| {
        let reference = program
            .type_reference_table
            .insert(TypeReferenceNode::Reference {
                referee: record.type_reference,
                access,
                lifetime: None,
            });
        (
            local(
                program,
                state.symbol,
                query_symbol,
                "subject",
                site,
                reference,
                operand,
                &mut replacement,
            ),
            access,
        )
    });
    // Each callback call reborrows the captured context.
    let context_reference = program
        .type_reference_table
        .insert(TypeReferenceNode::Reference {
            referee: context,
            access: ReferenceAccess::Mutable,
            lifetime: None,
        });
    let context_local = local(
        program,
        state.symbol,
        query_symbol,
        "context",
        site,
        context_reference,
        operand,
        &mut replacement,
    );
    let emission = CallbackSite {
        state: state.symbol,
        site,
        origin: query_symbol,
        lexical_owner,
        call,
    };
    for field in record.fields.iter().filter(included) {
        let operand = name_array(
            program,
            [record.name.clone(), field.name.clone()],
            [record.symbol, field.symbol],
            span,
        );
        let value = subject_local
            .map(|(subject, access)| field_borrow(program, subject, field, None, access, span));
        emission.field(
            program,
            &field_query,
            field_info,
            &visitor,
            context_local,
            field,
            operand,
            value,
            &mut replacement,
        );
    }
    Ok(replacement)
}

struct CallbackSite<'call> {
    state: SymbolHandle,
    site: StatementHandle,
    origin: SymbolHandle,
    lexical_owner: SymbolHandle,
    call: &'call TableCall,
}

impl CallbackSite<'_> {
    #[allow(clippy::too_many_arguments)]
    fn field(
        &self,
        program: &mut TypedTrees,
        query: &FieldQuery,
        info: TypeReferenceHandle,
        visitor: &Callback,
        context: SymbolHandle,
        field: &DataField,
        declaration: ExpressionHandle,
        value: Option<ExpressionHandle>,
        statements: &mut Vec<StatementNode>,
    ) {
        let application = program.expression_table.retain_static_machine_application(
            query.entry,
            query.name.clone(),
            &[],
        );
        let row = program
            .expression_table
            .static_machine_application_mut(application);
        row.lexical_owner = self.lexical_owner;
        row.binding_declaration = query.machine;
        let arguments = program
            .expression_table
            .insert_expression_handles([declaration]);
        let description = expression(
            program,
            ExpressionNode::Call(Box::new(TableCallExpression {
                authored_machine_application: application,
                target_symbol: query.entry,
                target: query.name.clone(),
                arguments,
                operational_acknowledgement: self.call.operational_acknowledgement,
                ..Default::default()
            })),
            self.call.source_span,
        );
        let kind = StaticMachineArgument {
            type_reference: field.type_reference,
            ..Default::default()
        };
        self.invoke(
            program,
            visitor,
            context,
            info,
            description,
            value,
            &[kind],
            statements,
        );
    }

    #[allow(clippy::too_many_arguments)]
    fn invoke(
        &self,
        program: &mut TypedTrees,
        visitor: &Callback,
        context: SymbolHandle,
        info: TypeReferenceHandle,
        description: ExpressionHandle,
        value: Option<ExpressionHandle>,
        machine_arguments: &[StaticMachineArgument],
        statements: &mut Vec<StatementNode>,
    ) {
        let span = self.call.source_span;
        let described = local(
            program,
            self.state,
            self.origin,
            "description",
            self.site,
            info,
            description,
            statements,
        );
        let application = program.expression_table.retain_static_machine_application(
            visitor.entry,
            visitor.name.clone(),
            machine_arguments,
        );
        program
            .expression_table
            .static_machine_application_mut(application)
            .lexical_owner = self.lexical_owner;
        let context = binding_name(program, context, span);
        let described = binding_name(program, described, span);
        let description = expression(
            program,
            ExpressionNode::Borrow(TableBorrowExpression {
                target: described,
                access: ReferenceAccess::Shared,
            }),
            span,
        );
        let arguments = program
            .statement_table
            .insert_expression_handles([context, description].into_iter().chain(value));
        statements.push(StatementNode::Call(Box::new(TableCall {
            authored_machine_application: application,
            target_symbol: visitor.entry,
            target: visitor.name.clone(),
            machine_arguments: machine_arguments.into(),
            arguments,
            operational_acknowledgement: self.call.operational_acknowledgement,
            discards_result: self.call.discards_result,
            source_span: span,
            ..Default::default()
        })));
    }
}

fn expression(
    program: &mut TypedTrees,
    node: ExpressionNode,
    span: source_text::SourceSpan,
) -> ExpressionHandle {
    let handle = program.expression_table.insert(node);
    program.expression_table.set_source_span(handle, span);
    handle
}

fn binding_name(
    program: &mut TypedTrees,
    symbol: SymbolHandle,
    span: source_text::SourceSpan,
) -> ExpressionHandle {
    let spelling = Identifier::generated(program.symbols.name(symbol));
    name_array(program, [spelling], [symbol], span)
}

fn field_borrow(
    program: &mut TypedTrees,
    subject: SymbolHandle,
    field: &DataField,
    case_variant: Option<Identifier>,
    access: ReferenceAccess,
    span: source_text::SourceSpan,
) -> ExpressionHandle {
    let receiver = binding_name(program, subject, span);
    let target = expression(
        program,
        ExpressionNode::Member(TableMemberExpression {
            receiver,
            selection: MemberSelection::Field(field.symbol),
            member: field.name.clone(),
            case_variant,
        }),
        span,
    );
    expression(
        program,
        ExpressionNode::Borrow(TableBorrowExpression { target, access }),
        span,
    )
}

/// The subject's fields, in declared order, erased ones included:
/// declaration inspection describes erased members too (reflection.md).
struct Record {
    symbol: SymbolHandle,
    name: Identifier,
    type_reference: TypeReferenceHandle,
    fields: Vec<DataField>,
}

fn record_fields(
    program: &mut TypedTrees,
    holder_symbol: SymbolHandle,
    subject: &StaticMachineArgument,
) -> Served<Record> {
    let type_reference = named_type(program, subject, holder_symbol)?;
    let symbol = subject.symbol;
    if subject.application.is_some()
        || subject.const_literal.is_some()
        || !symbol.is_valid()
        || !program.symbols.symbols().nodes().is_valid(symbol)
        || program.symbols.get(symbol).kind != SymbolKind::Data
    {
        return Err(unserved(
            "a field inspection needs a record named by its declaration",
        ));
    }
    let data = program
        .unique_data_definition_by_symbol(symbol)
        .ok_or(unserved(
            "a field inspection needs a unique record declaration",
        ))?;
    if !program.data_type_parameters(data).is_empty()
        || !data.lifetime_parameters.is_empty()
        || data.quotient.is_some()
    {
        return Err(unserved(
            "a field inspection of an applied or quotient record is not served yet",
        ));
    }
    let members = program.data_members(data);
    let mut fields = Vec::with_capacity(members.len());
    for member in members {
        let DataMember::Field(field) = member else {
            return Err(unserved(
                "a sum is inspected with its active-case visitor, not inspect_record_fields",
            ));
        };
        fields.push(field.clone());
    }
    if !program
        .symbols
        .same_symbol_source_package(holder_symbol, symbol)
    {
        return Err(unserved(
            "a field inspection of a record declared in another package needs an owning operation",
        ));
    }
    let name = data.name.clone();
    Ok(Record {
        symbol,
        name,
        type_reference,
        fields,
    })
}

/// The context type: the written argument, or the type of the borrowed
/// binding the call passes. When both exist they must be one type.
fn context_type(
    program: &mut TypedTrees,
    state: &State,
    operand: ExpressionHandle,
    written: Option<&StaticMachineArgument>,
) -> Served<TypeReferenceHandle> {
    let borrowed = match program.expression_table.expression(operand) {
        ExpressionNode::Borrow(TableBorrowExpression {
            target,
            access: ReferenceAccess::Mutable,
        }) => program.declared_binding_type(state, *target),
        _ => program
            .declared_binding_type(state, operand)
            .and_then(
                |declared| match program.type_reference_table.type_reference(declared) {
                    TypeReferenceNode::Reference {
                        referee,
                        access: ReferenceAccess::Mutable,
                        ..
                    } => Some(*referee),
                    _ => None,
                },
            ),
    };
    // The context can still contain open runtime types. Retain the exact
    // type that typing supplied, rather than requiring a closed static
    // application, and compare it with the borrowed storage below.
    let written = written
        .map(|argument| {
            if argument.type_reference.is_valid() {
                program
                    .type_reference_table
                    .contains_type_reference(argument.type_reference)
                    .then_some(argument.type_reference)
                    .ok_or(unserved("a field context lost its retained runtime type"))
            } else {
                named_type(program, argument, state.symbol)
            }
        })
        .transpose()?;
    let identity = |reference| {
        crate::source_state::type_identity::descriptive_type_identity_in_region_scope(
            program,
            crate::source_state::type_identity::TypeIdentityRequest::ordinary(reference),
            state.symbol,
            state.symbol,
            &[],
            &[],
        )
    };
    match (written, borrowed) {
        (Some(written), Some(borrowed))
            if identity(written).is_some_and(|written| Some(written) == identity(borrowed)) =>
        {
            Ok(written)
        }
        (Some(_), Some(_)) => Err(Stop::Rejected(
            "the visitor context has a different type from its written Context argument".to_owned(),
        )),
        (Some(context), None) | (None, Some(context)) => Ok(context),
        (None, None) => Err(unserved(
            "a field inspection needs its context as a borrow of a declared binding",
        )),
    }
}

/// The selected callback: a machine named without arguments of its own.
struct Callback {
    machine: Machine,
    entry: SymbolHandle,
    name: Identifier,
}

fn callback(program: &TypedTrees, argument: &StaticMachineArgument) -> Served<Callback> {
    if argument.application.is_some()
        || argument.const_literal.is_some()
        || argument.evidence_projection.is_some()
    {
        return Err(unserved(
            "a field inspection callback must be named without its own arguments",
        ));
    }
    let machine = declaration(program, argument.symbol)
        .cloned()
        .ok_or(unserved("a field inspection callback must name a machine"))?;
    let entry = program
        .machine_states(&machine)
        .first()
        .map(|state| state.symbol)
        .ok_or(unserved("a field inspection callback has no entry"))?;
    let name = argument
        .path
        .last()
        .cloned()
        .unwrap_or_else(|| machine.name.clone());
    Ok(Callback {
        machine,
        entry,
        name,
    })
}

/// The exact toolchain description type borrowed by a callback.
fn description_type(
    program: &TypedTrees,
    binder: &StateSignature,
    vocabulary: ReflectionDeclaration,
) -> Served<TypeReferenceHandle> {
    let parameters = program.state_signature_parameters(binder);
    let Some(field) = parameters.get(1) else {
        return Err(unserved(
            "the callback binder lost its description parameter",
        ));
    };
    let TypeReferenceNode::Reference { referee, .. } = program
        .type_reference_table
        .type_reference(field.type_reference)
    else {
        return Err(unserved(
            "the callback binder lost its borrowed description",
        ));
    };
    let described = program
        .closed_data_definition(*referee)
        .is_some_and(|data| {
            program.core_vocabulary(data.symbol) == Some(CoreVocabulary::Reflection(vocabulary))
        });
    if !described {
        return Err(unserved(
            "the callback binder lost its reflection description type",
        ));
    }
    Ok(*referee)
}

/// `reflect::field`, the declaration query each generated local calls: the
/// one declared in the same file as the inspection the call names, since a program may
/// hold more than one copy of the toolchain's `reflect` module.
struct FieldQuery {
    machine: SymbolHandle,
    entry: SymbolHandle,
    name: Identifier,
}

fn field_query_entry(program: &TypedTrees, inspection: SymbolHandle) -> Served<FieldQuery> {
    let file = |symbol| {
        program
            .symbols
            .symbol_provenance_source_span(symbol)
            .map(|span| span.source_id)
    };
    let module = file(inspection).ok_or(unserved("a field inspection lost its declaring file"))?;
    let mut queries = program.machines().iter().filter(|machine| {
        program.core_vocabulary(machine.symbol)
            == Some(CoreVocabulary::Reflection(ReflectionDeclaration::Field))
            && file(machine.symbol) == Some(module)
    });
    let (Some(machine), None) = (queries.next(), queries.next()) else {
        return Err(unserved(
            "the reflect::field query is not uniquely declared",
        ));
    };
    let entry = program
        .machine_states(machine)
        .first()
        .map(|state| state.symbol)
        .ok_or(unserved("the reflect::field query has no entry"))?;
    Ok(FieldQuery {
        machine: machine.symbol,
        entry,
        name: Identifier::generated("reflect::field"),
    })
}

/// A name expression resolved to `symbols`' last entry.
fn name(
    program: &mut TypedTrees,
    members: Vec<Identifier>,
    symbols: Vec<SymbolHandle>,
    span: source_text::SourceSpan,
) -> ExpressionHandle {
    let head = symbols[0];
    let symbol = *symbols.last().expect("a name has a member");
    let mut member_span = arena::HandleSpan::empty();
    for member in members {
        program
            .expression_table
            .push_name_path_member(&mut member_span, member);
    }
    let mut symbol_span = arena::HandleSpan::empty();
    for member_symbol in symbols {
        program
            .expression_table
            .push_name_path_member_symbol(&mut symbol_span, member_symbol);
    }
    expression(
        program,
        ExpressionNode::Name(TableNamePath::new(member_span, symbol_span, head, symbol)),
        span,
    )
}

fn name_array<const N: usize>(
    program: &mut TypedTrees,
    members: [Identifier; N],
    symbols: [SymbolHandle; N],
    span: source_text::SourceSpan,
) -> ExpressionHandle {
    let head = symbols[0];
    let symbol = symbols[N - 1];
    let mut member_span = arena::HandleSpan::empty();
    for member in members {
        program
            .expression_table
            .push_name_path_member(&mut member_span, member);
    }
    let mut symbol_span = arena::HandleSpan::empty();
    for member_symbol in symbols {
        program
            .expression_table
            .push_name_path_member_symbol(&mut symbol_span, member_symbol);
    }
    expression(
        program,
        ExpressionNode::Name(TableNamePath::new(member_span, symbol_span, head, symbol)),
        span,
    )
}

/// A generated immutable local of the state, derived from the query
/// declaration, holding `value`.
#[allow(clippy::too_many_arguments)]
fn local(
    program: &mut TypedTrees,
    state: SymbolHandle,
    origin: SymbolHandle,
    role: &str,
    site: StatementHandle,
    type_reference: TypeReferenceHandle,
    initial_value: ExpressionHandle,
    statements: &mut Vec<StatementNode>,
) -> SymbolHandle {
    let name = format!(
        "__reflect_{role}#{}.{}",
        site.arena_index(),
        statements.len()
    );
    let children = program
        .symbols
        .append_generated_children_from(state, [(origin, SymbolKind::Local, name.as_str())]);
    let symbol = children.handle_at(0);
    statements.push(StatementNode::LocalData(TableLocalData {
        symbol,
        name: Identifier::generated(name),
        type_reference,
        initial_value,
        ..Default::default()
    }));
    symbol
}

/// Put `replacement` where the call at `site` was, keeping every other
/// statement and the operand captures recorded against it.
fn replace(
    program: &mut TypedTrees,
    state_handle: arena::Handle<State>,
    state: &State,
    site: StatementHandle,
    replacement: Vec<StatementNode>,
) {
    let mut replacement = Some(replacement);
    let mut body = arena::HandleSpan::empty();
    for original in state.statement_nodes.handles() {
        if original == site {
            let arguments = match program.statement_table.statement(original) {
                StatementNode::Call(call) => call.arguments,
                _ => unreachable!("a reflection visitor was selected as a call"),
            };
            for generated in replacement.take().into_iter().flatten() {
                let shares_operands = matches!(&generated, StatementNode::Call(call)
                    if call.arguments == arguments);
                let moved = program.statement_table.push_statement(&mut body, generated);
                if shares_operands {
                    program
                        .expression_table
                        .relocate_statement_operand_captures(original, moved);
                }
            }
            continue;
        }
        let statement = program.statement_table.statement(original).clone();
        let moved = program.statement_table.push_statement(&mut body, statement);
        program
            .expression_table
            .relocate_statement_operand_captures(original, moved);
    }
    program.machine_states.get_mut(state_handle).statement_nodes = body;
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reflection_targets_lookup_sorts_filters_range_and_isolates_generations() {
        let sym_10_g1 = SymbolHandle::from_parts(10, 1);
        let sym_30_g1 = SymbolHandle::from_parts(30, 1);
        let sym_30_g3 = SymbolHandle::from_parts(30, 3);
        let sym_50_g2 = SymbolHandle::from_parts(50, 2);

        let targets = ReflectionTargets::from_entries(vec![
            (
                sym_50_g2,
                ReflectionOperation::ActiveCases(ReferenceAccess::Mutable),
            ),
            (sym_10_g1, ReflectionOperation::Record(RecordQuery::Inspect)),
            (
                sym_30_g3,
                ReflectionOperation::Record(RecordQuery::Visit(ReferenceAccess::Mutable)),
            ),
            (
                sym_30_g1,
                ReflectionOperation::Record(RecordQuery::Visit(ReferenceAccess::Shared)),
            ),
        ]);

        assert_eq!(targets.min_arena_index, 10);
        assert_eq!(targets.max_arena_index, 50);
        assert_eq!(
            targets.lookup(sym_10_g1),
            Some(ReflectionOperation::Record(RecordQuery::Inspect))
        );
        assert_eq!(
            targets.lookup(sym_30_g1),
            Some(ReflectionOperation::Record(RecordQuery::Visit(
                ReferenceAccess::Shared
            )))
        );
        assert_eq!(
            targets.lookup(sym_30_g3),
            Some(ReflectionOperation::Record(RecordQuery::Visit(
                ReferenceAccess::Mutable
            )))
        );
        assert_eq!(
            targets.lookup(sym_50_g2),
            Some(ReflectionOperation::ActiveCases(ReferenceAccess::Mutable))
        );

        // Out-of-range, wrong generation, and invalid symbols must all return None.
        assert_eq!(targets.lookup(SymbolHandle::from_parts(9, 1)), None);
        assert_eq!(targets.lookup(SymbolHandle::from_parts(51, 1)), None);
        assert_eq!(targets.lookup(SymbolHandle::from_parts(30, 2)), None);
        assert_eq!(targets.lookup(SymbolHandle::invalid()), None);

        let empty = ReflectionTargets::from_entries(Vec::new());
        assert!(empty.is_empty());
        assert_eq!(empty.lookup(sym_10_g1), None);
    }
}
