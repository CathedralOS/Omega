// Wire codec for `ProofApplicationScope`, serializing arena-backed declaration, plan, call-graph,
// postorder static-binding, and recursive-component tables.

use super::super::super::super::CodecError;
use super::super::super::super::wire::{Reader, Writer, bounded_count};
use super::super::super::super::wire_fields::{
    Custody, Field, Flag, Index, List, MachineDeclaration, Optional, ProviderPackage, ResultField,
    Strings, Text, U32, wire_record,
};
use super::super::boundary_application_wire::{decode_requirement, encode_requirement};
use crate::term_table::{decode_rows, encode_rows};
use arena::{Arena, HandleSpan};
use proof_applications::{
    ProofApplicationCall, ProofApplicationMachine, ProofCallGraph, ProofCallMachine,
    ProofDeclarationDependencies, ProofStaticBinding,
};
use semantic_vocabulary::compiler_evaluation::{
    CompilerEvaluationDeclaration, CompilerEvaluationEffects, DeclarationAuthorityRequest,
};
use terminal_psi::{
    DeclaredSynchronousBoundaryTarget, ProofApplicationScope, ProofCallableAssociation,
    ProofCallableHeader, ProofCheckedRecursiveCall, ProofCheckedRecursiveComponent,
    ProofDeclarationId, ProofScopeDeclaration,
};

struct DeclId;
impl Field<ProofDeclarationId> for DeclId {
    fn write(writer: &mut Writer, value: &ProofDeclarationId) -> Result<(), CodecError> {
        writer.u32(value.0);
        Ok(())
    }
    fn read(reader: &mut Reader<'_>) -> Result<ProofDeclarationId, CodecError> {
        Ok(ProofDeclarationId(reader.u32()?))
    }
}

struct UsizeCount;
impl Field<usize> for UsizeCount {
    fn write(writer: &mut Writer, value: &usize) -> Result<(), CodecError> {
        writer.len("callable type parameters", *value)
    }
    fn read(reader: &mut Reader<'_>) -> Result<usize, CodecError> {
        usize::try_from(reader.count()?)
            .map_err(|_| CodecError::CollectionTooLong("callable type parameters"))
    }
}

struct AuthorityRequest;
impl Field<DeclarationAuthorityRequest> for AuthorityRequest {
    fn write(writer: &mut Writer, value: &DeclarationAuthorityRequest) -> Result<(), CodecError> {
        ProviderPackage::write(writer, &Some(value.requester))?;
        ProviderPackage::write(writer, &Some(value.owner))
    }
    fn read(reader: &mut Reader<'_>) -> Result<DeclarationAuthorityRequest, CodecError> {
        Ok(DeclarationAuthorityRequest {
            requester: ProviderPackage::read(reader)?.ok_or(
                CodecError::MalformedStructuralFoundation(
                    "compiler-evaluation requester is absent",
                ),
            )?,
            owner: ProviderPackage::read(reader)?.ok_or(
                CodecError::MalformedStructuralFoundation("compiler-evaluation owner is absent"),
            )?,
        })
    }
}

#[cfg(test)]
use terminal_psi::TerminalIdentityIndex;

wire_record! {
    EvalEffects: CompilerEvaluationEffects {
        services: Strings,
        may_suspend: Flag,
        may_block: Flag,
    }
    EvalDecl: CompilerEvaluationDeclaration {
        name: Text,
        custody: Custody,
        effects: EvalEffects,
        local_terminates: Flag,
        entry_requires: Flag,
        linear_carrier: Optional<Text>,
        invocation_refusal: Optional<Text>,
        selections: ResultField<List<AuthorityRequest>, Text>,
    }
    SyncTarget: DeclaredSynchronousBoundaryTarget {
        declaration: Index,
        package: ProviderPackage,
        application: Optional<Index>,
    }
    CallableHeader: ProofCallableHeader {
        declaration: DeclId,
        callable: ResultField<Index, Text>,
        package: ProviderPackage,
        product_eligible: Flag,
        supplies_checked_body: Flag,
        type_parameter_count: UsizeCount,
        compiler_evaluation: ResultField<EvalDecl, Text>,
        synchronous_invocations: ResultField<List<SyncTarget>, Text>,
    }
    RecursiveCall: ProofCheckedRecursiveCall {
        caller: DeclId,
        call_ordinal: U32,
        callee: DeclId,
    }
}

fn references(
    writer: &mut Writer,
    rows: &Arena<ProofDeclarationId>,
    span: HandleSpan<ProofDeclarationId>,
) -> Result<(), CodecError> {
    let entries = rows
        .span(span)
        .ok_or(CodecError::MalformedStructuralFoundation(
            "proof scope lost its reference span",
        ))?;
    writer.counted("proof scope references", entries, DeclId::write)
}

fn read_references(
    reader: &mut Reader<'_>,
    rows: &mut Arena<ProofDeclarationId>,
) -> Result<HandleSpan<ProofDeclarationId>, CodecError> {
    // Each `ProofDeclarationId` occupies 4 bytes; fast-path empty spans without
    // allocating an intermediate `Vec`.
    let count = bounded_count(reader, 4)?;
    if count == 0 {
        return Ok(HandleSpan::default());
    }
    let mut entries = Vec::new();
    entries
        .try_reserve_exact(count)
        .map_err(|_| CodecError::CollectionTooLong("counted list"))?;
    for _ in 0..count {
        entries.push(DeclId::read(reader)?);
    }
    Ok(rows.insert_many(entries))
}

#[cfg(test)]
pub(crate) fn encode(writer: &mut Writer, scope: &ProofApplicationScope) -> Result<(), CodecError> {
    encode_with_names(writer, scope, None)
}

pub(crate) fn encode_with_names(
    writer: &mut Writer,
    scope: &ProofApplicationScope,
    local_names: Option<&[bool]>,
) -> Result<(), CodecError> {
    let local = |name: terminal_psi::TerminalIdentityIndex| {
        local_names.and_then(|names| names.get(name.0 as usize)) == Some(&true)
    };
    writer.len("proof scope declarations", scope.declarations.len())?;
    for (_, declaration) in scope.declarations.iter() {
        match declaration {
            ProofScopeDeclaration::Missing => {
                return Err(CodecError::MalformedStructuralFoundation(
                    "proof scope declaration is absent",
                ));
            }
            ProofScopeDeclaration::Nominal(identity) => {
                writer.u8(1);
                Index::write(writer, identity)?;
            }
            ProofScopeDeclaration::Callable(declaration) => {
                writer.u8(2);
                if local(declaration.callable) {
                    let mut projected = declaration.clone();
                    projected.contract = [1; 32];
                    MachineDeclaration::write(writer, &projected)?;
                } else {
                    MachineDeclaration::write(writer, declaration)?;
                }
            }
            ProofScopeDeclaration::Unavailable(reason) => {
                writer.u8(3);
                writer.string("unavailable proof declaration", reason)?;
            }
            ProofScopeDeclaration::Operator(requirement) => {
                writer.u8(4);
                encode_requirement(writer, requirement)?;
            }
        }
    }
    writer.len("proof scope callable headers", scope.callable_headers.len())?;
    // Keep the partition into source packages while removing their file digests.
    // Effects, selection requests and type parameters still use the wire codec.
    let mut owners = std::collections::BTreeMap::new();
    for (_, header) in scope.callable_headers.iter() {
        if header.callable.as_ref().is_ok_and(|name| local(*name)) {
            let mut projected = header.clone();
            if let Some(package) = header.package {
                let mut ordinal = [0; 32];
                ordinal[..8].copy_from_slice(&(owners.len() as u64 + 1).to_le_bytes());
                let owner = *owners.entry(package).or_insert_with(|| {
                    semantic_vocabulary::PackageKeyIdentity::from_digest(ordinal)
                });
                let owner = owner.ok_or(CodecError::CollectionTooLong("proof package ordinal"))?;
                projected.package = Some(owner);
                if let Ok(evaluation) = &mut projected.compiler_evaluation
                    && evaluation.custody.package_identity() == Some(package)
                {
                    evaluation.name = "".into();
                    evaluation.custody =
                        semantic_vocabulary::compiler_evaluation::DeclarationCustody::Package(
                            owner,
                        );
                }
            }
            CallableHeader::write(writer, &projected)?;
        } else {
            CallableHeader::write(writer, header)?;
        }
    }
    writer.len("proof scope callables", scope.callables.len())?;
    for (_, row) in scope.callables.iter() {
        let ProofCallableAssociation::Callable {
            declaration,
            callable,
        } = row
        else {
            return Err(CodecError::MalformedStructuralFoundation(
                "proof scope callable association is absent",
            ));
        };
        DeclId::write(writer, declaration)?;
        super::super::callable_wire::encode_callable(writer, *callable);
    }
    let plan = &scope.plan;
    writer.boolean(plan.has_obligations);
    writer.boolean(plan.unscoped_recipe);
    writer.len("proof scope machines", plan.machines.len())?;
    for (_, row) in plan.machines.iter() {
        DeclId::write(writer, &row.machine)?;
        references(writer, &plan.symbols, row.states)?;
        references(writer, &plan.symbols, row.binders)?;
        references(writer, &plan.symbols, row.dynamic_realizations)?;
        writer.boolean(row.product_selected);
    }
    writer.len(
        "proof scope declaration dependencies",
        plan.declaration_dependencies.len(),
    )?;
    for (_, row) in plan.declaration_dependencies.iter() {
        DeclId::write(writer, &row.declaration)?;
        references(writer, &plan.symbols, row.dependencies)?;
        references(writer, &plan.symbols, row.signatures)?;
    }
    references(writer, &plan.symbols, plan.declarations)?;
    references(writer, &plan.symbols, plan.obligation_owners)?;
    writer.len(
        "proof scope candidate providers",
        plan.provider_candidates.len(),
    )?;
    for (_, (requirement, realization)) in plan.provider_candidates.iter() {
        DeclId::write(writer, requirement)?;
        DeclId::write(writer, realization)?;
    }
    let graph = &scope.calls;
    writer.len("proof scope call summaries", graph.machines().len())?;
    for (_, row) in graph.machines().iter() {
        DeclId::write(writer, &row.machine)?;
        let calls =
            graph
                .calls
                .span(row.calls)
                .ok_or(CodecError::MalformedStructuralFoundation(
                    "proof scope lost its call span",
                ))?;
        writer.len("proof scope calls", calls.len())?;
        for call in calls {
            DeclId::write(writer, &call.binder)?;
            DeclId::write(writer, &call.callee)?;
            DeclId::write(writer, &call.state)?;
            DeclId::write(writer, &call.operator)?;
            bindings(writer, graph, call.arguments)?;
        }
        references(writer, &graph.cleanup, row.cleanup)?;
    }
    // @Volatile: the recursive-component count precedes `pending_evaluation_conditions` while the
    // component rows follow it; `decode` reads them in this exact split order.
    writer.len(
        "checked recursive components",
        scope.recursive_components.len(),
    )?;
    writer.len(
        "pending compiler-evaluation conditions",
        scope.pending_evaluation_conditions.len(),
    )?;
    for (_, owner) in scope.pending_evaluation_conditions.iter() {
        DeclId::write(writer, owner)?;
    }
    for (_, component) in scope.recursive_components.iter() {
        references(writer, &scope.recursive_members, component.members)?;
        let calls = scope.recursive_calls.span(component.calls).ok_or(
            CodecError::MalformedStructuralFoundation(
                "checked recursive component lost its call span",
            ),
        )?;
        writer.counted("checked recursive calls", calls, RecursiveCall::write)?;
    }
    Ok(())
}

/// A call's static bindings form one postorder table (`crate::term_table`):
/// each row is the parameter, the selected declaration and its argument
/// count, then one handle per argument binding; the call's own bindings are
/// the table's roots.
fn bindings(
    writer: &mut Writer,
    graph: &ProofCallGraph<ProofDeclarationId>,
    span: HandleSpan<ProofStaticBinding<ProofDeclarationId>>,
) -> Result<(), CodecError> {
    let span_entries = |span| {
        graph
            .bindings
            .span(span)
            .ok_or(CodecError::MalformedStructuralFoundation(
                "proof scope lost its binding span",
            ))
    };
    encode_rows(
        writer,
        "proof scope static binding",
        span_entries(span)?,
        |entry: &ProofStaticBinding<ProofDeclarationId>, children| {
            children.extend(span_entries(entry.arguments)?);
            Ok(())
        },
        |entry, writer| {
            DeclId::write(writer, &entry.parameter)?;
            DeclId::write(writer, &entry.selected)?;
            writer.len(
                "proof scope static bindings",
                span_entries(entry.arguments)?.len(),
            )
        },
    )
}

fn read_bindings(
    reader: &mut Reader<'_>,
    graph: &mut ProofCallGraph<ProofDeclarationId>,
) -> Result<HandleSpan<ProofStaticBinding<ProofDeclarationId>>, CodecError> {
    let roots = decode_rows(
        reader,
        "proof scope static binding",
        12,
        |reader, children| {
            let parameter = DeclId::read(reader)?;
            let selected = DeclId::read(reader)?;
            let count = bounded_count(reader, 4)?;
            let arguments = children.take(reader, count)?;
            Ok(ProofStaticBinding {
                parameter,
                selected,
                arguments: graph.bindings.insert_many(arguments),
            })
        },
    )?;
    Ok(graph.bindings.insert_many(roots))
}

pub(crate) fn decode(reader: &mut Reader<'_>) -> Result<ProofApplicationScope, CodecError> {
    let mut result = ProofApplicationScope::default();
    for _ in 0..bounded_count(reader, 5)? {
        let declaration = match reader.u8()? {
            1 => ProofScopeDeclaration::Nominal(Index::read(reader)?),
            2 => ProofScopeDeclaration::Callable(MachineDeclaration::read(reader)?),
            3 => {
                ProofScopeDeclaration::Unavailable(reader.arc_str("unavailable proof declaration")?)
            }
            4 => ProofScopeDeclaration::Operator(decode_requirement(reader)?),
            tag => return Err(CodecError::InvalidTag("ProofScopeDeclaration", tag)),
        };
        result.declarations.insert(declaration);
    }
    for _ in 0..bounded_count(reader, 16)? {
        result
            .callable_headers
            .insert(CallableHeader::read(reader)?);
    }
    for _ in 0..bounded_count(reader, 13)? {
        result.callables.insert(ProofCallableAssociation::Callable {
            declaration: DeclId::read(reader)?,
            callable: super::super::callable_wire::decode_callable(reader)?,
        });
    }
    let plan = &mut result.plan;
    plan.has_obligations = reader.boolean()?;
    plan.unscoped_recipe = reader.boolean()?;
    for _ in 0..bounded_count(reader, 17)? {
        let machine = DeclId::read(reader)?;
        let states = read_references(reader, &mut plan.symbols)?;
        let binders = read_references(reader, &mut plan.symbols)?;
        let dynamic_realizations = read_references(reader, &mut plan.symbols)?;
        let product_selected = reader.boolean()?;
        plan.machines.insert(ProofApplicationMachine {
            machine,
            states,
            binders,
            dynamic_realizations,
            product_selected,
        });
    }
    for _ in 0..bounded_count(reader, 12)? {
        let declaration = DeclId::read(reader)?;
        let dependencies = read_references(reader, &mut plan.symbols)?;
        let signatures = read_references(reader, &mut plan.symbols)?;
        plan.declaration_dependencies
            .insert(ProofDeclarationDependencies {
                declaration,
                dependencies,
                signatures,
            });
    }
    plan.declarations = read_references(reader, &mut plan.symbols)?;
    plan.obligation_owners = read_references(reader, &mut plan.symbols)?;
    for _ in 0..bounded_count(reader, 8)? {
        plan.provider_candidates
            .insert((DeclId::read(reader)?, DeclId::read(reader)?));
    }
    let graph = &mut result.calls;
    for _ in 0..bounded_count(reader, 12)? {
        let machine = DeclId::read(reader)?;
        let call_count = bounded_count(reader, 16)?;
        let calls = if call_count == 0 {
            HandleSpan::default()
        } else {
            let mut decoded_calls = Vec::new();
            decoded_calls
                .try_reserve_exact(call_count)
                .map_err(|_| CodecError::CollectionTooLong("counted list"))?;
            for _ in 0..call_count {
                decoded_calls.push(ProofApplicationCall {
                    binder: DeclId::read(reader)?,
                    callee: DeclId::read(reader)?,
                    state: DeclId::read(reader)?,
                    operator: DeclId::read(reader)?,
                    arguments: read_bindings(reader, graph)?,
                });
            }
            graph.calls.insert_many(decoded_calls)
        };
        let cleanup = read_references(reader, &mut graph.cleanup)?;
        graph.insert_machine(ProofCallMachine {
            machine,
            calls,
            cleanup,
        });
    }
    // Rebuild the machine lookup index once all call-graph rows are inserted so downstream
    // `ProofApplicationScope::applications()` queries find every machine.
    graph.index_machines();
    let component_count = bounded_count(reader, 8)?;
    for _ in 0..bounded_count(reader, 4)? {
        result
            .pending_evaluation_conditions
            .insert(DeclId::read(reader)?);
    }
    for _ in 0..component_count {
        let members = read_references(reader, &mut result.recursive_members)?;
        let call_count = bounded_count(reader, 12)?;
        let calls = if call_count == 0 {
            HandleSpan::default()
        } else {
            let mut decoded_calls = Vec::new();
            decoded_calls
                .try_reserve_exact(call_count)
                .map_err(|_| CodecError::CollectionTooLong("counted list"))?;
            for _ in 0..call_count {
                decoded_calls.push(RecursiveCall::read(reader)?);
            }
            result.recursive_calls.insert_many(decoded_calls)
        };
        result
            .recursive_components
            .insert(ProofCheckedRecursiveComponent { members, calls });
    }
    Ok(result)
}

#[cfg(test)]
mod tests {
    use semantic_vocabulary::{BoundaryMachineId, MachineId, PackageKeyIdentity};

    use super::*;

    fn scope() -> ProofApplicationScope {
        let mut scope = ProofApplicationScope::default();
        for _ in 0..8 {
            scope
                .declarations
                .insert(ProofScopeDeclaration::Nominal(TerminalIdentityIndex(1)));
        }
        scope
            .declarations
            .insert(ProofScopeDeclaration::Unavailable(
                "symbolic declaration".into(),
            ));
        for ordinal in [1, 2, 3, 4, 7, 8] {
            scope.plan.machines.insert(ProofApplicationMachine {
                machine: ProofDeclarationId(ordinal),
                product_selected: ordinal != 8,
                ..Default::default()
            });
        }
        let dependency = scope.plan.symbols.insert_many([ProofDeclarationId(9)]);
        scope
            .plan
            .declaration_dependencies
            .insert(ProofDeclarationDependencies {
                declaration: ProofDeclarationId(4),
                dependencies: dependency,
                ..Default::default()
            });
        scope.plan.has_obligations = true;
        scope.plan.obligation_owners = scope.plan.symbols.insert_many([ProofDeclarationId(4)]);
        let nested = scope.calls.bindings.insert_many([ProofStaticBinding {
            parameter: ProofDeclarationId(6),
            selected: ProofDeclarationId(4),
            ..Default::default()
        }]);
        let bindings = scope.calls.bindings.insert_many([ProofStaticBinding {
            parameter: ProofDeclarationId(5),
            selected: ProofDeclarationId(3),
            arguments: nested,
        }]);
        for (owner, callee, binder, arguments) in [
            (1, 2, 0, bindings),
            (2, 0, 5, HandleSpan::default()),
            (3, 0, 6, HandleSpan::default()),
        ] {
            let calls = scope.calls.calls.insert_many([ProofApplicationCall {
                callee: ProofDeclarationId(callee),
                binder: ProofDeclarationId(binder),
                arguments,
                ..Default::default()
            }]);
            let cleanup = if owner == 1 {
                scope.calls.cleanup.insert_many([ProofDeclarationId(7)])
            } else {
                HandleSpan::default()
            };
            scope.calls.insert_machine(ProofCallMachine {
                machine: ProofDeclarationId(owner),
                calls,
                cleanup,
            });
        }
        scope
    }

    #[test]
    fn proof_scope_round_trip_preserves_distinct_declarations_and_nested_bindings() {
        let mut scope = scope();
        for (declaration, callable) in [
            (
                1,
                terminal_psi::TargetMachineCallable::Machine(MachineId::new(41).unwrap()),
            ),
            (
                2,
                terminal_psi::TargetMachineCallable::Machine(MachineId::new(42).unwrap()),
            ),
            (
                9,
                terminal_psi::TargetMachineCallable::Boundary(BoundaryMachineId::new(41).unwrap()),
            ),
        ] {
            scope
                .callables
                .insert(terminal_psi::ProofCallableAssociation::Callable {
                    declaration: ProofDeclarationId(declaration),
                    callable,
                });
        }
        scope.declarations.insert(ProofScopeDeclaration::Operator(
            terminal_psi::BoundaryOperatorRequirement::new(
                terminal_psi::NominalDeclarationIdentity::new(TerminalIdentityIndex(1)),
                "operator::compare(u64,u64)->bool".into(),
                PackageKeyIdentity::from_digest([7; 32]),
            )
            .unwrap(),
        ));
        let mut writer = Writer::default();
        encode(&mut writer, &scope).unwrap();
        let bytes = writer.finish();
        let mut reader = Reader::new(&bytes);
        let decoded = decode(&mut reader).unwrap();
        assert_eq!(decoded.declarations, scope.declarations);
        assert_eq!(decoded.callables, scope.callables);
        assert_eq!(reader.remaining(), 0);
        let before = scope
            .applications()
            .membership(false, &[], Some(&[ProofDeclarationId(1)]));
        let after = decoded
            .applications()
            .membership(false, &[], Some(&[ProofDeclarationId(1)]));
        assert_eq!(before, after);
        let mut machines = after.0;
        machines.sort_unstable();
        assert_eq!(machines, [1, 2, 3, 4, 7].map(ProofDeclarationId));
        assert_eq!(after.1, [ProofDeclarationId(9)]);
        assert!(!machines.contains(&ProofDeclarationId(8)));
        let mut writer = Writer::default();
        encode(&mut writer, &decoded).unwrap();
        assert_eq!(writer.finish(), bytes);
        assert!(decode(&mut Reader::new(&bytes[..bytes.len() - 1])).is_err());
    }

    #[test]
    fn proof_scope_refuses_lost_spans_instead_of_erasing_edges() {
        let mut scope = scope();
        scope.plan.obligation_owners =
            HandleSpan::from_parts(arena::Handle::from_parts(u32::MAX, 1), 1);
        assert!(matches!(
            encode(&mut Writer::default(), &scope),
            Err(CodecError::MalformedStructuralFoundation(
                "proof scope lost its reference span"
            ))
        ));
    }
}
