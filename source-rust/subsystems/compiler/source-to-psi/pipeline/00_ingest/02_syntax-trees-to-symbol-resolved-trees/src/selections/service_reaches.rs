/*
    Service reaches: authored `reaches` names bound to exact boundary-trait
    identities.

    Names live in lowering-private sidecars until every declaration and
    trait-parent edge has a symbol; published rows cannot carry an invalid
    member or a parallel spelling contract.
    Invocation permissions are a separate axis. Do not insert provider-family
    names into these rows; checking derives actual calls and exact callback
    contributions after the callable contracts have been resolved.
*/

use crate::source_resolved::SymbolResolvedTrees;
use crate::source_resolved::data::TypeParameter;
use crate::source_resolved::machine::Machine;
use crate::source_resolved::name::DiagnosticName;
use crate::source_resolved::signature::AuthoredServiceReachRow;
use crate::source_resolved::signature::AuthoredServiceReachTarget;
use crate::source_resolved::signature::StateSignature;
use crate::source_resolved::trait_definition::TraitRequirement;
use crate::source_symbols::SymbolTable;
use crate::source_tables::{ServiceReachApplication, ServiceReachRowTable};
type ServiceReachTable = crate::source_tables::ServiceReachTable<TraitRequirement>;
use diagnostics::Diagnostic;
use semantic_vocabulary::{ServiceReachId, ServiceReachRowId};
use std::fmt;
use symbols::{SymbolHandle, SymbolKind};

#[derive(Debug, Clone)]
pub(crate) enum PendingAuthoredServiceReach {
    Authored {
        keyword_source_spans: Vec<source_text::SourceSpan>,
        authored: Vec<TraitRequirement>,
    },
}

impl PendingAuthoredServiceReach {
    fn resolve(
        &self,
        program: &SymbolResolvedTrees,
        services: &mut ServiceReachTable,
        rows: &mut ServiceReachRowTable,
        owner: SymbolHandle,
        installation_bound: bool,
    ) -> Result<(ServiceReachRowId, Option<AuthoredServiceReachRow>), Diagnostic> {
        let Self::Authored {
            keyword_source_spans,
            authored,
        } = self;
        let authored = resolve_authored_service_reach(
            program,
            services,
            owner,
            keyword_source_spans,
            authored,
            installation_bound,
        )?;
        let direct = authored
            .as_ref()
            .into_iter()
            .flat_map(|row| &row.targets)
            .map(|target| target.service);
        Ok((row_for_service_ids(services, rows, direct), authored))
    }
}

/*
    Normalize service reach only after every declaration and trait-parent edge
    has a resolved symbol. Authored names live only in lowering-private
    sidecars and are validated before the published resolved trees are
    returned; normalized rows therefore cannot contain an invalid member or
    retain a parallel spelling contract.
*/
pub(crate) fn normalize_service_reaches(
    program: &mut SymbolResolvedTrees,
    machine_ordinals: &[Option<usize>],
    machine_service_reaches: &[PendingAuthoredServiceReach],
    signature_service_reaches: &[crate::lowering::lowerer::PendingSignatureServiceReach],
    seeded: bool,
    first_roots: crate::lowering::lowerer::RootWatermarks,
    first_storage: crate::lowering::lowerer::StorageWatermarks,
) -> Result<(), Diagnostic> {
    use crate::lowering::lowerer::PendingSignatureLocation;

    let has_new_traits = program.traits.len() > first_roots.traits;
    let has_new_invokes = program
        .tables
        .declarations
        .signature_invokes
        .storage_slice()
        .len()
        > first_storage.signature_invokes;
    if seeded
        && !has_new_traits
        && machine_service_reaches.is_empty()
        && signature_service_reaches.is_empty()
        && !has_new_invokes
    {
        return Ok(());
    }

    let mut services = std::mem::take(&mut program.service_reaches);
    let mut rows = std::mem::take(&mut program.service_reach_rows);
    if has_new_traits {
        let mut boundary_traits = program
            .traits
            .iter()
            .skip(first_roots.traits)
            .filter(|definition| definition.is_boundary)
            .map(|definition| {
                (
                    definition.symbol,
                    definition.name.as_str().to_owned(),
                    program.trait_requirements(definition.requires).to_vec(),
                )
            })
            .collect::<Vec<_>>();
        boundary_traits.sort_by(|left, right| left.1.cmp(&right.1));

        for (symbol, name, _) in &boundary_traits {
            services.intern(*symbol, name);
        }
        for (symbol, _, declared_parents) in &boundary_traits {
            let service = services
                .id_for_symbol(*symbol)
                .expect("registered boundary trait");
            let mut parents = Vec::new();
            for parent in declared_parents {
                if let Some(base) = services.id_for_symbol(parent.symbol) {
                    parents.push(resolve_application(
                        program,
                        &mut services,
                        *symbol,
                        parent,
                        base,
                    )?);
                }
            }
            services.set_parents(service, parents);
        }
    }

    rows.intern(Vec::new());

    // Lowering records one pending reach per newly lowered machine. Conformance
    // selection keeps their order and supplies the final ordinal of each survivor.
    let new_machine_ordinals = &machine_ordinals[first_roots.machines..];
    assert_eq!(machine_service_reaches.len(), new_machine_ordinals.len());
    let mut new_authored_rows = Vec::new();
    for (&ordinal, pending) in new_machine_ordinals.iter().zip(machine_service_reaches) {
        let Some(ordinal) = ordinal else { continue };
        let machine = &program.machines[ordinal];
        let PendingAuthoredServiceReach::Authored {
            keyword_source_spans,
            authored,
        } = pending;
        validate_machine_service_reaches(
            program,
            &services,
            machine,
            authored,
            !keyword_source_spans.is_empty(),
        )?;
        let (row, authored) = pending.resolve(
            program,
            &mut services,
            &mut rows,
            machine.symbol,
            machine.service_reach_is_installation_bound,
        )?;
        if machine.service_reach_row != row {
            program
                .machines
                .mutate_at(ordinal, |machine| machine.service_reach_row = row);
        }
        if let Some(authored) = authored {
            new_authored_rows.push(authored);
        }
    }

    let mut signature_updates = Vec::with_capacity(signature_service_reaches.len());
    for pending in signature_service_reaches {
        let signature = match pending.location {
            PendingSignatureLocation::Trait(handle) => program
                .tables
                .declarations
                .trait_machine_signatures
                .get(handle),
            PendingSignatureLocation::ParameterContract(handle) => program
                .tables
                .declarations
                .data_type_parameters
                .get(handle)
                .kind
                .contract_signature()
                .ok_or_else(|| {
                    Diagnostic::error("pending service reach lost its parameter contract")
                        .with_refusal_kind(
                            diagnostics::ResolutionRefusalKind::ResolutionStateDefect,
                        )
                })?,
            PendingSignatureLocation::RuntimeCallable(handle) => {
                &program
                    .tables
                    .declarations
                    .runtime_callable_contracts
                    .get(handle)
                    .signature
            }
        };
        validate_signature_service_reaches(
            program,
            &services,
            signature,
            &pending.owner,
            &pending.reaches,
        )?;
        let (row, authored) = pending.reaches.resolve(
            program,
            &mut services,
            &mut rows,
            signature.symbol,
            signature.service_reach_is_installation_bound,
        )?;
        signature_updates.push((pending.location, row));
        if let Some(authored) = authored {
            new_authored_rows.push(authored);
        }
    }
    for (location, row) in signature_updates {
        match location {
            PendingSignatureLocation::Trait(handle) => {
                program
                    .tables
                    .declarations
                    .trait_machine_signatures
                    .get_mut(handle)
                    .service_reach_row = row;
            }
            PendingSignatureLocation::ParameterContract(handle) => {
                let parameter = program
                    .tables
                    .declarations
                    .data_type_parameters
                    .get_mut(handle);
                let Some(signature) = parameter.kind.contract_signature_mut() else {
                    return Err(Diagnostic::error(
                        "pending service reach lost its parameter contract",
                    )
                    .with_refusal_kind(diagnostics::ResolutionRefusalKind::ResolutionStateDefect));
                };
                signature.service_reach_row = row;
            }
            PendingSignatureLocation::RuntimeCallable(handle) => {
                program
                    .tables
                    .declarations
                    .runtime_callable_contracts
                    .get_mut(handle)
                    .signature
                    .service_reach_row = row;
            }
        }
    }

    // A refinement is a view of an existing requirement. Its wildcard has no
    // service identity; concrete clauses use the same applications as a signature.
    if has_new_traits {
        let mut refined_rows = Vec::new();
        for declaration in program.traits.iter().skip(first_roots.traits) {
            for clause in &declaration.refinement_clauses {
                let mut direct = Vec::new();
                for reference in &clause.service_reaches {
                    if reference.name.as_str() == "_" {
                        continue;
                    }
                    let service = service_for_name(&program.symbols, &services, &reference.name)
                        .ok_or_else(|| {
                            Diagnostic::error(format!(
                                "refinement clause `reaches` names `{}`, which is not a boundary service",
                                reference.name
                            ))
                            .with_source_span(reference.name.source_span())
                            .with_refusal_kind(
                                diagnostics::ResolutionRefusalKind::InvalidServiceReach,
                            )
                        })?;
                    direct.push(resolve_application(
                        program,
                        &mut services,
                        clause.signature.symbol,
                        reference,
                        service,
                    )?);
                }
                refined_rows.push(row_for_service_ids(&services, &mut rows, direct));
            }
        }
        let mut refined_rows = refined_rows.into_iter();
        let mut index = 0;
        program.roots.traits.for_each_mut(|declaration| {
            let current = index;
            index += 1;
            if current < first_roots.traits {
                return;
            }
            for clause in &mut declaration.refinement_clauses {
                clause.signature.service_reach_row =
                    refined_rows.next().expect("one row per refinement clause");
            }
        });
    }

    if has_new_invokes {
        let parameter_spans = machine_parameter_spans(
            program,
            first_roots,
            first_storage.runtime_callable_contracts,
        );
        bind_invocation_applications(
            program,
            &mut services,
            &parameter_spans,
            first_roots,
            first_storage.runtime_callable_contracts,
        )?;
    }
    program.service_reaches = services;
    program.service_reach_rows = rows;
    program
        .authored_service_reach_rows
        .extend(new_authored_rows);
    Ok(())
}

fn validate_signature_service_reaches(
    program: &SymbolResolvedTrees,
    services: &ServiceReachTable,
    signature: &StateSignature,
    owner: &crate::lowering::lowerer::PendingSignatureOwner,
    reaches: &PendingAuthoredServiceReach,
) -> Result<(), Diagnostic> {
    let PendingAuthoredServiceReach::Authored { authored, .. } = reaches;
    for service in authored {
        if service_for_name(&program.symbols, services, &service.name).is_none() {
            return Err(Diagnostic::error(format!(
                "{} state `{}` declares unknown boundary service `{}`",
                SignatureOwnerDisplay(owner),
                signature.name,
                service.name,
            ))
            .with_refusal_kind(diagnostics::ResolutionRefusalKind::InvalidServiceReach));
        }
    }
    Ok(())
}

struct SignatureOwnerDisplay<'a>(&'a crate::lowering::lowerer::PendingSignatureOwner);

impl fmt::Display for SignatureOwnerDisplay<'_> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.0 {
            crate::lowering::lowerer::PendingSignatureOwner::Trait(name) => {
                write!(formatter, "trait `{name}`")
            }
            crate::lowering::lowerer::PendingSignatureOwner::Requirement(name) => {
                write!(formatter, "machine-parameter requirement `{name}`")
            }
        }
    }
}

fn validate_machine_service_reaches(
    program: &SymbolResolvedTrees,
    services: &ServiceReachTable,
    machine: &Machine,
    authored: &[TraitRequirement],
    is_authored: bool,
) -> Result<(), Diagnostic> {
    for service in authored {
        if service_for_name(&program.symbols, services, &service.name).is_none() {
            return Err(Diagnostic::error(format!(
                "machine `{}` declares unknown boundary service `{}`",
                machine.name, service.name,
            ))
            .with_refusal_kind(diagnostics::ResolutionRefusalKind::InvalidServiceReach));
        }
    }

    if matches!(
        machine.supply_mode,
        source_declarations::MachineSupplyMode::ExternalRealization { .. }
    ) && is_authored
    {
        return Err(Diagnostic::error(format!(
            "external leaf `{}` cannot repeat a `reaches` clause because `via` derives it from the requirement and binding; remove the leaf's `reaches` clause",
            machine.name,
        ))
        .with_refusal_kind(diagnostics::ResolutionRefusalKind::InvalidServiceReach));
    }

    Ok(())
}

fn resolve_authored_service_reach(
    program: &SymbolResolvedTrees,
    services: &mut ServiceReachTable,
    owner: SymbolHandle,
    keyword_source_spans: &[source_text::SourceSpan],
    authored: &[TraitRequirement],
    installation_bound: bool,
) -> Result<Option<AuthoredServiceReachRow>, Diagnostic> {
    if keyword_source_spans.is_empty() {
        if authored.is_empty() {
            return Ok(None);
        }
        return Err(Diagnostic::error(
            "authored service-reach members have no retained `reaches` clause occurrence",
        )
        .with_refusal_kind(diagnostics::ResolutionRefusalKind::ResolutionStateDefect));
    }

    let targets = authored
        .iter()
        .map(|reference| {
            let name = &reference.name;
            let service = service_for_name(&program.symbols, services, name).ok_or_else(|| {
                Diagnostic::error(format!(
                "authored service-reach member `{name}` lost its exact boundary-service identity"
            ))
            .with_refusal_kind(diagnostics::ResolutionRefusalKind::ResolutionStateDefect)
            })?;
            let service = resolve_application(program, services, owner, reference, service)?;
            Ok(AuthoredServiceReachTarget {
                service,
                source_span: name.source_span(),
            })
        })
        .collect::<Result<Vec<_>, Diagnostic>>()?;
    Ok(Some(AuthoredServiceReachRow {
        owner,
        keyword_source_spans: keyword_source_spans.to_vec(),
        targets,
        installation_bound,
    }))
}

fn resolve_application(
    program: &SymbolResolvedTrees,
    services: &mut ServiceReachTable,
    owner: SymbolHandle,
    reference: &TraitRequirement,
    service: ServiceReachId,
) -> Result<ServiceReachId, Diagnostic> {
    let declaration = services
        .definition(service)
        .and_then(|row| program.trait_definition(row.symbol))
        .ok_or_else(|| {
            Diagnostic::error("an effect reference has no exact boundary declaration")
                .with_refusal_kind(diagnostics::ResolutionRefusalKind::ResolutionStateDefect)
        })?;
    let generic =
        !declaration.type_parameters.is_empty() || !declaration.lifetime_parameters.is_empty();
    let applied = !reference.arguments.is_empty() || !reference.lifetime_arguments.is_empty();
    if applied && !generic {
        return Err(Diagnostic::error(format!(
            "boundary service `{}` has no static or lifetime parameters",
            reference.name
        ))
        .with_source_span(reference.name.source_span())
        .with_refusal_kind(diagnostics::ResolutionRefusalKind::InvalidServiceReach));
    }
    if !applied && generic {
        let mut parameters = declaration
            .lifetime_parameters
            .iter()
            .map(|parameter| {
                let text = parameter.as_str();
                if text.starts_with('\'') {
                    text.to_owned()
                } else {
                    format!("'{text}")
                }
            })
            .collect::<Vec<_>>();
        parameters.extend(
            program
                .tables
                .declarations
                .data_type_parameters
                .span_or_empty(declaration.type_parameters)
                .iter()
                .map(|parameter| parameter.name.as_str().to_owned()),
        );
        let form = format!("{}<{}>", reference.name, parameters.join(", "));
        return Err(Diagnostic::error(format!(
            "boundary service `{}` requires an explicit application such as `{form}`",
            reference.name
        ))
        .with_source_span(reference.name.source_span())
        .with_refusal_kind(diagnostics::ResolutionRefusalKind::InvalidServiceReach));
    }
    if !applied {
        return Ok(service);
    }
    let mut arguments = reference.clone();
    arguments.symbol = declaration.symbol;
    Ok(services.intern_application(
        declaration.symbol,
        declaration.name.as_str(),
        Some(ServiceReachApplication {
            lexical_owner: owner,
            arguments,
        }),
    ))
}

/// The same declaration/application lookup serves both axes. An invocation
/// that names a parameter remains an entry in the lexical parameter scope.
fn bind_invocation_applications(
    program: &mut SymbolResolvedTrees,
    services: &mut ServiceReachTable,
    parameter_spans: &[arena::HandleSpan<TypeParameter>],
    first_roots: crate::lowering::lowerer::RootWatermarks,
    first_runtime_callable: usize,
) -> Result<(), Diagnostic> {
    use crate::source_resolved::signature::InvocationReference;
    let static_contracts = parameter_spans
        .iter()
        .flat_map(|span| {
            program
                .tables
                .declarations
                .data_type_parameters
                .span_or_empty(*span)
        })
        .filter_map(|parameter| match &parameter.kind {
            crate::source_resolved::data::TypeParameterKind::Machine { contract } => {
                contract.structural()
            }
            _ => None,
        });
    let signatures = program
        .machines
        .iter()
        .skip(first_roots.machines)
        .filter_map(|machine| {
            let entry =
                program.machine_state(*program.machine_state_handles(machine.states).first()?);
            Some((
                machine.symbol,
                machine.invokes,
                program.state_parameters(entry.parameters),
            ))
        })
        .chain(
            program
                .traits
                .iter()
                .skip(first_roots.traits)
                .flat_map(|declaration| program.trait_machine_signatures(declaration.machines))
                .chain(
                    program
                        .tables
                        .declarations
                        .runtime_callable_contracts
                        .iter_from(first_runtime_callable)
                        .map(|(_, contract)| &contract.signature),
                )
                .chain(static_contracts)
                .map(|signature| {
                    (
                        signature.symbol,
                        signature.invokes,
                        program.state_parameters(signature.parameters),
                    )
                }),
        );
    let mut selected = Vec::new();
    for (owner, span, parameters) in signatures {
        for (handle, reference) in span.handles().zip(program.signature_invokes(span)) {
            let InvocationReference::Name(reference) = reference else {
                continue;
            };
            let name = &reference.name;
            let applied =
                !reference.arguments.is_empty() || !reference.lifetime_arguments.is_empty();
            let is_parameter = parameters
                .iter()
                .any(|parameter| parameter.name.as_str() == name.as_str());
            let service = if is_parameter {
                None
            } else {
                service_for_name(&program.symbols, services, name)
            };
            if let Some(service) = service {
                let service = resolve_application(program, services, owner, reference, service)?;
                selected.push((
                    handle,
                    InvocationReference::Service {
                        name: name.clone(),
                        service,
                    },
                ));
            } else if applied {
                return Err(Diagnostic::error(format!(
                    "invocation target `{name}` takes arguments only when it names a boundary service"
                ))
                .with_source_span(name.source_span())
                .with_refusal_kind(diagnostics::ResolutionRefusalKind::InvalidServiceReach));
            }
        }
    }
    for (handle, reference) in selected {
        *program
            .tables
            .declarations
            .signature_invokes
            .get_mut(handle) = reference;
    }
    Ok(())
}

fn machine_parameter_spans(
    program: &SymbolResolvedTrees,
    first_roots: crate::lowering::lowerer::RootWatermarks,
    first_runtime_callable: usize,
) -> Vec<arena::HandleSpan<TypeParameter>> {
    let mut roots = program
        .data_definitions
        .iter()
        .skip(first_roots.data_definitions)
        .map(|definition| definition.type_parameters)
        .chain(
            program
                .machines
                .iter()
                .skip(first_roots.machines)
                .map(|machine| machine.type_parameters),
        )
        .chain(
            program
                .traits
                .iter()
                .skip(first_roots.traits)
                .map(|definition| definition.type_parameters),
        )
        .collect::<Vec<_>>();
    for definition in program.traits.iter().skip(first_roots.traits) {
        roots.extend(
            program
                .trait_machine_signatures(definition.machines)
                .iter()
                .map(|signature| signature.type_parameters),
        );
    }

    roots.extend(
        program
            .tables
            .declarations
            .runtime_callable_contracts
            .iter_from(first_runtime_callable)
            .map(|(_, contract)| contract.signature.type_parameters),
    );

    let type_parameters = &program.tables.declarations.data_type_parameters;
    let mut spans = Vec::new();
    for root in roots {
        collect_parameter_spans(type_parameters, root, &mut spans);
    }
    spans
}

fn collect_parameter_spans(
    arena: &arena::Arena<TypeParameter>,
    span: arena::HandleSpan<TypeParameter>,
    spans: &mut Vec<arena::HandleSpan<TypeParameter>>,
) {
    use crate::source_resolved::data::TypeParameterKind;
    if span.is_empty() || spans.contains(&span) {
        return;
    }
    spans.push(span);
    for parameter in arena.span_or_empty(span) {
        if let TypeParameterKind::Machine { contract } = &parameter.kind
            && let Some(contract) = contract.structural()
        {
            collect_parameter_spans(arena, contract.type_parameters, spans);
        }
    }
}

fn row_for_service_ids(
    services: &ServiceReachTable,
    rows: &mut ServiceReachRowTable,
    service_ids: impl IntoIterator<Item = ServiceReachId>,
) -> ServiceReachRowId {
    let mut members = Vec::new();
    for service in service_ids {
        services.extend_closure(service, &mut members);
    }
    rows.intern(members)
}

fn service_for_name(
    symbols: &SymbolTable,
    services: &ServiceReachTable,
    name: &DiagnosticName,
) -> Option<ServiceReachId> {
    let symbol = symbols.find_top_level_by_name_and_kinds_from_source(
        name.as_str(),
        &[SymbolKind::Trait],
        name.source_span(),
    )?;
    services.id_for_symbol(symbol)
}

#[cfg(test)]
mod tests {
    use crate::resolver::resolve_complete as resolve;
    use crate::source_resolved::trait_definition::ConformanceRowSource;

    #[test]
    fn overriding_one_default_preserves_the_next_machines_reach() {
        // Both defaults are synthesized. The explicit read removes the first
        // default and the inherited write moves into its place.
        let text = r#"
            public boundary trait Input {}
            public boundary trait Output {}
            trait Device {
                machine read() -> u64 reaches Input { 1u64 }
                machine write() -> u64 reaches Output { 2u64 }
            }
            Driver satisfies Device {
                machine read() -> u64 reaches Input { 3u64 }
            }
        "#;
        let trees = resolve(crate::tests::source_request(text)).unwrap();
        let driver = trees.conformances.iter().next().unwrap();
        assert_eq!(driver.rows.len(), 2);
        for (requirement, source, service) in [
            ("read", ConformanceRowSource::Inline, "Input"),
            ("write", ConformanceRowSource::TraitDefault, "Output"),
        ] {
            let row = driver
                .rows
                .iter()
                .find(|row| row.requirement_name.as_str() == requirement)
                .unwrap();
            assert_eq!(row.source, source);
            let machine = trees.machine(row.realization_machine).unwrap();
            let expected = trees.service_reaches.id_for_name(service).unwrap();
            assert_eq!(
                trees.service_reach_rows.services(machine.service_reach_row),
                &[expected]
            );
            let authored = trees
                .authored_service_reach_rows_for(machine.symbol)
                .collect::<Vec<_>>();
            assert_eq!(authored.len(), 1);
            assert_eq!(authored[0].targets[0].service, expected);
        }
    }

    #[test]
    fn bare_parameterized_boundary_service_is_rejected_at_every_effect_use() {
        let cases = [
            (
                "checked body reaches",
                "boundary trait Sensor<const Id: u64> {} machine read() reaches Sensor {}",
                "Sensor<Id>",
            ),
            (
                "checked body invokes",
                "boundary trait Sensor<const Id: u64> {} machine read() invokes Sensor {}",
                "Sensor<Id>",
            ),
            (
                "boundary requirement reaches",
                "boundary trait Sensor<const Id: u64> {} boundary trait Wrapper { machine read() reaches Sensor; }",
                "Sensor<Id>",
            ),
            (
                "trait requirement reaches",
                "boundary trait Sensor<const Id: u64> {} trait Wrapper { machine read() reaches Sensor; }",
                "Sensor<Id>",
            ),
            (
                "runtime callable reaches",
                "boundary trait Sensor<const Id: u64> {} data Op = machine() reaches Sensor;",
                "Sensor<Id>",
            ),
            (
                "boundary parent",
                "boundary trait Sensor<const Id: u64> {} boundary trait Child: Sensor {}",
                "Sensor<Id>",
            ),
            (
                "lifetime and const parameters",
                "boundary trait Sensor<'a, const Id: u64> {} machine read() reaches Sensor {}",
                "Sensor<'a, Id>",
            ),
        ];
        for (label, text, expected_form) in cases {
            let errors = resolve(crate::tests::source_request(text))
                .expect_err(&format!("{label} must reject bare Sensor"));
            assert!(
                errors.iter().any(|error| {
                    error.refusal_kind
                        == Some(diagnostics::ResolutionRefusalKind::InvalidServiceReach.into())
                        && error.message.contains(expected_form)
                        && error.source_span.is_some()
                }),
                "{label}: {errors:?}"
            );
        }
    }

    #[test]
    fn reaches_wildcard_is_rejected_outside_refinements() {
        for (label, text) in [
            ("callable alias", "data Op = machine() reaches _;"),
            (
                "boundary requirement",
                "boundary trait Host { machine op() reaches _; }",
            ),
            (
                "ordinary trait requirement",
                "trait Op { machine run() reaches _; }",
            ),
            ("checked machine", "machine run() reaches _ {}"),
        ] {
            let errors = resolve(crate::tests::source_request(text))
                .expect_err(&format!("{label} must reject `reaches _`"));
            assert!(
                errors.iter().any(|error| {
                    error.refusal_kind
                        == Some(diagnostics::ResolutionRefusalKind::InvalidServiceReach.into())
                }),
                "{label}: {errors:?}"
            );
        }
    }
}
