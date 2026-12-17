//! Publish the selected map's complete declaration data with its actual calls.
//! These records describe the choice; the normal conformance witnesses still
//! establish refinement, and invocation admission still establishes permission.

use super::{nominal, requirement_application};
use crate::read::{DeclarationSelection, Program};
use crate::source_state::TypedTrees;
use crate::source_state::expression::StaticMachineArgument;
use crate::source_state::type_identity::NormalizedTypeIdentity;
use semantic_vocabulary::{ContractId, MachineId};
use std::borrow::Cow;
use symbols::SymbolHandle;
use terminal_psi::{
    ClosedConformanceApplication, ClosedConformanceCallableResult,
    ClosedConformanceParameterBinding, ClosedConformanceParameterKind,
    ClosedConformanceRealizationCallable, ClosedConformanceRow, ClosedConformanceSchema,
    ClosedConformanceSchemaKind, ClosedConformanceStaticApplication, NominalDeclarationIdentity,
    StaticRequirementDispatch, TargetMachineCallable, TerminalIdentityTableBuilder,
    TerminalMachineResult, TerminalModule,
};

/// A selected public header's link to its closed application, with the
/// public signature's declared lifetime groups the header publishes.
type HeaderLink = (
    ContractId,
    usize,
    StaticRequirementDispatch,
    Option<Vec<terminal_psi::DeclaredResultLifetime>>,
);

/// The reader has already selected the physical body before its callable
/// commitment and the portable conformance record can be published.
pub(super) fn source_selection<'r>(
    program: &'r Program<'_>,
    required: ContractId,
) -> Result<(ContractId, &'r DeclarationSelection), &'static str> {
    let original = *program
        .declaration_representatives
        .get(required)
        .ok_or("selected public contract lost its construction representative")?;
    let selected = program
        .declarations
        .get(original)
        .and_then(|contract| contract.selection.as_ref())
        .ok_or("selected public contract lost its source application")?;
    Ok((original, selected))
}

struct Demand<'a> {
    key: (MachineId, NormalizedTypeIdentity),
    header: Option<(ContractId, ContractId)>,
    body: MachineId,
    owner: SymbolHandle,
    operand: Cow<'a, StaticMachineArgument>,
    declaring_trait: SymbolHandle,
    requirement: SymbolHandle,
    applied_requirement: SymbolHandle,
}

pub(super) fn publish(
    typed: &TypedTrees,
    program: &Program<'_>,
    sources: &[(source_text::SourceId, [u8; 32])],
    undeclared: &[(MachineId, &'static str)],
    module: &mut TerminalModule,
    identities: &mut TerminalIdentityTableBuilder,
) -> Result<Vec<HeaderLink>, &'static str> {
    let mut demands = Vec::new();
    let operand_identity = |operand: &StaticMachineArgument, owner| {
        typed
            .declared_static_operand_identity(
                crate::source_state::type_identity::DeclaredStaticOperandIdentityRequest {
                    operand:
                        crate::source_state::type_identity::IndexIdentityArgument::StaticArgument(
                            operand,
                        ),
                    lexical_owner: owner,
                    binders: &[],
                    lifetime_binders: &[],
                    exact_toolchain_sources: sources,
                },
            )
            .ok_or("selected application has no complete argument identity")
    };
    for machine in &module.machines {
        for invocation in machine.module_invocations() {
            let Some(required) = invocation.inputs.required_contract else {
                continue;
            };
            let (original, selected) = source_selection(program, required)?;
            if selected.body != invocation.inputs.callee {
                return Err("selected public contract names another physical implementation");
            }
            let header = program
                .declarations
                .get(original)
                .ok_or("selected header lost its public contract")?;
            demands.push(Demand {
                key: (
                    machine.id,
                    operand_identity(&selected.operand, selected.owner)?,
                ),
                header: Some((required, original)),
                body: selected.body,
                owner: selected.owner,
                operand: Cow::Borrowed(&selected.operand),
                declaring_trait: selected.dispatch.declaring_trait,
                requirement: selected.dispatch.requirement,
                applied_requirement: header.source.symbol,
            });
        }
    }
    let symbol_to_machine: Option<Vec<((u32, u32), MachineId)>> =
        if !program.applied_operations.is_empty() && program.symbols.len() > 16 {
            let mut entries: Vec<_> = program
                .symbols
                .iter()
                .map(|(id, symbol)| ((symbol.arena_index(), symbol.generation()), id))
                .collect();
            if !entries.is_sorted_by_key(|(key, _)| *key) {
                entries.sort_unstable_by_key(|(key, _)| *key);
            }
            Some(entries)
        } else {
            None
        };
    for operation in &program.applied_operations {
        if operation.realization == operation.requirement {
            continue;
        }
        let Some(body) = (match &symbol_to_machine {
            Some(entries) => entries
                .binary_search_by_key(
                    &(
                        operation.realization.arena_index(),
                        operation.realization.generation(),
                    ),
                    |(key, _)| *key,
                )
                .ok()
                .map(|slot| entries[slot].1),
            None => program
                .symbols
                .iter()
                .find_map(|(id, symbol)| (*symbol == operation.realization).then_some(id)),
        }) else {
            continue;
        };
        let conformance = typed
            .conformance_by_symbol(operation.supplier)
            .ok_or("selected operation lost its supplier")?;
        let row = conformance
            .rows
            .iter()
            .find(|row| {
                row.requirement == operation.requirement
                    && row.realization_machine == operation.realization
            })
            .ok_or("selected operation has no matching implementation row")?;
        let owner = *program
            .symbols
            .get(operation.owner)
            .ok_or("selected operation has no source owner")?;
        let operand = StaticMachineArgument {
            symbol: operation.supplier,
            ..Default::default()
        };
        demands.push(Demand {
            key: (operation.owner, operand_identity(&operand, owner)?),
            header: None,
            body,
            owner,
            operand: Cow::Owned(operand),
            declaring_trait: row.declaring_trait,
            requirement: row.requirement,
            applied_requirement: row.requirement,
        });
    }
    if demands.is_empty() {
        publish_direct_machine_conformers(typed, program, sources, module, identities)?;
        return Ok(Vec::new());
    }
    if demands.len() > 1 {
        if !demands.is_sorted_by_key(|demand| {
            (
                demand.key,
                demand.header,
                demand.body,
                demand.requirement.arena_index(),
            )
        }) {
            demands.sort_unstable_by_key(|demand| {
                (
                    demand.key,
                    demand.header,
                    demand.body,
                    demand.requirement.arena_index(),
                )
            });
        }
        demands.dedup_by(|right, left| {
            right.key == left.key
                && right.header == left.header
                && right.body == left.body
                && right.requirement == left.requirement
        });
    }
    let mut links = Vec::with_capacity(demands.len());
    let mut start = 0;
    while start < demands.len() {
        let mut end = start + 1;
        while end < demands.len() && demands[end].key == demands[start].key {
            end += 1;
        }
        let group = &demands[start..end];
        let operand = &group[0].operand;
        let source_owner = group[0].owner;
        let selected = typed
            .conformance_by_symbol(operand.symbol)
            .ok_or("selected map lost its actual conformance declaration")?;
        let parameters = typed.conformance_type_parameters(selected);
        let raw_arguments = operand
            .application
            .as_ref()
            .map_or(&[][..], |application| application.arguments.as_ref());
        let raw_lifetimes = operand.application.as_ref().map_or(&[][..], |application| {
            application.lifetime_arguments.as_ref()
        });
        if operand
            .application
            .as_ref()
            .is_some_and(|application| application.member.is_valid())
            || parameters.len() != raw_arguments.len()
            || selected.lifetime_parameters.len() != raw_lifetimes.len()
        {
            return Err("selected map does not bind its complete declared argument list");
        }
        let references = raw_arguments
            .iter()
            .map(|argument| {
                if typed
                    .type_reference_table
                    .contains_type_reference(argument.type_reference)
                {
                    Ok(argument.type_reference)
                } else {
                    Err("selected map argument has no retained source reference")
                }
            })
            .collect::<Result<Vec<_>, _>>()?;
        let scope =
            crate::source_state::trait_definition::AppliedTraitScope::from_conformance_application(
                typed,
                selected,
                crate::source_state::trait_definition::TraitApplicationArguments {
                    lexical_owner: source_owner,
                    enclosing_data_applications: &[],
                    arguments: &references,
                    lifetimes: raw_lifetimes,
                },
            )
            .ok_or("selected map lost its complete applied trait scope")?;
        let mut telescope = Vec::with_capacity(parameters.len() + raw_lifetimes.len());
        for (parameter, argument) in selected.lifetime_parameters.iter().zip(raw_lifetimes) {
            let argument = crate::source_state::type_identity::portable_applied_lifetime_identity(
                typed,
                argument.as_str(),
                source_owner,
                &[],
            )
            .and_then(|identity| typed.type_identity_text(identity))
            .filter(|identity| !identity.is_empty())
            .ok_or("selected map has an unresolved lifetime argument")?;
            telescope.push(ClosedConformanceParameterBinding {
                parameter: parameter.as_str().to_owned(),
                kind: ClosedConformanceParameterKind::Lifetime,
                argument,
            });
        }
        for (parameter, argument) in parameters.iter().zip(raw_arguments) {
            use crate::source_state::data::TypeParameterKind;
            let kind = match parameter.kind {
                TypeParameterKind::Type => ClosedConformanceParameterKind::Type,
                TypeParameterKind::Const { .. } | TypeParameterKind::Value { .. } => {
                    ClosedConformanceParameterKind::Const
                }
                TypeParameterKind::Machine { .. } | TypeParameterKind::Implementation => {
                    ClosedConformanceParameterKind::Machine
                }
                TypeParameterKind::Proposition { .. } => {
                    return Err("selected map needs its complete proposition parameter contract");
                }
                TypeParameterKind::Proof { .. } => {
                    return Err("logical evidence is not an executable map argument");
                }
            };
            let argument = typed
                .declared_static_operand_identity(
                    crate::source_state::type_identity::DeclaredStaticOperandIdentityRequest {
                        operand: crate::source_state::type_identity::IndexIdentityArgument::StaticArgument(
                            argument,
                        ),
                        lexical_owner: source_owner,
                        binders: &[],
                        lifetime_binders: &[],
                        exact_toolchain_sources: sources,
                    },
                )
                .and_then(|identity| typed.type_identity_text(identity))
                .filter(|identity| !identity.is_empty())
                .ok_or("selected map argument has no exact declared identity")?;
            telescope.push(ClosedConformanceParameterBinding {
                parameter: parameter.name.as_str().to_owned(),
                kind,
                argument,
            });
        }
        let trait_lifetime_arguments = scope
            .portable_lifetime_arguments(typed)
            .ok_or("selected map trait has unresolved lifetime arguments")?
            .into_iter()
            .map(|identity| {
                typed
                    .type_identity_text(identity)
                    .filter(|identity| !identity.is_empty())
                    .ok_or("selected trait lifetime has no exact identity")
            })
            .collect::<Result<Vec<_>, _>>()?;
        let trait_arguments = typed
            .trait_type_parameters(scope.declaration)
            .iter()
            .map(|parameter| {
                scope
                    .portable_parameter_identity(typed, parameter.symbol)
                    .and_then(|identity| typed.type_identity_text(identity))
                    .filter(|identity| !identity.is_empty())
                    .ok_or("selected trait argument has no exact identity")
            })
            .collect::<Result<Vec<_>, _>>()?;
        let mut application = ClosedConformanceApplication {
            owner: group[0].key.0,
            declaration_identity: nominal(typed, sources, selected.symbol, identities)?,
            telescope,
            trait_identity: nominal(typed, sources, selected.trait_symbol, identities)?,
            trait_lifetime_arguments,
            trait_arguments,
            realization_callables: Vec::new(),
            schemas: Vec::new(),
            static_applications: Vec::new(),
            rows: Vec::new(),
            report_fingerprint: 0,
            commitment: Default::default(),
        };
        let mut source_schemas = Vec::with_capacity(selected.rows.len());
        for row in &selected.rows {
            let (declaring, required) = typed
                .trait_machine_signature(row.requirement)
                .filter(|(owner, _)| owner.symbol == row.declaring_trait)
                .ok_or("selected map row lost its exact public declaration")?;
            let declaring_scope = scope
                .declaring_scope(typed, row.declaring_trait)
                .ok_or("selected map row lost its applied declaring scope")?;
            let applied = typed
                .conformance_requirement_header(&declaring_scope, required.symbol)
                .or_else(|| {
                    (declaring.type_parameters.is_empty()
                        && declaring.lifetime_parameters.is_empty())
                    .then_some(required)
                })
                .ok_or("selected map row has no complete applied requirement signature")?;
            let required_identity =
                typed.trait_requirement_callable_identity_text(declaring, applied);
            let public_identity =
                typed.trait_requirement_callable_identity_text(declaring, required);
            if required_identity.is_empty() || public_identity.is_empty() {
                return Err("selected map row has no exact public callable identity");
            }
            let (definition, parameter_kinds) =
                typed.requirement_schema_definition(declaring, required)?;
            let generic = !required.lifetime_parameters.is_empty() || !parameter_kinds.is_empty();
            let schema = ClosedConformanceSchema {
                requirement_declaration: NominalDeclarationIdentity::new(nominal(
                    typed,
                    sources,
                    required.symbol,
                    identities,
                )?),
                declaring_trait_identity: nominal(typed, sources, declaring.symbol, identities)?,
                public_requirement_identity: identities.intern(&public_identity),
                requirement_identity: identities.intern(&required_identity),
                realization_identity: nominal(typed, sources, row.realization_machine, identities)?,
                definition,
                kind: if generic {
                    ClosedConformanceSchemaKind::Open
                } else {
                    ClosedConformanceSchemaKind::Nongeneric
                },
                lifetime_parameter_count: u32::try_from(required.lifetime_parameters.len())
                    .map_err(|_| "requirement lifetime count overflows")?,
                parameter_kinds,
                finite_tuples: None,
            };
            if !generic {
                application.rows.push(ClosedConformanceRow {
                    requirement_declaration: schema.requirement_declaration.clone(),
                    declaring_trait_identity: schema.declaring_trait_identity,
                    public_requirement_identity: schema.public_requirement_identity,
                    family_tuple: Vec::new(),
                    requirement_identity: schema.requirement_identity,
                    realization_identity: schema.realization_identity,
                    realization_callable_identity: None,
                });
            }
            source_schemas.push((
                (
                    row.declaring_trait.arena_index(),
                    row.declaring_trait.generation(),
                ),
                (row.requirement.arena_index(), row.requirement.generation()),
                schema.declaring_trait_identity,
                schema.public_requirement_identity,
            ));
            application.schemas.push(schema);
        }
        if source_schemas.len() > 1 {
            if !source_schemas
                .is_sorted_by_key(|(declaring, requirement, _, _)| (*declaring, *requirement))
            {
                source_schemas.sort_unstable_by_key(|(declaring, requirement, _, _)| {
                    (*declaring, *requirement)
                });
            }
            if source_schemas
                .windows(2)
                .any(|pair| (pair[0].0, pair[0].1) == (pair[1].0, pair[1].1))
            {
                return Err("selected map repeats an original requirement row");
            }
        }
        if application.schemas.len() > 1
            && !application.schemas.is_sorted_by(|left, right| {
                (
                    identities.text(left.declaring_trait_identity),
                    identities.text(left.public_requirement_identity),
                ) <= (
                    identities.text(right.declaring_trait_identity),
                    identities.text(right.public_requirement_identity),
                )
            })
        {
            application.schemas.sort_unstable_by(|left, right| {
                (
                    identities.text(left.declaring_trait_identity),
                    identities.text(left.public_requirement_identity),
                )
                    .cmp(&(
                        identities.text(right.declaring_trait_identity),
                        identities.text(right.public_requirement_identity),
                    ))
            });
        }
        if application.rows.len() > 1
            && !application.rows.is_sorted_by(|left, right| {
                (
                    identities.text(left.declaring_trait_identity),
                    identities.text(left.public_requirement_identity),
                ) <= (
                    identities.text(right.declaring_trait_identity),
                    identities.text(right.public_requirement_identity),
                )
            })
        {
            application.rows.sort_unstable_by(|left, right| {
                (
                    identities.text(left.declaring_trait_identity),
                    identities.text(left.public_requirement_identity),
                )
                    .cmp(&(
                        identities.text(right.declaring_trait_identity),
                        identities.text(right.public_requirement_identity),
                    ))
            });
        }
        let application_index = module.proofs.closed_conformance_applications.len();
        for demand in group {
            let body = demand.body;
            let source_schema = source_schemas
                .binary_search_by_key(
                    &(
                        (
                            demand.declaring_trait.arena_index(),
                            demand.declaring_trait.generation(),
                        ),
                        (
                            demand.requirement.arena_index(),
                            demand.requirement.generation(),
                        ),
                    ),
                    |(declaring, requirement, _, _)| (*declaring, *requirement),
                )
                .ok()
                .and_then(|position| source_schemas.get(position))
                .ok_or("selected call has no exact original requirement row")?;
            let schema_key = (
                identities.text(source_schema.2),
                identities.text(source_schema.3),
            );
            let schema = application
                .schemas
                .binary_search_by(|schema| {
                    (
                        identities.text(schema.declaring_trait_identity),
                        identities.text(schema.public_requirement_identity),
                    )
                        .cmp(&schema_key)
                })
                .ok()
                .and_then(|position| application.schemas.get(position))
                .ok_or("selected call lost its prepared requirement schema")?;
            let machine = module
                .machine(body)
                .ok_or("selected map has no emitted implementation")?;
            let declared = machine.declaration.as_ref().ok_or_else(|| {
                undeclared.iter().find(|(id, _)| *id == body).map_or(
                    "selected implementation has no exact source declaration",
                    |(_, reason)| *reason,
                )
            })?;
            let callable = identities
                .text(declared.callable)
                .filter(|identity| !identity.is_empty())
                .ok_or("selected implementation lost its callable identity")?;
            let callable = terminal_psi::CheckedMachineDeclaration::callable_evidence_identity(
                callable,
                declared
                    .specialization
                    .as_ref()
                    .map(|specialization| &specialization.commitment),
            );
            let callable = identities.intern(&callable);
            let arguments = match typed.closed_requirement_application(demand.applied_requirement) {
                Some(closed) => requirement_application(typed, sources, &closed, identities)?.1,
                // A lifetime-only method still has an open schema: its
                // binders are fresh at each call, not a finite method tuple.
                // The retained definition keeps their count and relations;
                // only non-lifetime parameters occupy method_arguments.
                None if schema.parameter_kinds.is_empty() => Vec::new(),
                None => return Err("selected generic member lost its actual closed application"),
            };
            let result = match &machine.result {
                TerminalMachineResult::Unit => ClosedConformanceCallableResult::Unit,
                TerminalMachineResult::Scalar(result) => {
                    ClosedConformanceCallableResult::Scalar(result.scalar_type)
                }
                TerminalMachineResult::Structural(result) => {
                    ClosedConformanceCallableResult::Structural(result.structural_type)
                }
            };
            if schema.kind == ClosedConformanceSchemaKind::Nongeneric
                && let Some(row) = application.rows.iter_mut().find(|row| {
                    row.declaring_trait_identity == schema.declaring_trait_identity
                        && row.public_requirement_identity == schema.public_requirement_identity
                        && row.requirement_identity == schema.requirement_identity
                        && row.requirement_declaration == schema.requirement_declaration
                })
            {
                row.realization_callable_identity = Some(callable);
            }
            application
                .realization_callables
                .push(ClosedConformanceRealizationCallable {
                    source_callable_identity: callable,
                    callable: TargetMachineCallable::Machine(body),
                    result,
                });
            application
                .static_applications
                .push(ClosedConformanceStaticApplication {
                    public_requirement_identity: schema.public_requirement_identity,
                    realization_identity: schema.realization_identity,
                    source_callable_identity: callable,
                    callable: TargetMachineCallable::Machine(body),
                    application_commitment: declared
                        .specialization
                        .as_ref()
                        .map(|specialization| specialization.commitment),
                    method_arguments: arguments,
                });
            if let Some((required, original)) = demand.header {
                let contract = program
                    .declarations
                    .get(original)
                    .ok_or("selected header lost its public contract")?;
                let result_lifetimes = program.declared_result_lifetimes(
                    body,
                    &contract.signature,
                    &module.types.structural_types,
                )?;
                links.push((
                    required,
                    application_index,
                    StaticRequirementDispatch {
                        conformance_application_report_fingerprint: 0,
                        conformance_application_commitment: Default::default(),
                        public_requirement_identity: schema.public_requirement_identity,
                        declaring_trait_identity: schema.declaring_trait_identity,
                        requirement_identity: schema.requirement_identity,
                        realization_identity: schema.realization_identity,
                        realization_callable_identity: callable,
                        realization: body,
                    },
                    result_lifetimes,
                ));
            }
        }
        if application.realization_callables.len() > 1 {
            if !application
                .realization_callables
                .is_sorted_by(|left, right| {
                    identities.text(left.source_callable_identity)
                        <= identities.text(right.source_callable_identity)
                })
            {
                application
                    .realization_callables
                    .sort_unstable_by(|left, right| {
                        identities
                            .text(left.source_callable_identity)
                            .cmp(&identities.text(right.source_callable_identity))
                    });
            }
            application.realization_callables.dedup();
        }
        if application.static_applications.len() == 1 {
            terminal_semantics::closed_conformances::static_application_order_key(
                identities.as_table(),
                &application.static_applications[0],
            )?;
        } else if application.static_applications.len() > 1 {
            let mut keys = application
                .static_applications
                .iter()
                .enumerate()
                .map(|(index, row)| {
                    terminal_semantics::closed_conformances::static_application_order_key(
                        identities.as_table(),
                        row,
                    )
                    .map(|key| (key, index))
                })
                .collect::<Result<Vec<_>, _>>()?;
            if !keys.is_sorted_by(|left, right| left.0 <= right.0) {
                keys.sort_unstable_by(|left, right| left.0.cmp(&right.0));
                let mut rows = std::mem::take(&mut application.static_applications)
                    .into_iter()
                    .map(Some)
                    .collect::<Vec<_>>();
                for (_, index) in keys {
                    application.static_applications.push(
                        rows.get_mut(index)
                            .and_then(Option::take)
                            .ok_or("selected method order lost its emitted row")?,
                    );
                }
            }
            application.static_applications.dedup();
        }
        application.commitment = terminal_psi::closed_conformance_application_commitment(
            identities.as_table(),
            &application,
        );
        application.report_fingerprint =
            terminal_psi::closed_conformance_application_report_fingerprint(
                identities.as_table(),
                &application,
            );
        module
            .proofs
            .closed_conformance_applications
            .push(application);
        start = end;
    }
    publish_direct_machine_conformers(typed, program, sources, module, identities)?;
    Ok(links)
}

pub(super) fn has_direct_machine_conformers(
    typed: &TypedTrees,
    program: &Program<'_>,
    module: &TerminalModule,
) -> bool {
    module.machines.iter().any(|machine| {
        if machine.declaration.is_none() {
            return false;
        }
        let Some(&symbol) = program.symbols.get(machine.id) else {
            return false;
        };
        let Some(src_machine) = typed.machine_by_symbol(symbol) else {
            return false;
        };
        if let Some((_, row)) = typed.owned_conformance_realization(symbol) {
            return typed
                .trait_machine_signature(row.requirement)
                .is_some_and(|(owner, _)| {
                    owner.symbol == row.declaring_trait && !owner.is_boundary
                });
        }
        let Some([edge]) = typed.machine_trait_conformances(src_machine).as_array() else {
            return false;
        };
        if edge.external_binding.is_some()
            || edge.external_binding_source_span.is_some()
            || edge.via_expression.is_valid()
        {
            return false;
        }
        typed
            .trait_machine_signature(edge.requirement_symbol)
            .is_some_and(|(owner, _)| owner.symbol == edge.symbol && !owner.is_boundary)
    })
}

/// Standalone `machine M(...) satisfies Trait::req` conformers and inline
/// `Impl satisfies Trait { machine req(...) }` conformers invoked directly
/// without a `required_contract` wrapper still route through their requirement
/// (conformances.md, "A conformer's name is its routed entry"). Publish their
/// checked conformance witness so Terminal Psi domain issuance
/// (`CheckedRequirement`) can verify their authority.
fn publish_direct_machine_conformers(
    typed: &TypedTrees,
    program: &Program<'_>,
    sources: &[(source_text::SourceId, [u8; 32])],
    module: &mut TerminalModule,
    identities: &mut TerminalIdentityTableBuilder,
) -> Result<(), &'static str> {
    let covered_machines: Vec<MachineId> =
        if module.proofs.closed_conformance_applications.is_empty() {
            Vec::new()
        } else {
            let mut covered: Vec<MachineId> = module
                .proofs
                .closed_conformance_applications
                .iter()
                .flat_map(|application| {
                    application
                        .realization_callables
                        .iter()
                        .filter_map(|callable| match callable.callable {
                            TargetMachineCallable::Machine(id) => Some(id),
                            _ => None,
                        })
                })
                .collect();
            if covered.len() > 1 {
                if !covered.is_sorted() {
                    covered.sort_unstable();
                }
                covered.dedup();
            }
            covered
        };
    let mut applications = Vec::new();
    for machine in &module.machines {
        let Some(declared) = machine.declaration.as_ref() else {
            continue;
        };
        if !covered_machines.is_empty() && covered_machines.binary_search(&machine.id).is_ok() {
            continue;
        }
        let Some(&symbol) = program.symbols.get(machine.id) else {
            continue;
        };
        let Some(src_machine) = typed.machine_by_symbol(symbol) else {
            continue;
        };
        let (declaring, required, scope, owner_symbol) =
            if let Some((conformance, row)) = typed.owned_conformance_realization(symbol) {
                let Some((declaring, required)) = typed
                    .trait_machine_signature(row.requirement)
                    .filter(|(owner, _)| owner.symbol == row.declaring_trait && !owner.is_boundary)
                else {
                    continue;
                };
                let Some(scope) =
                    crate::source_state::trait_definition::AppliedTraitScope::from_conformance(
                        typed,
                        conformance,
                    )
                else {
                    continue;
                };
                (declaring, required, scope, conformance.symbol)
            } else {
                let Some([edge]) = typed.machine_trait_conformances(src_machine).as_array() else {
                    continue;
                };
                if edge.external_binding.is_some()
                    || edge.external_binding_source_span.is_some()
                    || edge.via_expression.is_valid()
                {
                    continue;
                }
                let Some((declaring, required)) = typed
                    .trait_machine_signature(edge.requirement_symbol)
                    .filter(|(owner, _)| owner.symbol == edge.symbol && !owner.is_boundary)
                else {
                    continue;
                };
                let Some(scope) =
                crate::source_state::trait_definition::AppliedTraitScope::from_machine_conformance(
                    typed,
                    src_machine,
                    edge,
                )
            else {
                continue;
            };
                (declaring, required, scope, src_machine.symbol)
            };
        let applied = if scope.keeps_declared_signatures(typed) {
            required
        } else {
            let Some(applied) = typed.closed_requirement_in_scope(&scope, required.symbol) else {
                continue;
            };
            applied
        };
        let (definition, parameter_kinds) =
            typed.requirement_schema_definition(declaring, required)?;
        if !required.lifetime_parameters.is_empty() || !parameter_kinds.is_empty() {
            continue;
        }
        let Some(trait_lifetime_arguments) =
            scope
                .portable_lifetime_arguments(typed)
                .and_then(|arguments| {
                    arguments
                        .into_iter()
                        .map(|identity| {
                            typed
                                .type_identity_text(identity)
                                .filter(|identity| !identity.is_empty())
                        })
                        .collect::<Option<Vec<_>>>()
                })
        else {
            continue;
        };
        let Some(trait_arguments) = typed
            .trait_type_parameters(scope.declaration)
            .iter()
            .map(|parameter| {
                scope
                    .portable_parameter_identity(typed, parameter.symbol)
                    .and_then(|identity| typed.type_identity_text(identity))
                    .filter(|identity| !identity.is_empty())
            })
            .collect::<Option<Vec<_>>>()
        else {
            continue;
        };
        let required_identity = typed.trait_requirement_callable_identity_text(declaring, applied);
        let public_identity = typed.trait_requirement_callable_identity_text(declaring, required);
        if required_identity.is_empty() || public_identity.is_empty() {
            continue;
        }
        let Some(callable_text) = identities
            .text(declared.callable)
            .filter(|identity| !identity.is_empty())
        else {
            continue;
        };
        let callable_text = terminal_psi::CheckedMachineDeclaration::callable_evidence_identity(
            callable_text,
            declared
                .specialization
                .as_ref()
                .map(|specialization| &specialization.commitment),
        );
        let callable = identities.intern(&callable_text);
        let result = match &machine.result {
            TerminalMachineResult::Unit => ClosedConformanceCallableResult::Unit,
            TerminalMachineResult::Scalar(result) => {
                ClosedConformanceCallableResult::Scalar(result.scalar_type)
            }
            TerminalMachineResult::Structural(result) => {
                ClosedConformanceCallableResult::Structural(result.structural_type)
            }
        };
        let declaration_identity = nominal(typed, sources, owner_symbol, identities)?;
        let trait_identity = nominal(typed, sources, declaring.symbol, identities)?;
        let requirement_declaration =
            NominalDeclarationIdentity::new(nominal(typed, sources, required.symbol, identities)?);
        let public_requirement_identity = identities.intern(&public_identity);
        let requirement_identity = identities.intern(&required_identity);
        let application = direct_application(
            machine,
            identities,
            callable,
            result,
            declaration_identity,
            trait_identity,
            requirement_declaration,
            public_requirement_identity,
            requirement_identity,
            definition,
            trait_lifetime_arguments,
            trait_arguments,
        );
        applications.push(application);
    }
    module
        .proofs
        .closed_conformance_applications
        .extend(applications);
    Ok(())
}

/// A monomorphic realization keeps both the requirement identity and the callable
/// that discharges it. This is also the evidence checked for issued domains.
#[allow(clippy::too_many_arguments)]
pub(crate) fn direct_application(
    machine: &terminal_psi::TerminalMachine,
    identities: &TerminalIdentityTableBuilder,
    callable: terminal_psi::TerminalIdentityIndex,
    result: ClosedConformanceCallableResult,
    declaration_identity: terminal_psi::TerminalIdentityIndex,
    trait_identity: terminal_psi::TerminalIdentityIndex,
    requirement_declaration: NominalDeclarationIdentity,
    public_requirement_identity: terminal_psi::TerminalIdentityIndex,
    requirement_identity: terminal_psi::TerminalIdentityIndex,
    definition: Vec<u8>,
    trait_lifetime_arguments: Vec<String>,
    trait_arguments: Vec<String>,
) -> ClosedConformanceApplication {
    let schema = ClosedConformanceSchema {
        requirement_declaration: requirement_declaration.clone(),
        declaring_trait_identity: trait_identity,
        public_requirement_identity,
        requirement_identity,
        realization_identity: declaration_identity,
        definition,
        kind: ClosedConformanceSchemaKind::Nongeneric,
        lifetime_parameter_count: 0,
        parameter_kinds: Vec::new(),
        finite_tuples: None,
    };
    let row = ClosedConformanceRow {
        requirement_declaration,
        declaring_trait_identity: trait_identity,
        public_requirement_identity,
        family_tuple: Vec::new(),
        requirement_identity,
        realization_identity: declaration_identity,
        realization_callable_identity: Some(callable),
    };
    let mut application = ClosedConformanceApplication {
        owner: machine.id,
        declaration_identity,
        telescope: Vec::new(),
        trait_identity,
        trait_lifetime_arguments,
        trait_arguments,
        realization_callables: vec![ClosedConformanceRealizationCallable {
            source_callable_identity: callable,
            callable: TargetMachineCallable::Machine(machine.id),
            result,
        }],
        schemas: vec![schema],
        static_applications: Vec::new(),
        rows: vec![row],
        report_fingerprint: 0,
        commitment: Default::default(),
    };
    application.commitment = terminal_psi::closed_conformance_application_commitment(
        identities.as_table(),
        &application,
    );
    application.report_fingerprint =
        terminal_psi::closed_conformance_application_report_fingerprint(
            identities.as_table(),
            &application,
        );
    application
}
