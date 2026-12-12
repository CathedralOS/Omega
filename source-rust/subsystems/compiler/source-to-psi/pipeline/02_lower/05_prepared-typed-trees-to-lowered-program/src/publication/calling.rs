//! Publish real calling-policy and declaration-ABI rows after the shared
//! reader has admitted their code/storage and proof_scope has assigned its
//! actual declaration coordinates. These rows never supply proof evidence.

use semantic_vocabulary::{CallingAbiIdentity, CallingSignatureId, MachineId};
use terminal_check_tables::Checked;
use terminal_psi::{
    CallingAbiDeclaration, CallingAbiStorage, CallingPolicyInstance, CallingPolicyRequest,
    CallingStaticOperand, ProofCallableAssociation, TargetMachineCallable,
};

use super::identity;
use crate::Elaboration;
use crate::read::calling::SourceCallingPolicies;
use crate::read::storage_metadata::PreparedCallingDescriptions;

/// Canonical storage produced by the common source metadata owner. The key
/// remains the complete ABI application's compact coordinate; the producer
/// must have compared every source projection rather than picking one.
pub(crate) struct PreparedCallingStorage {
    pub(crate) id: CallingSignatureId,
    pub(crate) parameters: Vec<terminal_psi::CallingAbiParameter>,
    pub(crate) result: Option<semantic_vocabulary::StructuralTypeId>,
    pub(crate) telescope: application_identity::callback_declarations::BoundaryTelescope,
    pub(crate) formals: Vec<semantic_vocabulary::CallingGenericFormal>,
    pub(crate) default_eligible: bool,
    pub(crate) physical_owner: semantic_vocabulary::CallingDeclarationOwner,
}

// A failed join must identify the actual argument difference without dumping
// an entire schema. Type names are diagnostic text, never matching authority.
fn parameter_conflict_detail(
    identities: &terminal_psi::TerminalIdentityTable,
    types: &[terminal_psi::StructuralTypeDeclaration],
    retained: &CallingAbiDeclaration,
    selected: &CallingAbiDeclaration,
) -> Option<String> {
    fn type_description(
        identities: &terminal_psi::TerminalIdentityTable,
        types: &[terminal_psi::StructuralTypeDeclaration],
        id: semantic_vocabulary::StructuralTypeId,
    ) -> String {
        use terminal_psi::StructuralTypeShape;
        let Some(ty) = types.iter().find(|ty| ty.id == id) else {
            return format!("type {} (declaration unavailable)", id.get());
        };
        let text = identities
            .text(ty.identity)
            .unwrap_or("identity unavailable");
        let mut chars = text.chars();
        let mut name: String = chars.by_ref().take(160).collect();
        if chars.next().is_some() {
            name.push('…');
        }
        let shape = match &ty.shape {
            StructuralTypeShape::Opaque => "opaque".into(),
            StructuralTypeShape::BorrowingOpaque { lifetime_count } => {
                format!("opaque-borrowing({lifetime_count})")
            }
            StructuralTypeShape::TypeParameter => "unresolved type parameter".into(),
            StructuralTypeShape::Reference { referent, access } => {
                format!("reference to type {}, {access:?}", referent.get())
            }
            StructuralTypeShape::PrimitiveScalar(scalar) => format!("scalar {scalar:?}"),
            StructuralTypeShape::ByteSequence(_) => "byte sequence".into(),
            StructuralTypeShape::ElementView { element, access } => {
                format!("element view of type {}, {access:?}", element.get())
            }
            StructuralTypeShape::Record { fields, .. } => {
                format!("record with {} fields", fields.len())
            }
            StructuralTypeShape::FixedArray { element, .. } => {
                format!("fixed array of type {}", element.get())
            }
            StructuralTypeShape::Sum { cases } => format!("sum with {} cases", cases.len()),
            StructuralTypeShape::Mixed { fields, cases }
            | StructuralTypeShape::TargetSum { fields, cases, .. } => {
                format!("{} fields and {} cases", fields.len(), cases.len())
            }
            StructuralTypeShape::AtomicCell(cell) => format!("atomic cell {cell:?}"),
        };
        format!("type {} `{name}` ({shape})", id.get())
    }
    let describe = |parameter: Option<&terminal_psi::CallingAbiParameter>| {
        let Some(parameter) = parameter else {
            return "argument absent".into();
        };
        let backing = parameter.callback_backing.map_or_else(
            || "absent".into(),
            |id| type_description(identities, types, id),
        );
        format!(
            "{}, access {:?}, callback carrier {backing}",
            type_description(identities, types, parameter.structural_type),
            parameter.access
        )
    };
    let retained = retained.storage.as_ref().ok()?;
    let selected = selected.storage.as_ref().ok()?;
    let index = (0..retained.parameters.len().max(selected.parameters.len()))
        .find(|index| retained.parameters.get(*index) != selected.parameters.get(*index))?;
    Some(format!(
        "; argument {}: retained [{}]; selected [{}]",
        index + 1,
        describe(retained.parameters.get(index)),
        describe(selected.parameters.get(index))
    ))
}

/// ABI metadata and selected policies may publish the same application.
/// Join only complete agreeing declarations, keeping every metadata-only row.
/// Validate both rosters before returning any replacement publication.
pub(crate) fn join_abi_declarations(
    context: MachineId,
    identities: &terminal_psi::TerminalIdentityTable,
    types: &[terminal_psi::StructuralTypeDeclaration],
    existing: &[CallingAbiDeclaration],
    incoming: &[CallingAbiDeclaration],
) -> Checked<Vec<CallingAbiDeclaration>> {
    fn ordered<'a>(
        context: MachineId,
        identities: &terminal_psi::TerminalIdentityTable,
        rows: &'a [CallingAbiDeclaration],
        roster: &str,
    ) -> Checked<Vec<&'a CallingAbiDeclaration>> {
        if rows.is_empty() {
            return Ok(Vec::new());
        }
        let mut ordered: Vec<_> = rows.iter().collect();
        if ordered.len() > 1 && !ordered.is_sorted_by_key(|row| row.id) {
            ordered.sort_unstable_by_key(|row| row.id);
        }
        for pair in ordered.windows(2) {
            if pair[0].id == pair[1].id {
                return Err(identity(
                    context,
                    format!(
                        "duplicate calling ABI {} in {roster} publication",
                        pair[0].id.get(),
                    ),
                ));
            }
        }
        for row in &ordered {
            row.identity(identities).map_err(|reason| {
                identity(
                    context,
                    format!(
                        "calling ABI {} in {roster} publication has an invalid complete identity: {reason}",
                        row.id.get()
                    ),
                )
            })?;
        }
        Ok(ordered)
    }
    fn difference(
        left: &CallingAbiDeclaration,
        right: &CallingAbiDeclaration,
    ) -> Option<&'static str> {
        if left.requirement_identity != right.requirement_identity {
            Some("requirement identity")
        } else if left.declaring_application != right.declaring_application {
            Some("declaring application")
        } else if left.operands != right.operands {
            Some("ordered static operands")
        } else if left.formals != right.formals {
            Some("generic formals")
        } else if left.default_eligible != right.default_eligible {
            Some("default eligibility")
        } else if left.physical_owner != right.physical_owner {
            Some("physical owner")
        } else {
            match (&left.storage, &right.storage) {
                (Ok(left), Ok(right)) if left.parameters != right.parameters => {
                    Some("storage parameters")
                }
                (Ok(left), Ok(right)) if left.result != right.result => Some("storage result"),
                (Ok(left), Ok(right)) if left.telescope != right.telescope => {
                    Some("storage telescope")
                }
                (left, right) if left != right => Some("storage availability or refusal"),
                _ => None,
            }
        }
    }
    let existing = ordered(context, identities, existing, "existing")?;
    let incoming = ordered(context, identities, incoming, "incoming")?;
    let mut joined = Vec::with_capacity(existing.len() + incoming.len());
    let (mut left, mut right) = (0, 0);
    while left < existing.len() && right < incoming.len() {
        match existing[left].id.cmp(&incoming[right].id) {
            std::cmp::Ordering::Less => {
                joined.push(existing[left].clone());
                left += 1;
            }
            std::cmp::Ordering::Greater => {
                joined.push(incoming[right].clone());
                right += 1;
            }
            std::cmp::Ordering::Equal => {
                if existing[left] != incoming[right] {
                    let field =
                        difference(existing[left], incoming[right]).unwrap_or("declaration");
                    let detail = if field == "storage parameters" {
                        parameter_conflict_detail(
                            identities,
                            types,
                            existing[left],
                            incoming[right],
                        )
                        .unwrap_or_default()
                    } else {
                        String::new()
                    };
                    return Err(identity(
                        context,
                        format!(
                            "calling ABI {} conflicts in {field} between retained metadata and selected policy publication{detail}",
                            existing[left].id.get(),
                        ),
                    ));
                }
                joined.push(existing[left].clone());
                left += 1;
                right += 1;
            }
        }
    }
    joined.extend(existing[left..].iter().map(|row| (*row).clone()));
    joined.extend(incoming[right..].iter().map(|row| (*row).clone()));
    Ok(joined)
}

fn validate_and_index_storage_signatures(
    context: MachineId,
    source_ids: impl ExactSizeIterator<Item = CallingSignatureId>,
    storage_ids: impl ExactSizeIterator<Item = CallingSignatureId>,
) -> Checked<Vec<(CallingSignatureId, usize)>> {
    if storage_ids.len() != source_ids.len() {
        return Err(identity(
            context,
            "calling ABI storage differs from its admitted signature roster",
        ));
    }
    if storage_ids.len() == 0 {
        return Ok(Vec::new());
    }
    let mut sorted_source: Vec<CallingSignatureId> = source_ids.collect();
    if sorted_source.len() > 1 && !sorted_source.is_sorted() {
        sorted_source.sort_unstable();
    }
    if sorted_source.windows(2).any(|pair| pair[0] == pair[1]) {
        return Err(identity(
            context,
            "calling ABI storage has a missing, extra or duplicate application",
        ));
    }
    let mut storage_by_id: Vec<(CallingSignatureId, usize)> = storage_ids
        .enumerate()
        .map(|(index, id)| (id, index))
        .collect();
    if storage_by_id.len() > 1 && !storage_by_id.is_sorted_by_key(|(id, _)| *id) {
        storage_by_id.sort_unstable_by_key(|(id, _)| *id);
    }
    if storage_by_id.windows(2).any(|pair| pair[0].0 == pair[1].0)
        || sorted_source
            .iter()
            .zip(&storage_by_id)
            .any(|(src_id, (sto_id, _))| src_id != sto_id)
    {
        return Err(identity(
            context,
            "calling ABI storage has a missing, extra or duplicate application",
        ));
    }
    Ok(storage_by_id)
}

fn policy_declaration(
    context: MachineId,
    scope: &terminal_psi::ProofApplicationScope,
    callable: TargetMachineCallable,
    actual: &terminal_psi::CheckedMachineDeclaration,
) -> Checked<terminal_psi::ProofDeclarationId> {
    let mut declaration = None;
    for (_, association) in scope.callables.iter() {
        if let ProofCallableAssociation::Callable {
            declaration: candidate,
            callable: associated,
        } = association
            && *associated == callable
            && declaration.replace(*candidate).is_some()
        {
            return Err(identity(
                context,
                "calling policy has competing proof declaration associations",
            ));
        }
    }
    let declaration = declaration.ok_or_else(|| {
        identity(
            context,
            "calling policy has no actual proof-scope declaration",
        )
    })?;
    if !matches!(scope.declaration(declaration),
        Some(terminal_psi::ProofScopeDeclaration::Callable(checked)) if checked == actual)
        || !scope
            .calls
            .machines()
            .iter()
            .any(|(_, row)| row.machine == declaration)
    {
        return Err(identity(
            context,
            "calling policy has no exact callable declaration and body graph in its own proof scope",
        ));
    }
    Ok(declaration)
}

pub(crate) fn publish(
    typed: &crate::source_state::TypedTrees,
    context: MachineId,
    source: &SourceCallingPolicies,
    descriptions: &PreparedCallingDescriptions,
    elaboration: &mut Elaboration,
) -> Checked<()> {
    let storage = &descriptions.signatures;
    if !elaboration
        .module
        .interfaces
        .calling_policy_requests
        .is_empty()
        || !elaboration
            .module
            .interfaces
            .program_entry_contracts
            .is_empty()
    {
        return Err(identity(context, "competing calling-policy publication"));
    }
    let storage_by_id = validate_and_index_storage_signatures(
        context,
        source.signatures.iter().map(|row| row.id),
        storage.iter().map(|row| row.id),
    )?;
    let scope = &elaboration.module.scalars.scalar_applications.proof_scope;
    let mut requests = Vec::with_capacity(source.requests.len());
    let mut calling_relationship_spans = Vec::with_capacity(source.requests.len());
    let mut schemas = Vec::new();
    let mut entries = Vec::with_capacity(source.entries.len());
    let mut identities = std::mem::take(&mut elaboration.module.identities).into_builder();
    let prepared = (|| {
        for request in &source.requests {
            if request.declaration.is_empty() {
                return Err(identity(
                    context,
                    "calling request has no exact schema identity",
                ));
            }
            let mut instances = Vec::with_capacity(request.instances.len());
            for instance in &request.instances {
                let callable = TargetMachineCallable::Machine(instance.policy);
                let Some(policy_machine) = elaboration.module.machine(instance.policy) else {
                    return Err(identity(
                        context,
                        "calling policy has no actual source-produced executable row",
                    ));
                };
                if !elaboration
                    .machines
                    .get(instance.policy)
                    .is_some_and(|symbol| symbol.is_valid())
                {
                    return Err(identity(
                        context,
                        "calling policy has no actual source-produced executable row",
                    ));
                }
                let actual = Some(policy_machine)
                    .filter(|machine| !machine.blocks.is_empty())
                    .and_then(|machine| machine.declaration.as_ref())
                    .ok_or_else(|| {
                        identity(
                            context,
                            "calling policy has no actual source-produced callable body",
                        )
                    })?;
                let declaration = policy_declaration(context, scope, callable, actual)?;
                if instance.declaring_application.is_empty() {
                    return Err(identity(
                        context,
                        "calling instance lost its full declaring application",
                    ));
                }
                if instance.signatures.iter().any(|id| {
                    storage_by_id
                        .binary_search_by_key(id, |(key, _)| *key)
                        .is_err()
                }) {
                    return Err(identity(
                        context,
                        "calling instance names an ABI key outside its admitted roster",
                    ));
                }
                if instance.schema.root_application_identity()
                    != Some(instance.declaring_application.as_str())
                {
                    return Err(identity(
                        context,
                        "normalized calling schema changed its full root application",
                    ));
                }
                schemas.push(terminal_psi::TerminalServiceSchema {
                    declaration: identities.intern(&request.declaration),
                    application: identities.intern(&instance.declaring_application),
                    surface: std::sync::Arc::clone(&instance.schema),
                });
                instances.push(CallingPolicyInstance {
                    declaring_application: identities.intern(&instance.declaring_application),
                    policy_declaration: Ok(declaration),
                    policy: Ok(callable),
                    signatures: Ok(instance.signatures.clone()),
                });
            }
            let declaration_id = identities.intern(&request.declaration);
            calling_relationship_spans.push((declaration_id, request.span));
            requests.push(CallingPolicyRequest {
                declaration: Ok(declaration_id),
                display_name: request.display_name.clone(),
                instances: Ok(instances),
            });
        }
        for entry in &source.entries {
            if elaboration
                .module
                .machine(entry.entry)
                .and_then(|machine| machine.declaration.as_ref())
                .is_none()
                || !elaboration
                    .machines
                    .get(entry.entry)
                    .is_some_and(|symbol| symbol.is_valid())
            {
                return Err(identity(
                    context,
                    "selected entry contract lost its actual declared machine",
                ));
            }
            entries.push(terminal_psi::TerminalProgramEntryContract {
                target: entry.target.clone(),
                schema_declaration: identities.intern(&entry.declaration),
                schema_application: identities.intern(&entry.application),
                physical_source_digest: entry.physical_source_digest,
                entry: entry.entry,
            });
        }
        let mut declarations = Vec::with_capacity(source.signatures.len());
        for source in source.signatures(typed, context)? {
            let source = source?;
            let key = CallingAbiIdentity {
                requirement_identity: source.requirement_identity.clone(),
                declaring_application: source.declaring_application.clone(),
                operands: source.operands.clone(),
            };
            key.validate().map_err(|reason| identity(context, reason))?;
            if key.id() != source.id {
                return Err(identity(
                    context,
                    "calling ABI coordinate disagrees with its complete application key",
                ));
            }
            let prepared = storage_by_id
                .binary_search_by_key(&source.id, |(id, _)| *id)
                .ok()
                .map(|slot| &storage[storage_by_id[slot].1])
                .ok_or_else(|| identity(context, "calling ABI lost its canonical storage"))?;
            declarations.push(CallingAbiDeclaration {
                id: source.id,
                requirement_identity: identities.intern(&source.requirement_identity),
                declaring_application: identities.intern(&source.declaring_application),
                operands: source
                    .operands
                    .iter()
                    .map(|operand| CallingStaticOperand {
                        ordinal: operand.ordinal,
                        kind: operand.kind,
                        identity: identities.intern(&operand.identity),
                    })
                    .collect(),
                formals: prepared.formals.clone(),
                default_eligible: prepared.default_eligible,
                physical_owner: Ok(prepared.physical_owner),
                storage: Ok(CallingAbiStorage {
                    parameters: prepared.parameters.clone(),
                    result: prepared.result,
                    telescope: crate::read::calling_abis::intern_telescope(
                        prepared.telescope.clone(),
                        &mut identities,
                    ),
                }),
            });
        }
        if declarations.len() > 1 && !declarations.is_sorted_by_key(|row| row.id) {
            declarations.sort_by_key(|row| row.id);
        }
        Ok(declarations)
    })();
    // Restoring this table preserves every unrelated declaration even if a
    // selected source question refuses before either row roster publishes.
    elaboration.module.identities = identities.build();
    let declarations = join_abi_declarations(
        context,
        &elaboration.module.identities,
        &elaboration.module.types.structural_types,
        &elaboration.module.interfaces.calling_abi_signatures,
        &prepared?,
    )?;
    elaboration.module.interfaces.calling_abi_signatures = declarations;
    elaboration.module.interfaces.calling_policy_requests = requests;
    elaboration.calling_relationship_spans = calling_relationship_spans;
    elaboration.module.interfaces.service_schemas = terminal_psi::TerminalServiceSchema::join(
        &elaboration.module.interfaces.service_schemas,
        &schemas,
    )
    .map_err(|reason| identity(context, reason))?;
    elaboration.module.interfaces.program_entry_contracts = entries;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn abi_publication_joins_exact_rows_and_preserves_unselected_metadata() {
        let context = MachineId::new(1).unwrap();
        let mut identities = terminal_psi::TerminalIdentityTable::default().into_builder();
        let mut declaration = |requirement: &str| {
            let key = CallingAbiIdentity {
                requirement_identity: requirement.to_owned(),
                declaring_application: "applied-service".to_owned(),
                operands: Vec::new(),
            };
            CallingAbiDeclaration {
                id: key.id(),
                requirement_identity: identities.intern(requirement),
                declaring_application: identities.intern(&key.declaring_application),
                operands: Vec::new(),
                formals: Vec::new(),
                default_eligible: true,
                physical_owner: Ok(
                    semantic_vocabulary::CallingDeclarationOwner::TopLevelRequirement,
                ),
                storage: Ok(CallingAbiStorage {
                    parameters: Vec::new(),
                    result: None,
                    telescope: terminal_psi::CallingSignatureTelescope {
                        parameters: Vec::new(),
                        binders: Vec::new(),
                        direct_callbacks: Vec::new(),
                    },
                }),
            }
        };
        let selected = declaration("selected-requirement");
        let metadata_only = declaration("metadata-only-requirement");
        let flag_identity = identities.intern("test::flag");
        let identities = identities.build();
        let existing = vec![selected.clone(), metadata_only.clone()];
        let incoming = vec![selected.clone()];
        let joined =
            join_abi_declarations(context, &identities, &[], &existing, &incoming).unwrap();
        assert_eq!(joined.len(), 2);
        assert!(joined.contains(&selected));
        assert!(joined.contains(&metadata_only));
        assert!(joined.windows(2).all(|pair| pair[0].id < pair[1].id));

        let mut conflicting = selected.clone();
        conflicting.storage.as_mut().unwrap().result =
            Some(semantic_vocabulary::StructuralTypeId::new(1).unwrap());
        let error = join_abi_declarations(context, &identities, &[], &existing, &[conflicting])
            .unwrap_err();
        assert_eq!(
            error.reason,
            terminal_check_tables::RefusalReason::ForeignIdentity
        );
        assert!(
            error.detail.contains(&selected.id.get().to_string()),
            "{error:?}"
        );
        assert!(error.detail.contains("storage result"), "{error:?}");
        // A carrier is required for the callback walk even for a plain scalar.
        // The join must identify its omission rather than ignoring the field.
        let flag = semantic_vocabulary::StructuralTypeId::new(1).unwrap();
        let flag_type = terminal_psi::StructuralTypeDeclaration {
            declaration_identity: terminal_psi::TerminalIdentityIndex(0),
            quotient_carrier: None,
            id: flag,
            identity: flag_identity,
            owns_linear_claim: false,
            multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: false,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape: terminal_psi::StructuralTypeShape::PrimitiveScalar(
                semantic_vocabulary::ScalarType::Boolean,
            ),
            scalar_restriction: None,
            requires: Vec::new(),
        };
        let mut complete = selected.clone();
        let storage = complete.storage.as_mut().unwrap();
        storage.parameters.push(terminal_psi::CallingAbiParameter {
            structural_type: flag,
            callback_backing: Some(flag),
            access: terminal_psi::StructuralAccess::Owned,
        });
        storage
            .telescope
            .parameters
            .push(terminal_psi::CallingRuntimeFormal {
                identity: semantic_vocabulary::NativeParameterId::new(1).unwrap(),
                native_ordinal: 0,
            });
        let types = [flag_type];
        assert_eq!(
            join_abi_declarations(
                context,
                &identities,
                &types,
                std::slice::from_ref(&complete),
                std::slice::from_ref(&complete),
            )
            .unwrap(),
            [complete.clone()],
        );
        for changed_field in 0..3 {
            let mut conflicting = complete.clone();
            let parameter = &mut conflicting.storage.as_mut().unwrap().parameters[0];
            match changed_field {
                0 => parameter.callback_backing = None,
                1 => {
                    parameter.structural_type =
                        semantic_vocabulary::StructuralTypeId::new(2).unwrap()
                }
                _ => parameter.access = terminal_psi::StructuralAccess::SharedBorrow,
            }
            let error = join_abi_declarations(
                context,
                &identities,
                &types,
                std::slice::from_ref(&complete),
                &[conflicting],
            )
            .unwrap_err();
            assert!(error.detail.contains("storage parameters"), "{error:?}");
            if changed_field == 0 {
                for expected in [
                    "argument 1",
                    "test::flag",
                    "scalar Boolean",
                    "callback carrier absent",
                ] {
                    assert!(error.detail.contains(expected), "{error:?}");
                }
            }
            assert!(
                error.detail.len() < 1500,
                "the error must describe only the first argument"
            );
        }
        for (retained, selected_rows) in [
            (vec![selected.clone(), selected.clone()], Vec::new()),
            (Vec::new(), vec![selected.clone(), selected.clone()]),
        ] {
            let error = join_abi_declarations(context, &identities, &[], &retained, &selected_rows)
                .unwrap_err();
            assert!(error.detail.contains("duplicate calling ABI"), "{error:?}");
        }
        assert_eq!(existing, vec![selected.clone(), metadata_only]);
        assert_eq!(incoming, vec![selected]);
    }
}

#[cfg(test)]
mod policy_scope_tests {
    use super::*;
    use terminal_psi::{
        CheckedMachineDeclaration, NominalDeclarationIdentity, ProofApplicationScope,
        ProofDeclarationId, ProofScopeDeclaration, TerminalIdentityIndex,
    };

    #[test]
    fn a_policy_joins_only_its_own_callable_declaration_and_body_graph() {
        let context = MachineId::new(1).unwrap();
        let callable = TargetMachineCallable::Machine(context);
        let actual = CheckedMachineDeclaration {
            crypto_round: None,
            machine: NominalDeclarationIdentity::new(TerminalIdentityIndex(1)),
            state: NominalDeclarationIdentity::new(TerminalIdentityIndex(2)),
            semantic_declaration: TerminalIdentityIndex(3),
            parameter_types: Vec::new(),
            callable: TerminalIdentityIndex(4),
            result_type: TerminalIdentityIndex(5),
            contract: [7; 32],
            published_may_suspend: false,
            published_may_block: false,
            specialization: None,
        };
        let mut scope = ProofApplicationScope::default();
        scope
            .declarations
            .insert(ProofScopeDeclaration::Callable(actual.clone()));
        scope.callables.insert(ProofCallableAssociation::Callable {
            declaration: ProofDeclarationId(1),
            callable,
        });
        scope
            .calls
            .insert_machine(proof_applications::ProofCallMachine {
                machine: ProofDeclarationId(1),
                calls: Default::default(),
                cleanup: Default::default(),
            });
        assert_eq!(
            policy_declaration(context, &scope, callable, &actual).unwrap(),
            ProofDeclarationId(1)
        );
        let mut foreign = actual.clone();
        foreign.contract = [8; 32];
        assert_eq!(
            policy_declaration(context, &scope, callable, &foreign)
                .unwrap_err()
                .reason,
            terminal_check_tables::RefusalReason::ForeignIdentity
        );
        let mut no_graph = scope.clone();
        no_graph.calls = Default::default();
        assert_eq!(
            policy_declaration(context, &no_graph, callable, &actual)
                .unwrap_err()
                .reason,
            terminal_check_tables::RefusalReason::ForeignIdentity
        );
        let mut unavailable = ProofApplicationScope::default();
        unavailable
            .declarations
            .insert(ProofScopeDeclaration::Unavailable(
                "logical requirement".into(),
            ));
        unavailable
            .callables
            .insert(ProofCallableAssociation::Callable {
                declaration: ProofDeclarationId(1),
                callable,
            });
        unavailable.calls = scope.calls;
        assert!(policy_declaration(context, &unavailable, callable, &actual).is_err());
    }

    #[test]
    fn validate_and_index_storage_signatures_checks_exact_bijection() {
        let context = MachineId::new(1).unwrap();
        let id1 = CallingSignatureId::new(1).unwrap();
        let id2 = CallingSignatureId::new(2).unwrap();
        let id3 = CallingSignatureId::new(3).unwrap();
        let id4 = CallingSignatureId::new(4).unwrap();

        assert!(
            validate_and_index_storage_signatures(context, std::iter::empty(), std::iter::empty())
                .unwrap()
                .is_empty()
        );

        let indexed = validate_and_index_storage_signatures(
            context,
            [id3, id1, id2].into_iter(),
            [id2, id3, id1].into_iter(),
        )
        .unwrap();
        assert_eq!(indexed, vec![(id1, 2), (id2, 0), (id3, 1)]);

        // Length mismatch
        assert!(
            validate_and_index_storage_signatures(
                context,
                [id1, id2].into_iter(),
                [id1].into_iter()
            )
            .is_err()
        );

        // Duplicate source ID
        assert!(
            validate_and_index_storage_signatures(
                context,
                [id1, id1].into_iter(),
                [id1, id2].into_iter()
            )
            .is_err()
        );

        // Duplicate storage ID
        assert!(
            validate_and_index_storage_signatures(
                context,
                [id1, id2].into_iter(),
                [id2, id2].into_iter()
            )
            .is_err()
        );

        // Mismatched IDs of equal length
        assert!(
            validate_and_index_storage_signatures(
                context,
                [id1, id2, id3].into_iter(),
                [id1, id2, id4].into_iter()
            )
            .is_err()
        );
    }
}
