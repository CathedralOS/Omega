//! Reads declaration ABIs and selected calling-policy bodies alongside the
//! product; targets evaluate those checked bodies later with their ABI layout.
#![deny(clippy::wildcard_enum_match_arm)]

use crate::publication::identity as foreign;
use crate::read::unavailable;

use std::sync::Arc;

use crate::source_state::service_declarations::PreparedServiceCatalog;
use crate::source_state::service_declarations::provider_declarations::ProviderPlanningContext;
use crate::source_state::service_declarations::signatures::PreparedBoundarySignatures;
use crate::source_state::types::{TypeReferenceHandle, TypeReferenceNode};
use application_identity::callback_declarations::BoundaryTelescope;
use semantic_vocabulary::{CallingAbiIdentity, CallingSignatureId, MachineId, StructuralTypeId};
use symbols::SymbolHandle;
use terminal_check_tables::Checked;
use terminal_psi::calling_policies::*;
use terminal_psi::{StructuralAccess, TerminalIdentityTableBuilder, TerminalModule};

use crate::read::Program;

pub(crate) struct PreparedCallingAbis {
    entry: MachineId,
    declarations: Vec<PreparedAbi>,
    boundary_applications: Vec<terminal_psi::CallingSignatureDeclaration>,
}

struct PreparedAbi {
    identity: CallingAbiIdentity,
    formals: Vec<semantic_vocabulary::CallingGenericFormal>,
    default_eligible: bool,
    physical_owner: Result<semantic_vocabulary::CallingDeclarationOwner, String>,
    storage: Result<PreparedStorage, String>,
}

#[derive(PartialEq, Eq)]
struct PreparedStorage {
    parameters: Vec<CallingAbiParameter>,
    result: Option<StructuralTypeId>,
    telescope: BoundaryTelescope,
}

impl Program<'_> {
    /// Keeps a selected calling policy's body so `stub_witness_callee` does
    /// not replace it with a summary before publication evaluates its plan.
    pub(crate) fn retain_calling_policy_body(&mut self, body: MachineId) {
        self.calling_policy_bodies.insert(body);
    }

    fn any_wanted_boundary_has_calling_policy(&self) -> bool {
        let typed = self.typed;
        let vocabularies =
            crate::source_state::calling_vocabulary::standard_calling_vocabularies(typed);
        if vocabularies.is_empty() {
            return false;
        }
        let has_calling = |owner: &crate::source_state::trait_definition::TraitDefinition| {
            owner.is_boundary
                && !self.contains_calling_policy_boundary(owner.symbol)
                && typed.trait_requirements(owner).iter().any(|requirement| {
                    vocabularies
                        .iter()
                        .any(|(calling, _)| requirement.symbol == calling.symbol)
                })
        };
        if self.declaration_metadata.iter().any(|symbol| {
            typed
                .trait_definition_by_symbol(*symbol)
                .is_some_and(has_calling)
        }) {
            return true;
        }
        self.boundaries.rows.iter().any(|(_, boundary)| {
            typed
                .trait_machine_signature(boundary.source)
                .is_some_and(|(owner, _)| has_calling(owner))
        })
    }

    /// Loads selected calling-policy bodies alongside the product's other roots
    /// so target evaluation can supply ABI layout later.
    pub(crate) fn prepare_calling_policy_roots(&mut self, entry: MachineId) -> Checked<()> {
        if self.declaration_metadata.is_empty() && self.boundaries.rows.is_empty() {
            return Ok(());
        }
        if !self.any_wanted_boundary_has_calling_policy() {
            return Ok(());
        }
        let typed = self.typed;
        if self.purpose == source_provenance::DependencyScope::Build
            && worker_budget::current_workers() > 1
        {
            self.shared.prebuild_boundary_signatures(typed);
        }
        let signatures = Arc::clone(self.shared.boundary_signatures(typed));
        for request in signatures.calling().requests() {
            if self.contains_calling_policy_boundary(request.boundary) {
                continue;
            }
            let wanted = self.declaration_metadata.contains(&request.boundary)
                || self.boundaries.rows.iter().any(|(_, boundary)| {
                    typed
                        .trait_machine_signature(boundary.source)
                        .is_some_and(|(owner, _)| owner.symbol == request.boundary)
                });
            if !wanted {
                continue;
            }
            for instance in signatures.calling().instances(request).map_err(|errors| {
                unavailable(entry, format!("calling policy selection: {errors:?}"))
            })? {
                let policy = *instance
                    .policy
                    .as_ref()
                    .map_err(|reason| unavailable(entry, reason.clone()))?;
                let realization = policy
                    .realization(typed)
                    .map_err(|reason| unavailable(entry, reason))?;
                let boundary = typed
                    .trait_definition_by_symbol(request.boundary)
                    .ok_or_else(|| foreign(entry, "calling policy lost its exact boundary"))?;
                let scope = crate::source_state::trait_definition::AppliedTraitScope::new(
                    typed,
                    boundary,
                    crate::source_state::trait_definition::TraitApplicationArguments {
                        lexical_owner: instance.argument_owner,
                        enclosing_data_applications: &[],
                        arguments: signatures.calling().arguments(instance),
                        lifetimes: &[],
                    },
                )
                .ok_or_else(|| {
                    foreign(entry, "calling policy lost its complete owner application")
                })?;
                // Check the boundary parent contract before publication; this
                // does not grant calling permission on its own.
                self.require_boundary_parent_contract(entry, &scope)?;
                let mut has_application = false;
                for applied in signatures.calling().signatures(instance) {
                    if let Some(reason) = &applied.abi_refusal {
                        return Err(unavailable(entry, reason.clone()));
                    }
                    if !applied.abi_signatures.is_empty() {
                        has_application = true;
                    }
                }
                if !has_application {
                    return Err(unavailable(
                        entry,
                        "calling policy has no declared ABI application",
                    ));
                }
                let body = self.subject_machine(realization.symbol)?;
                self.retain_calling_policy_body(body);
            }
            self.record_calling_policy_boundary(request.boundary);
        }
        Ok(())
    }

    /// Reads ABI applications for this module's boundaries and registers their
    /// storage before lowering freezes structural types. Unsupported storage
    /// stays a per-declaration refusal.
    pub(crate) fn prepare_calling_abis(
        &mut self,
        entry: MachineId,
        boundaries: &[SymbolHandle],
    ) -> Checked<PreparedCallingAbis> {
        if self.type_purpose != crate::read::storage_metadata::TypePurpose::StorageDescription {
            return Err(foreign(
                entry,
                "calling ABI storage requested before the complete body closure",
            ));
        }
        if boundaries.is_empty() && self.boundaries.rows.is_empty() {
            return Ok(PreparedCallingAbis {
                entry,
                declarations: Vec::new(),
                boundary_applications: Vec::new(),
            });
        }
        let typed = self.typed;
        let context = ProviderPlanningContext::new(typed, self.purpose);
        let signatures = if boundaries.is_empty() {
            if let Some(existing) = self.shared.boundary_signatures_if_prepared() {
                Arc::clone(existing)
            } else {
                let boundary_sources: Vec<SymbolHandle> = self
                    .boundaries
                    .rows
                    .iter()
                    .map(|(_, boundary)| boundary.source)
                    .collect();
                Arc::new(PreparedBoundarySignatures::prepare_for_boundaries(
                    typed,
                    &boundary_sources,
                ))
            }
        } else {
            Arc::clone(self.shared.boundary_signatures(typed))
        };
        let mut ids = Vec::<CallingSignatureId>::new();
        let mut add = |id| {
            if !ids.contains(&id) {
                ids.push(id);
            }
        };
        // Every boundary already read into this module owns its ABI, even if
        // uncalled. Generic schemas without static arguments keep their refusal.
        for (_, boundary) in self.boundaries.rows.iter() {
            if let Some(Ok(application)) = signatures.abi_for_boundary(boundary.source) {
                add(*application);
            }
        }
        for symbol in boundaries {
            if let Some(application) = signatures.abi_for_boundary(*symbol) {
                add(*application
                    .as_ref()
                    .map_err(|reason| unavailable(entry, reason.clone()))?);
                continue;
            }
            let requirements =
                PreparedServiceCatalog::boundary_trait_exact_requirements(context, *symbol)
                    .ok_or_else(|| {
                        foreign(entry, "metadata declaration has no exact boundary schema")
                    })?
                    .map_err(|error| {
                        foreign(entry, format!("calling metadata requirements: {error:?}"))
                    })?;
            for requirement in requirements {
                let application = signatures.abi_for_boundary(requirement).ok_or_else(|| {
                    foreign(
                        entry,
                        "boundary metadata requirement has no retained ABI application",
                    )
                })?;
                add(*application
                    .as_ref()
                    .map_err(|reason| unavailable(entry, reason.clone()))?);
            }
            for request in signatures
                .calling()
                .requests()
                .filter(|request| request.boundary == *symbol)
            {
                let instances = signatures.calling().instances(request).map_err(|errors| {
                    unavailable(entry, format!("requested calling metadata: {errors:?}"))
                })?;
                for instance in instances {
                    for applied in signatures.calling().signatures(instance) {
                        if let Some(reason) = &applied.abi_refusal {
                            return Err(unavailable(entry, reason.clone()));
                        }
                        if applied.abi_signatures.is_empty() {
                            return Err(foreign(
                                entry,
                                "requested calling application has no exact ABI",
                            ));
                        }
                        for id in &applied.abi_signatures {
                            add(*id);
                        }
                    }
                }
            }
        }
        // Map each boundary to its ABI declaration from the same source
        // declaration and catalog entry.
        let boundary_applications = self
            .boundaries
            .rows
            .iter()
            .filter(|(_, source)| source.accessor.is_none())
            .map(
                |(boundary, source)| terminal_psi::CallingSignatureDeclaration {
                    boundary,
                    application: signatures
                        .abi_for_boundary(source.source)
                        .cloned()
                        .unwrap_or_else(|| {
                            Err("boundary declaration has no retained ABI application".into())
                        }),
                },
            )
            .collect();
        let outer = std::mem::take(&mut self.scope);
        let previous_owner = self.lifetime_owner;
        let prepared = (|| {
            let mut declarations = Vec::with_capacity(ids.len());
            for id in ids {
                let mut matching = signatures
                    .abi_signatures()
                    .iter()
                    .filter(|row| row.id == id);
                let row = matching
                    .next()
                    .ok_or_else(|| foreign(entry, "metadata ABI application is absent"))?;
                if matching.next().is_some() {
                    return Err(foreign(
                        entry,
                        "metadata ABI application has competing declarations",
                    ));
                }
                let identity = CallingAbiIdentity {
                    requirement_identity: row.requirement_identity.clone(),
                    declaring_application: row.declaring_application.clone(),
                    operands: row.operands.clone(),
                };
                identity
                    .validate()
                    .map_err(|reason| foreign(entry, reason))?;
                if identity.id() != row.id {
                    return Err(foreign(
                        entry,
                        "metadata ABI coordinate differs from its exact identity",
                    ));
                }
                let selected = row
                    .projections_in_context(typed, self.purpose)
                    .next()
                    .ok_or_else(|| {
                        foreign(
                            entry,
                            "calling ABI has no declaration in the selected checked context",
                        )
                    })?;
                let storage = self.calling_abi_projected_storage(entry, row);
                declarations.push(PreparedAbi {
                    identity,
                    formals: selected.formals.clone(),
                    default_eligible: selected.default_eligible,
                    physical_owner: selected.physical_owner.clone(),
                    storage,
                });
            }
            Ok(PreparedCallingAbis {
                entry,
                declarations,
                boundary_applications,
            })
        })();
        self.scope = outer;
        self.lifetime_owner = previous_owner;
        prepared
    }

    fn calling_abi_projected_storage(
        &mut self,
        entry: MachineId,
        row: &crate::source_state::service_declarations::signatures::PreparedBoundaryAbiSignature,
    ) -> Result<PreparedStorage, String> {
        let typed = self.typed;
        let mut projections = row.projections_in_context(typed, self.purpose);
        let selected = projections
            .next()
            .ok_or("calling ABI has no source projection in the selected checked context")?;
        let mut previous: Option<PreparedStorage> = None;
        for original in std::iter::once(selected).chain(projections) {
            if previous.is_some()
                && (original.formals != selected.formals
                    || original.default_eligible != selected.default_eligible
                    || original.physical_owner != selected.physical_owner)
            {
                return Err("calling ABI source copies disagree on their declaration in the selected checked context".into());
            }
            let telescope = original.telescope.as_ref().map_err(Clone::clone)?;
            let projection = original.storage.as_ref().map_err(Clone::clone)?;
            if projection.parameters.len() != telescope.parameters.len() {
                return Err("calling ABI source parameters differ from its telescope".into());
            }
            self.bind_calling_storage_substitutions(
                entry,
                original.source,
                &projection.substitutions,
            )
            .map_err(|error| error.detail)?;
            let has_substitutions = !projection.substitutions.is_empty();
            let parameters = projection
                .parameters
                .iter()
                .map(|reference| {
                    let reference = if has_substitutions {
                        crate::source_state::type_system::source_projections::substituted_type_reference(
                            typed,
                            *reference,
                            &projection.substitutions,
                        )
                    } else {
                        *reference
                    };
                    self.calling_abi_parameter(entry, reference)
                })
                .collect::<Result<Vec<_>, _>>()?;
            // An omitted return type means Unit; confirm that on the original
            // declaration so a missing projected type is not mistaken for Unit.
            let omitted_unit = !projection.result.is_valid()
                && {
                    if let Some((_, signature)) = typed.trait_machine_signature(original.source) {
                        !signature.return_type.is_valid()
                    } else if let Some(machine) = typed.machine_by_symbol(original.source) {
                        matches!(typed.machine_states(machine).as_array(), Some([state]) if !state.return_type.is_valid())
                    } else {
                        false
                    }
                };
            if !omitted_unit
                && !typed
                    .type_reference_table
                    .contains_type_reference(projection.result)
            {
                return Err("calling ABI result lost its retained source type".into());
            }
            let result = if omitted_unit
                || matches!(
                    typed.type_reference_table.type_reference(projection.result),
                    TypeReferenceNode::Unit
                ) {
                None
            } else {
                let reference = if has_substitutions {
                    crate::source_state::type_system::source_projections::substituted_type_reference(
                        typed,
                        projection.result,
                        &projection.substitutions,
                    )
                } else {
                    projection.result
                };
                Some(self.calling_abi_storage(entry, reference)?)
            };
            if let Some(previous) = &previous {
                if previous.parameters != parameters {
                    return Err("calling ABI source copies disagree on parameter storage in the selected checked context".into());
                }
                if previous.result != result {
                    return Err("calling ABI source copies disagree on declared result storage in the selected checked context".into());
                }
                if &previous.telescope != telescope {
                    return Err("calling ABI source copies disagree on callback parameters in the selected checked context".into());
                }
            } else {
                previous = Some(PreparedStorage {
                    parameters,
                    result,
                    telescope: telescope.clone(),
                });
            }
        }
        previous.ok_or_else(|| "calling ABI has no retained source storage projection".into())
    }

    pub(in crate::read) fn calling_abi_storage(
        &mut self,
        entry: MachineId,
        reference: TypeReferenceHandle,
    ) -> Result<StructuralTypeId, String> {
        if !self
            .typed
            .type_reference_table
            .contains_type_reference(reference)
        {
            return Err("calling ABI storage lost its retained source type".into());
        }
        // Read the full qualified value type first so an observation-backed
        // `AccessPolicy` domain on `LayoutStorage` resolves to its `AccessView`
        // carrier, then drop outer domain qualifications to match the boundary
        // parameter's structural carrier.
        let carrier_ref = self
            .storage_carrier(entry, reference)
            .map_err(|error| error.detail)?;
        let value = match self.value_type(entry, reference) {
            Ok(value) => value
                .qualified(crate::body::Qualification::NONE)
                .unwrap_or(value),
            Err(_) => self
                .value_type(entry, carrier_ref)
                .map_err(|error| error.detail)?,
        };
        self.storage_type(entry, carrier_ref, value)
            .map_err(|error| error.detail)
    }

    pub(in crate::read) fn calling_abi_parameter(
        &mut self,
        entry: MachineId,
        reference: TypeReferenceHandle,
    ) -> Result<CallingAbiParameter, String> {
        if !self
            .typed
            .type_reference_table
            .contains_type_reference(reference)
        {
            return Err("calling ABI parameter lost its retained source type".into());
        }
        // Outer qualifications stay in the ABI key; unwrap only the outer
        // borrow here while inner reference domains go through the normal reader.
        let reference = self
            .storage_carrier(entry, reference)
            .map_err(|error| error.detail)?;
        let (reference, access, referent) =
            match self.typed.type_reference_table.type_reference(reference) {
                TypeReferenceNode::Reference {
                    referee,
                    access,
                    lifetime,
                } => {
                    if let Some(tag) = lifetime {
                        // Resolve the borrowed parameter's lifetime binder
                        // before projecting its ABI representation.
                        self.named_reference_region(
                            entry,
                            reference,
                            self.lifetime_owner,
                            tag.as_str(),
                        )
                        .map_err(|error| error.detail)?;
                    }
                    let access = match access {
                        language_core::ReferenceAccess::Shared => StructuralAccess::SharedBorrow,
                        language_core::ReferenceAccess::Mutable => StructuralAccess::MutableBorrow,
                        language_core::ReferenceAccess::WriteOnly => {
                            StructuralAccess::WriteOnlyBorrow
                        }
                    };
                    let (carrier, referent) = self
                        .borrowed_formal_carrier(entry, reference, *referee)
                        .map_err(|error| error.detail)?;
                    (carrier, access, referent)
                }
                TypeReferenceNode::Callable { .. }
                | TypeReferenceNode::Constrained { .. }
                | TypeReferenceNode::FixedArray { .. }
                | TypeReferenceNode::Slice { .. }
                | TypeReferenceNode::Generic { .. }
                | TypeReferenceNode::ConstExpression(_)
                | TypeReferenceNode::Named { .. }
                | TypeReferenceNode::Unit => (
                    reference,
                    StructuralAccess::Owned,
                    crate::body::BorrowedReferent::Value,
                ),
            };
        let structural_type = if referent == crate::body::BorrowedReferent::Slice
            && access == StructuralAccess::MutableBorrow
        {
            let value = self
                .formal_value_type(entry, reference, referent)
                .map_err(|error| error.detail)?;
            self.storage_type(entry, reference, value)
                .map_err(|error| error.detail)?
        } else {
            self.calling_abi_storage(entry, reference)?
        };
        // Record the same structural type for callback checking (including
        // borrowed slice descriptors).
        let callback_backing = self.records.get(structural_type).map(|_| structural_type);
        Ok(CallingAbiParameter {
            structural_type,
            callback_backing,
            access,
        })
    }
}

impl PreparedCallingAbis {
    /// Writes ABI declarations into the module under construction without
    /// registering new boundary operations or mutating published storage.
    pub(crate) fn publish(self, module: &mut TerminalModule) -> Checked<()> {
        if !self.declarations.is_empty() {
            let mut identities = std::mem::take(&mut module.identities).into_builder();
            let rows = self
                .declarations
                .into_iter()
                .map(|prepared| {
                    let id = prepared.identity.id();
                    let storage = prepared.storage.map(|storage| CallingAbiStorage {
                        parameters: storage.parameters,
                        result: storage.result,
                        telescope: intern_telescope(storage.telescope, &mut identities),
                    });
                    CallingAbiDeclaration {
                        id,
                        requirement_identity: identities
                            .intern(&prepared.identity.requirement_identity),
                        declaring_application: identities
                            .intern(&prepared.identity.declaring_application),
                        operands: prepared
                            .identity
                            .operands
                            .iter()
                            .map(|operand| CallingStaticOperand {
                                ordinal: operand.ordinal,
                                kind: operand.kind,
                                identity: identities.intern(&operand.identity),
                            })
                            .collect(),
                        formals: prepared.formals,
                        default_eligible: prepared.default_eligible,
                        physical_owner: prepared.physical_owner,
                        storage,
                    }
                })
                .collect::<Vec<_>>();
            module.identities = identities.build();
            module.interfaces.calling_abi_signatures =
                crate::publication::calling::join_abi_declarations(
                    self.entry,
                    &module.identities,
                    &module.types.structural_types,
                    &module.interfaces.calling_abi_signatures,
                    &rows,
                )?;
        } else if !module.interfaces.calling_abi_signatures.is_empty() {
            module.interfaces.calling_abi_signatures =
                crate::publication::calling::join_abi_declarations(
                    self.entry,
                    &module.identities,
                    &module.types.structural_types,
                    &module.interfaces.calling_abi_signatures,
                    &[],
                )?;
        }
        if !self.boundary_applications.is_empty() {
            for application in self.boundary_applications {
                if module.boundary_machine(application.boundary).is_none() {
                    return Err(foreign(
                        self.entry,
                        "calling ABI association lost its exact boundary",
                    ));
                }
                if let Some(existing) = module
                    .interfaces
                    .calling_signatures
                    .iter()
                    .find(|row| row.boundary == application.boundary)
                {
                    if existing != &application {
                        return Err(foreign(
                            self.entry,
                            "boundary calling metadata conflicts with its exact ABI application",
                        ));
                    }
                } else {
                    module.interfaces.calling_signatures.push(application);
                }
            }
            if module.interfaces.calling_signatures.len() > 1 {
                module
                    .interfaces
                    .calling_signatures
                    .sort_by_key(|row| row.boundary);
            }
        }
        Ok(())
    }
}

pub(crate) fn intern_telescope(
    source: BoundaryTelescope,
    identities: &mut TerminalIdentityTableBuilder,
) -> CallingSignatureTelescope {
    CallingSignatureTelescope {
        parameters: source
            .parameters
            .into_iter()
            .map(|formal| CallingRuntimeFormal {
                identity: formal.identity,
                native_ordinal: formal.native_ordinal,
            })
            .collect(),
        binders: source
            .binders
            .into_iter()
            .map(|binder| CallingCallbackBinder {
                binder: binder.binder,
                requirement: binder.requirement,
                requirement_identity: identities.intern(&binder.requirement_identity),
                static_machine_ordinal: binder.static_machine_ordinal,
                invokes_synchronously: binder.invokes_synchronously,
            })
            .collect(),
        direct_callbacks: source
            .direct_callbacks
            .into_iter()
            .map(|callback| CallingDirectCallback {
                identity: callback.identity,
                native_ordinal: callback.native_ordinal,
                binder: callback.binder,
                requirement: callback.requirement,
            })
            .collect(),
    }
}

#[cfg(test)]
mod descriptor_storage_tests {
    use super::*;
    use crate::source_state::data::{DataDefinition, DataField, DataMember, DataProperties};
    use crate::source_state::types::{DomainConstraint, TypeConstraintNode};
    use crate::source_symbols::{SymbolTableBuilder, builtin_type_symbols};
    use arena::IdTable;
    use language_core::Multiplicity;
    use semantic_vocabulary::{IntegerType, ScalarType};
    use symbols::{BuiltinTypeAtom, SymbolKind, SymbolNameRef};

    fn fixture() -> (
        crate::source_state::TypedTrees,
        TypeReferenceHandle,
        TypeReferenceHandle,
        TypeReferenceHandle,
        TypeReferenceHandle,
    ) {
        let mut builder = SymbolTableBuilder::new();
        let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let children = builder.insert_children(
            root,
            builtin_type_symbols().into_iter().chain([
                (SymbolKind::Data, SymbolNameRef::Static("BufferClaim")),
                (SymbolKind::Domain, SymbolNameRef::Static("Granted")),
                (SymbolKind::Data, SymbolNameRef::Static("Envelope")),
            ]),
        );
        let declaration = children.handles().nth(symbols::BUILTIN_TYPE_COUNT).unwrap();
        let domain = children
            .handles()
            .nth(symbols::BUILTIN_TYPE_COUNT + 1)
            .unwrap();
        let envelope_symbol = children
            .handles()
            .nth(symbols::BUILTIN_TYPE_COUNT + 2)
            .unwrap();
        let inner = builder
            .insert_children(
                envelope_symbol,
                [(SymbolKind::Field, SymbolNameRef::Static("inner"))],
            )
            .handle_at(0);
        let fields = builder.insert_children(
            declaration,
            [
                (SymbolKind::Field, SymbolNameRef::Static("origin")),
                (SymbolKind::Field, SymbolNameRef::Static("count")),
            ],
        );
        let mut typed = crate::source_state::TypedTrees {
            symbols: builder.finish(),
            ..Default::default()
        };
        let mut named = |symbol, name: &str| {
            typed.type_reference_table.insert(TypeReferenceNode::Named {
                symbol,
                name: name.into(),
            })
        };
        let address = named(
            children
                .handles()
                .nth(BuiltinTypeAtom::Address.ordinal())
                .unwrap(),
            "address",
        );
        let length = named(
            children
                .handles()
                .nth(BuiltinTypeAtom::U64.ordinal())
                .unwrap(),
            "u64",
        );
        let record = named(declaration, "BufferClaim");
        let envelope = named(envelope_symbol, "Envelope");
        let members = typed.data_members.insert_many([
            DataMember::Field(DataField {
                symbol: fields.handle_at(0),
                name: "origin".into(),
                type_reference: address,
                ..Default::default()
            }),
            DataMember::Field(DataField {
                symbol: fields.handle_at(1),
                name: "count".into(),
                type_reference: length,
                ..Default::default()
            }),
        ]);
        typed.push_data_definition(DataDefinition {
            symbol: declaration,
            name: "BufferClaim".into(),
            members,
            properties: DataProperties {
                multiplicity: Multiplicity::Linear,
            },
            ..Default::default()
        });
        let members = typed
            .data_members
            .insert_many([DataMember::Field(DataField {
                symbol: inner,
                name: "inner".into(),
                type_reference: record,
                ..Default::default()
            })]);
        typed.push_data_definition(DataDefinition {
            symbol: envelope_symbol,
            name: "Envelope".into(),
            members,
            properties: DataProperties {
                multiplicity: Multiplicity::Affine,
            },
            ..Default::default()
        });
        let constraints =
            typed
                .type_reference_table
                .insert_constraints([TypeConstraintNode::Domain(DomainConstraint {
                    name: "Granted".into(),
                    symbol: domain,
                    ..Default::default()
                })]);
        let qualified = typed
            .type_reference_table
            .insert(TypeReferenceNode::Constrained {
                base_type: record,
                constraints,
            });
        (typed, address, record, qualified, envelope)
    }

    #[test]
    fn borrowed_slice_abi_formals_use_the_checked_descriptor() {
        use language_core::ReferenceAccess;

        let (mut typed, address, _, qualified, _) = fixture();
        let byte_symbol = typed
            .symbols
            .builtin_atom_symbol(BuiltinTypeAtom::U8)
            .unwrap();
        let byte = typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol: byte_symbol,
            name: "u8".into(),
        });
        let bytes = typed
            .type_reference_table
            .insert(TypeReferenceNode::Slice { element_type: byte });
        let addresses = typed.type_reference_table.insert(TypeReferenceNode::Slice {
            element_type: address,
        });
        let cases = [
            (
                bytes,
                ReferenceAccess::Shared,
                StructuralAccess::SharedBorrow,
            ),
            (
                bytes,
                ReferenceAccess::Mutable,
                StructuralAccess::MutableBorrow,
            ),
            (
                addresses,
                ReferenceAccess::Shared,
                StructuralAccess::SharedBorrow,
            ),
        ];
        let written = cases.map(|(referee, access, expected_access)| {
            let reference = typed
                .type_reference_table
                .insert(TypeReferenceNode::Reference {
                    referee,
                    access,
                    lifetime: None,
                });
            (reference, expected_access)
        });
        let TypeReferenceNode::Constrained { constraints, .. } =
            typed.type_reference_table.type_reference(qualified)
        else {
            panic!("the fixture retains its declared qualification");
        };
        let constraints = *constraints;
        let qualified_written = written.map(|(reference, _)| {
            typed
                .type_reference_table
                .insert(TypeReferenceNode::Constrained {
                    base_type: reference,
                    constraints,
                })
        });
        let stored_mutable = typed
            .type_reference_table
            .insert(TypeReferenceNode::Reference {
                referee: written[1].0,
                access: ReferenceAccess::Mutable,
                lifetime: None,
            });
        let entry = MachineId::new(1).unwrap();
        let mut program = Program::new(&typed, false);
        let checked = written.map(|(reference, access)| {
            let ordinary = program.value_type(entry, reference).unwrap();
            let formal = program
                .formal_value_type(entry, reference, crate::body::BorrowedReferent::Slice)
                .unwrap();
            let crate::ValueType::Record(carrier, _, _) = formal else {
                panic!("a borrowed slice has structural descriptor storage");
            };
            if access == StructuralAccess::MutableBorrow {
                assert_ne!(formal, ordinary);
                assert_eq!(
                    program.data_type(entry, carrier).unwrap().shape,
                    crate::StorageShape::ByteSequence(
                        terminal_psi::ByteSequenceCarrier::BorrowedView { access: None }
                    )
                );
            } else {
                assert_eq!(formal, ordinary);
            }
            carrier
        });
        let crate::ValueType::Record(stored_carrier, _, _) =
            program.value_type(entry, written[1].0).unwrap()
        else {
            panic!("a stored view has structural descriptor storage");
        };
        program.begin_declaration_storage(entry, 0).unwrap();
        let owned = program.calling_abi_parameter(entry, bytes).unwrap();
        assert_eq!(owned.access, StructuralAccess::Owned);
        for (((reference, access), qualified), carrier) in
            written.into_iter().zip(qualified_written).zip(checked)
        {
            assert_ne!(carrier, owned.structural_type);
            assert_eq!(
                program.calling_abi_parameter(entry, reference).unwrap(),
                CallingAbiParameter {
                    structural_type: carrier,
                    callback_backing: Some(carrier),
                    access,
                },
            );
            // An outer qualification keeps the same access, descriptor, and
            // callback backing.
            assert_eq!(
                program.calling_abi_parameter(entry, qualified).unwrap(),
                program.calling_abi_parameter(entry, reference).unwrap(),
            );
        }
        assert_eq!(
            program
                .calling_abi_parameter(entry, stored_mutable)
                .unwrap(),
            CallingAbiParameter {
                structural_type: stored_carrier,
                callback_backing: Some(stored_carrier),
                access: StructuralAccess::MutableBorrow,
            },
        );
    }

    #[test]
    fn calling_parameters_retain_their_complete_direct_callback_backing() {
        let (mut typed, address, record, qualified, _) = fixture();
        let borrowed = typed
            .type_reference_table
            .insert(TypeReferenceNode::Reference {
                referee: qualified,
                access: language_core::ReferenceAccess::Shared,
                lifetime: None,
            });
        let constrained_nested = typed
            .type_reference_table
            .insert(TypeReferenceNode::Reference {
                referee: borrowed,
                access: language_core::ReferenceAccess::Shared,
                lifetime: None,
            });
        let stored_reference = typed
            .type_reference_table
            .insert(TypeReferenceNode::Reference {
                referee: record,
                access: language_core::ReferenceAccess::Shared,
                lifetime: None,
            });
        let nested = typed
            .type_reference_table
            .insert(TypeReferenceNode::Reference {
                referee: stored_reference,
                access: language_core::ReferenceAccess::Shared,
                lifetime: None,
            });
        let entry = MachineId::new(1).unwrap();
        let mut program = Program::new(&typed, false);
        program.begin_declaration_storage(entry, 0).unwrap();
        let owned = program.calling_abi_parameter(entry, record).unwrap();
        let loan = program.calling_abi_parameter(entry, borrowed).unwrap();
        assert_eq!(owned.access, StructuralAccess::Owned);
        assert_eq!(loan.access, StructuralAccess::SharedBorrow);
        assert_eq!(loan.structural_type, owned.structural_type);
        for parameter in [&owned, &loan] {
            assert_eq!(parameter.callback_backing, Some(parameter.structural_type));
            assert!(program.records.get(parameter.structural_type).is_some());
        }
        let scalar = program.calling_abi_parameter(entry, address).unwrap();
        assert_eq!(scalar.callback_backing, Some(scalar.structural_type));
        // Only the outer borrow is unwrapped; a stored inner reference still
        // requires its referent's domain declaration.
        assert_eq!(
            program
                .calling_abi_parameter(entry, constrained_nested)
                .unwrap_err(),
            "domain application is missing its prepared theory",
        );
        let descriptor = program.calling_abi_parameter(entry, nested).unwrap();
        assert_eq!(
            descriptor.callback_backing,
            Some(descriptor.structural_type)
        );
        assert_ne!(descriptor.structural_type, owned.structural_type);
        assert!(
            matches!(program.records.get(descriptor.structural_type).unwrap().shape,
            crate::body::StorageShape::Reference { referent, access: StructuralAccess::SharedBorrow }
                if referent == owned.structural_type)
        );
    }

    #[test]
    fn actual_linear_address_carrier_is_described_without_admitting_a_body_or_grant() {
        let (typed, address, record, qualified, envelope) = fixture();
        let entry = MachineId::new(1).unwrap();
        let original = typed.type_reference_table.type_reference(qualified).clone();
        let mut executable = Program::new(&typed, false);
        // Addresses remain scalars; describing a linear record's layout here
        // does not bypass its claim checks.
        assert_eq!(
            executable.value_type(entry, address).unwrap().scalar(),
            Some(ScalarType::Integer(
                IntegerType::supported_address_representation()
            ))
        );
        let crate::ValueType::Record(value_record, _, _) =
            executable.value_type(entry, record).unwrap()
        else {
            panic!("a linear value retains its declared structural carrier");
        };
        assert_eq!(
            executable.records.get(value_record).unwrap().multiplicity,
            terminal_psi::StructuralMultiplicity::Linear
        );
        let mut program = Program::new(&typed, false);
        program.begin_declaration_storage(entry, 0).unwrap();
        let storage = program.calling_abi_storage(entry, qualified).unwrap();
        assert_eq!(
            program.records.get(storage).unwrap().multiplicity,
            terminal_psi::StructuralMultiplicity::Linear
        );
        assert!(!program.records.get(storage).unwrap().is_copyable());
        assert_eq!(
            typed.type_reference_table.type_reference(qualified),
            &original
        );
        let nested = program.calling_abi_storage(entry, envelope).unwrap();
        assert_eq!(
            program.records.get(nested).unwrap().multiplicity,
            terminal_psi::StructuralMultiplicity::Affine
        );
        // ABI metadata still records callback backing for linear and scalar
        // parameters.
        let parameters = [address, qualified, envelope]
            .map(|reference| program.calling_abi_parameter(entry, reference).unwrap());
        let fields = program.records.get(storage).unwrap().fields();
        assert_eq!(fields.len(), 2);
        assert_eq!(
            fields[0].value_type.scalar(),
            Some(ScalarType::Integer(
                IntegerType::supported_address_representation()
            ))
        );
        let bodies = IdTable::default();

        let declared = crate::lower::places::declare(
            entry,
            &program.records,
            &bodies,
            std::iter::empty::<&crate::Signature>(),
            &program.byte_domains,
            Some(program.typed),
            TerminalIdentityTableBuilder::default(),
        )
        .unwrap();
        for parameter in parameters {
            assert_eq!(parameter.callback_backing, Some(parameter.structural_type));
            assert!(
                declared
                    .structural_types
                    .iter()
                    .any(|row| Some(row.id) == parameter.callback_backing)
            );
        }
        let canonical = declared
            .structural_types
            .iter()
            .find(|row| row.id == storage)
            .unwrap();
        assert!(canonical.owns_linear_claim);
        assert!(!canonical.is_copyable());
        assert!(!canonical.no_code_affine_cleanup);
        assert!(!canonical.descriptor_cleanup);
        assert_eq!(
            canonical.multiplicity,
            terminal_psi::StructuralMultiplicity::Linear
        );
        let envelope = declared
            .structural_types
            .iter()
            .find(|row| row.id == nested)
            .unwrap();
        assert_eq!(
            envelope.multiplicity,
            terminal_psi::StructuralMultiplicity::Affine
        );
        assert!(!envelope.owns_linear_claim);
        assert!(!envelope.no_code_affine_cleanup);
        assert!(!envelope.descriptor_cleanup);
        assert!(program.source_record_correspondence(entry).is_ok());
        assert!(
            program
                .body(entry)
                .unwrap_err()
                .detail
                .contains("after storage metadata")
        );
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::source_inputs::SourceMap;
    use crate::source_state::service_declarations::signatures::{
        PreparedAbiSource, PreparedAbiStorage, PreparedBoundaryAbiSignature,
    };
    use crate::source_symbols::SymbolTableBuilder;
    use source_admission::SourceOrigin;
    use source_admission::SourceResolutionStratum;
    use source_provenance::DependencyScope;
    use source_text::{SourceSpan, Span};
    use symbols::{BuiltinTypeAtom, SymbolKind, SymbolNameRef};

    fn projection(source: SymbolHandle, result: TypeReferenceHandle) -> PreparedAbiSource {
        PreparedAbiSource {
            source,
            formals: Vec::new(),
            default_eligible: true,
            physical_owner: Ok(semantic_vocabulary::CallingDeclarationOwner::BoundaryTrait),
            telescope: Ok(BoundaryTelescope::default()),
            storage: Ok(PreparedAbiStorage {
                parameters: Vec::new(),
                result,
                substitutions: Vec::new(),
            }),
        }
    }

    fn fixture() -> (
        crate::source_state::TypedTrees,
        PreparedBoundaryAbiSignature,
        TypeReferenceHandle,
    ) {
        let mut sources = SourceMap::default();
        let instances = [DependencyScope::Product, DependencyScope::Build].map(|scope| {
            sources
                .add_checked_instance(
                    "package/api.omg".into(),
                    "read",
                    "package".into(),
                    None,
                    SourceOrigin::User,
                    SourceResolutionStratum::Base,
                    scope,
                )
                .source_id
        });
        let mut builder = SymbolTableBuilder::with_sources(Some(Arc::new(sources)));
        let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let children = SymbolTableBuilder::child_handles(
            builder.insert_children(
                root,
                crate::source_symbols::builtin_type_symbols()
                    .into_iter()
                    .chain(instances.map(|instance| {
                        (
                            SymbolKind::Machine,
                            SymbolNameRef::Source(SourceSpan::new(instance, Span::new(0, 4))),
                        )
                    })),
            ),
        )
        .collect::<Vec<_>>();
        let owners = &children[children.len() - 2..];
        let mut typed = crate::source_state::TypedTrees {
            symbols: builder.finish(),
            ..Default::default()
        };
        let types = [
            (
                BuiltinTypeAtom::Integer(numerics::integer_carrier::FixedInteger::unsigned(32)),
                "u32",
            ),
            (BuiltinTypeAtom::U64, "u64"),
        ]
        .map(|(atom, name)| {
            typed.type_reference_table.insert(TypeReferenceNode::Named {
                symbol: children[atom.ordinal()],
                name: name.into(),
            })
        });
        let row = PreparedBoundaryAbiSignature {
            id: CallingSignatureId::for_application(
                "Service::read",
                "Service",
                std::iter::empty::<(u32, semantic_vocabulary::CallingOperandKind, &str)>(),
            ),
            requirement_identity: "Service::read".into(),
            declaring_application: "Service".into(),
            operands: Vec::new(),
            projections: vec![
                projection(owners[0], types[0]),
                projection(owners[1], types[1]),
            ],
        };
        (typed, row, types[1])
    }

    #[test]
    fn calling_storage_uses_its_checked_context() {
        let (typed, row, _) = fixture();
        for (purpose, width) in [(DependencyScope::Product, 32), (DependencyScope::Build, 64)] {
            let mut program = Program::new(&typed, false);
            program.purpose = purpose;
            let entry = MachineId::new(1).unwrap();
            program.begin_declaration_storage(entry, 0).unwrap();
            let storage = program.calling_abi_projected_storage(entry, &row).unwrap();
            let crate::StorageShape::PrimitiveScalar {
                scalar_type: semantic_vocabulary::ScalarType::Integer(integer),
                ..
            } = program.records.get(storage.result.unwrap()).unwrap().shape
            else {
                panic!("integer result")
            };
            assert_eq!(integer.bits(), Some(width));
        }
    }

    #[test]
    fn unavailable_calling_projection_stays_with_its_source_context() {
        let (typed, mut row, _) = fixture();
        row.projections[1].telescope = Err("unavailable Build callback telescope".into());
        row.projections[1].storage = Err("unavailable Build storage".into());
        let mut program = Program::new(&typed, false);
        let entry = MachineId::new(1).unwrap();
        program.begin_declaration_storage(entry, 0).unwrap();
        assert!(program.calling_abi_projected_storage(entry, &row).is_ok());
        program.purpose = DependencyScope::Build;
        assert_eq!(
            program
                .calling_abi_projected_storage(entry, &row)
                .err()
                .unwrap(),
            "unavailable Build callback telescope"
        );
        row.projections[1].telescope = Ok(BoundaryTelescope::default());
        assert_eq!(
            program
                .calling_abi_projected_storage(entry, &row)
                .err()
                .unwrap(),
            "unavailable Build storage"
        );
        row.projections.remove(1);
        assert!(
            program
                .calling_abi_projected_storage(entry, &row)
                .err()
                .unwrap()
                .contains("no source projection in the selected checked context")
        );
    }

    #[test]
    fn conflicting_calling_storage_in_one_context_still_refuses() {
        let (typed, mut row, other_result) = fixture();
        let source = row.projections[0].source;
        row.projections.push(projection(source, other_result));
        let mut program = Program::new(&typed, false);
        let entry = MachineId::new(1).unwrap();
        program.begin_declaration_storage(entry, 0).unwrap();
        assert_eq!(
            program
                .calling_abi_projected_storage(entry, &row)
                .err()
                .unwrap(),
            "calling ABI source copies disagree on declared result storage in the selected checked context"
        );
    }

    #[test]
    fn calling_storage_retains_callback_telescopes_and_rejects_disagreements() {
        let (typed, mut row, _) = fixture();
        let requirement_identity = "CallbackTrait::handle".to_owned();
        let requirement = semantic_vocabulary::callback_requirement_id(&requirement_identity);
        let binder = semantic_vocabulary::nominal_callback_binder_id("Service::read", 0, "Handler");
        let direct_id =
            semantic_vocabulary::nominal_callback_native_parameter_id("Service::read", "handler");
        let telescope = BoundaryTelescope {
            parameters: Vec::new(),
            binders: vec![
                application_identity::callback_declarations::BoundaryCallbackBinderDeclaration {
                    binder,
                    requirement,
                    static_machine_ordinal: 0,
                    requirement_identity: requirement_identity.clone(),
                    invokes_synchronously: false,
                },
            ],
            direct_callbacks: vec![
                application_identity::callback_declarations::BoundaryDirectCallbackDeclaration {
                    name: "handler".into(),
                    identity: direct_id,
                    native_ordinal: 0,
                    binder,
                    requirement,
                },
            ],
        };
        row.projections[0].telescope = Ok(telescope.clone());
        let mut program = Program::new(&typed, false);
        let entry = MachineId::new(1).unwrap();
        program.begin_declaration_storage(entry, 0).unwrap();
        let storage = program.calling_abi_projected_storage(entry, &row).unwrap();
        assert_eq!(storage.telescope, telescope);
        let mut identities = terminal_psi::TerminalIdentityTable::default().into_builder();
        let interned = intern_telescope(storage.telescope, &mut identities);
        let table = identities.build();
        assert_eq!(interned.binders.len(), 1);
        assert_eq!(
            table.text(interned.binders[0].requirement_identity),
            Some(requirement_identity.as_str())
        );
        assert_eq!(interned.direct_callbacks.len(), 1);
        assert_eq!(interned.direct_callbacks[0].binder, binder);

        // Negative twin: a duplicate projection with a different callback
        // parameter list in the same context must still be rejected.
        let source = row.projections[0].source;
        let result = row.projections[0].storage.as_ref().unwrap().result;
        row.projections.push(projection(source, result));
        assert_eq!(
            program
                .calling_abi_projected_storage(entry, &row)
                .err()
                .unwrap(),
            "calling ABI source copies disagree on callback parameters in the selected checked context"
        );
    }

    #[test]
    fn readings_of_one_program_share_boundary_signatures_without_full_catalog() {
        // Conformance wrappers and ABI reads on the same typed program share
        // one PreparedBoundarySignatures across purposes without assembling a
        // full PreparedServiceCatalog.
        let (typed, row, _) = fixture();
        let shared = crate::shared_reading(&typed);
        let entry = MachineId::new(1).unwrap();
        let boundary = [row.projections[0].source];
        let mut refusals = Vec::new();
        for purpose in [
            DependencyScope::Product,
            DependencyScope::Product,
            DependencyScope::Build,
        ] {
            let mut program = Program::with_captures(&typed, false, purpose, shared.clone());
            if purpose == DependencyScope::Build {
                program.declaration_metadata.extend(boundary);
                program.prepare_calling_policy_roots(entry).unwrap();
                assert_eq!(shared.prepared_calling_catalogs(), 0);
            }
            program.begin_declaration_storage(entry, 0).unwrap();
            let refused = match program.prepare_calling_abis(entry, &boundary) {
                Ok(_) => panic!("the fixture boundary has no exact schema"),
                Err(refusal) => {
                    assert_eq!(
                        refusal.reason,
                        terminal_check_tables::RefusalReason::ForeignIdentity
                    );
                    refusal.detail
                }
            };
            refusals.push(refused);
            assert!(shared.has_prepared_boundary_signatures());
            assert_eq!(shared.prepared_calling_catalogs(), 0);
        }
        let first = shared.boundary_signatures(&typed);
        let again = shared.boundary_signatures(&typed);
        assert!(Arc::ptr_eq(first, again));
        // Reusing the shared signatures produces the same refusal.
        assert_eq!(refusals[0], refusals[1]);
        assert_eq!(refusals[1], refusals[2]);
        assert_eq!(
            refusals[0],
            "metadata declaration has no exact boundary schema"
        );
    }

    #[test]
    fn calling_policy_roots_skips_boundary_signatures_without_calling_vocabulary() {
        let (typed, row, _) = fixture();
        let shared = crate::shared_reading(&typed);
        let entry = MachineId::new(1).unwrap();
        let mut program =
            Program::with_captures(&typed, false, DependencyScope::Build, shared.clone());
        program.declaration_metadata.push(row.projections[0].source);
        program.prepare_calling_policy_roots(entry).unwrap();
        assert!(!shared.has_prepared_boundary_signatures());
        assert_eq!(shared.prepared_calling_catalogs(), 0);
    }

    /// A conformance wrapper may summarize ordinary callees, but a selected
    /// calling policy's `plan` must keep its body for publication.
    #[test]
    fn a_witness_keeps_the_body_of_a_selected_calling_policy() {
        let (typed, _, _) = fixture();
        let symbol = typed
            .machines()
            .first()
            .map_or(SymbolHandle::invalid(), |machine| machine.symbol);
        let mut program = Program::with_captures(
            &typed,
            false,
            DependencyScope::Product,
            crate::shared_reading(&typed),
        );
        let complete = |program: &mut Program<'_>| {
            program
                .read_row(symbol, |_, _| {
                    Ok(crate::read::machine::MachineRow {
                        signature: crate::body::Signature::unread(),
                        context: Default::default(),
                    })
                })
                .unwrap()
        };
        let ordinary = complete(&mut program);
        let policy = complete(&mut program);

        program.retain_calling_policy_body(policy);

        assert!(program.keeps_witness_body(policy));
        assert!(!program.keeps_witness_body(ordinary));
    }
}
