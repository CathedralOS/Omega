//! Retain public requirement contracts before releasing their checked forms.

use crate::body::{Policy, Signature};
use crate::callables::static_contracts::SourceServiceCeiling;
use crate::publication::{RequirementReview, RequirementReviewMetadata, RequirementService};
use crate::read::Program;
use crate::source_state::signature::StateSignature;
use crate::source_state::trait_definition::{AppliedTraitScope, TraitDefinition};
use semantic_vocabulary::MachineId;
use symbols::SymbolHandle;
use terminal_psi::{BoundaryLifetimeDependency, TerminalCallableTermination, TerminalModule};

impl Program<'_> {
    pub(crate) fn review_requirements(
        &self,
        context: MachineId,
        module: &TerminalModule,
    ) -> Vec<RequirementReview> {
        // Read closed schemas from the primary form and generic declarations
        // from their bodyless forms: a requirement's own header, or the schema
        // row its generic trait's check form reads because other forms defer
        // the requirement to it. Generic body instances can repeat headers
        // and must not contribute a second account of the declaration.
        let mut signatures: Vec<(SymbolHandle, &Signature, Option<MachineId>)> = self
            .static_contracts
            .schemas
            .iter()
            .flat_map(|schema| &schema.requirements)
            .filter(|row| !self.rigid || self.owned_schema_requirements.contains(&row.declaration))
            .filter_map(|row| {
                row.signature
                    .as_ref()
                    .map(|signature| (row.declaration, signature, None))
            })
            .collect();
        if !self.rigid || module.entry.is_none() {
            signatures.extend(self.declared_requirement_headers().filter_map(
                |(declaration, machine)| {
                    self.signatures
                        .get(machine)
                        .map(|signature| (declaration, signature, Some(machine)))
                },
            ));
        }
        // A dependency call checks its one boundary member without rooting
        // the declaring trait or its siblings. Keep that original header (or
        // closed application header, keyed by its own applied symbol) when the
        // primary form has no schema for it.
        if !self.rigid && !self.boundaries.rows.is_empty() {
            let mut reviewed: Vec<(u32, u32)> = signatures
                .iter()
                .map(|&(declaration, _, _)| (declaration.arena_index(), declaration.generation()))
                .collect();
            reviewed.sort_unstable();
            reviewed.dedup();
            signatures.extend(self.boundaries.rows.iter().filter_map(|(_, boundary)| {
                let key = (boundary.source.arena_index(), boundary.source.generation());
                (boundary.kind == semantic_vocabulary::BoundaryRequirementKind::Trait
                    && reviewed.binary_search(&key).is_err())
                .then_some((boundary.source, &boundary.signature, None))
            }));
        }
        signatures
            .into_iter()
            .filter_map(|(declaration, signature, machine)| {
                let (owner, source) = self.typed.trait_machine_signature(declaration)?;
                if !owner.is_public && !owner.is_boundary {
                    return None;
                }
                let metadata = self.read_public_requirement_contract(
                    context,
                    module,
                    signature,
                    (owner, source),
                    machine,
                );
                Some(RequirementReview {
                    declaration,
                    metadata,
                })
            })
            .collect()
    }

    fn read_public_requirement_contract(
        &self,
        context: MachineId,
        module: &TerminalModule,
        signature: &Signature,
        definition: (&TraitDefinition, &StateSignature),
        machine: Option<MachineId>,
    ) -> Result<RequirementReviewMetadata, String> {
        let (owner, source) = definition;
        if !owner.lifetime_parameters.is_empty()
            || (!source.conformance_bounds.is_empty()
                && !crate::read::subjects::served_requirement_conformance_bounds(
                    self.typed, source,
                ))
            || (!source.native_callback_parameters.is_empty() && !owner.is_boundary)
            || (source.is_default && owner.is_boundary)
        {
            return Err(
                "public requirement review needs its complete parent lifetime, conformance, boundary default, or callback contract"
                    .to_owned(),
            );
        }
        let application =
            if let Some(closed) = self.typed.closed_requirement_application(source.symbol) {
                closed
                    .trait_scope
                    .scope(self.typed)
                    .ok_or("public requirement lost its closed receiver scope")?
            } else {
                AppliedTraitScope::abstract_scope(owner)
            };
        let exact_sources = self
            .exact_toolchain_sources()
            .map_err(|_| "public requirement review lost exact toolchain source custody")?;
        let (parameter_types, result, elided) = self
            .typed
            .exact_requirement_definition_types(&application, source, exact_sources)
            .ok_or("public requirement has no complete exact signature identity")?;
        let lifetime_parameter_count = source
            .lifetime_parameters
            .len()
            .checked_add(elided)
            .ok_or("public requirement lifetime namespace exceeds usize")?;
        let envelope = self
            .static_envelope(context, source, owner.is_boundary)
            .map_err(|refusal| format!("public requirement operational envelope: {refusal:?}"))?;
        let service = |id| {
            let scope = self.typed.service_effect_scope(id, None)?;
            let declaration = scope.declaration;
            let application = if declaration.type_parameters.is_empty()
                && declaration.lifetime_parameters.is_empty()
            {
                None
            } else {
                Some(
                    scope
                        .portable_application_identity(self.typed)
                        .and_then(|id| self.typed.type_identity_text(id))
                        .ok_or("public requirement lost its service application")?,
                )
            };
            Ok::<_, &'static str>(RequirementService {
                declaration: declaration.symbol,
                application,
            })
        };
        let service_reach = match &envelope.service_reach {
            SourceServiceCeiling::Open => None,
            SourceServiceCeiling::Closed(services) => Some(
                services
                    .iter()
                    .map(|id| service(*id))
                    .collect::<Result<Vec<_>, _>>()?,
            ),
        };
        let synchronous_invocations = envelope
            .invocations
            .iter()
            .map(|invocation| invocation.try_map_service(|id| service(*id)))
            .collect::<Result<_, _>>()?;
        let terminates = match envelope.termination {
            TerminalCallableTermination::NotGuaranteed => false,
            TerminalCallableTermination::Terminates { ref premises } if premises.is_empty() => true,
            _ => {
                return Err(
                    "public requirement review needs its complete progress premises".to_owned(),
                );
            }
        };
        let published_groups = if let Some(machine) = machine {
            let header = module
                .machine(machine)
                .ok_or("public requirement lost its published header")?;
            if !header.blocks.is_empty() || self.symbols.get(machine) != Some(&source.symbol) {
                return Err(
                    "public requirement review does not own a bodyless declaration header"
                        .to_owned(),
                );
            }
            header.contract.result_lifetimes.as_ref()
        } else {
            None
        };
        // Some headers publish reference groups during lowering.
        // Byte views can have declared lifetimes even when that
        // publication has no ordinary reference to record.
        //
        // A frontier can stay unresolved because the result is a template,
        // such as `forward(value: Value) -> Value`. Returned borrows name only
        // place parameters, so with none the record is the same for every
        // instantiation; each closed use still forms its own frontier.
        // A bare type-parameter result, as in
        // `last<T>(bytes: @[T; Count]) -> T`, is the same: with no named
        // lifetime of its own, every place region is elided, and a type
        // argument chosen by the caller cannot name one. A closed application
        // such as `last<3, @'a Ticket>` keeps that template's record; its
        // result's `'a` belongs to the caller, not to `bytes`.
        let groups = if self.template_result_names_no_place(source) {
            Vec::new()
        } else if let Some(groups) = published_groups {
            groups.clone()
        } else {
            match self.declared_result_lifetimes(
                machine.unwrap_or(context),
                signature,
                &module.types.structural_types,
            )? {
                Some(groups) => groups,
                None if (0..signature.parameters.len())
                    .all(|position| !signature.is_place(position)) =>
                {
                    Vec::new()
                }
                None => {
                    return Err(
                        "public requirement result has an unresolved lifetime frontier".to_owned(),
                    );
                }
            }
        };
        let mut result_lifetimes = Vec::new();
        for group in groups {
            // Caller-chosen lifetimes are bound by the scoped result type.
            if group.inputs.is_empty() {
                continue;
            }
            let mut inputs = Vec::new();
            for input in group.inputs {
                inputs.push(match input {
                    BoundaryLifetimeDependency::Referent {
                        argument_index,
                        access,
                    } => BoundaryLifetimeDependency::Referent {
                        argument_index,
                        access,
                    },
                    BoundaryLifetimeDependency::Stored {
                        argument_index,
                        path,
                        access,
                    } => BoundaryLifetimeDependency::Stored {
                        argument_index,
                        path: review_lifetime_path(module, &path)?,
                        access,
                    },
                });
            }
            let mut results = group
                .results
                .iter()
                .map(|path| review_lifetime_path(module, path))
                .collect::<Result<Vec<_>, _>>()?;
            // Local field and case numbers need not sort like their published names.
            inputs.sort_unstable();
            inputs.dedup();
            results.sort_unstable();
            results.dedup();
            result_lifetimes.push(terminal_psi::DeclaredResultLifetime { inputs, results });
        }
        result_lifetimes.sort_unstable();
        result_lifetimes.dedup();
        // Both the abstract schema signature and a generic check form append
        // the method's rigid value binders after the runtime parameters.
        let (formals, rigid_values) = signature
            .parameters
            .split_at_checked(parameter_types.len())
            .ok_or("public requirement is missing lowered source parameters")?;
        let rigid_count = match machine {
            Some(id) => *self
                .machine_context(id)
                .map(|row| &row.value_parameters)
                .ok_or("public requirement lost its checked value parameter count")?,
            None => self
                .typed
                .state_signature_type_parameters(source)
                .iter()
                .filter(|parameter| parameter.kind.is_const_or_value())
                .count(),
        };
        if rigid_values.len() != rigid_count {
            return Err("public requirement source and lowered parameter counts differ".to_owned());
        }
        if !rigid_values.is_empty() {
            use crate::body::{Qualification, ValueType};
            let binders = self
                .requirement_binders(machine.unwrap_or(context), source)
                .map_err(|_| "public requirement lost its declared value parameters")?;
            if binders.len() != rigid_values.len()
                || binders
                    .iter()
                    .zip(rigid_values)
                    .any(|((_, carrier), formal)| {
                        *formal != ValueType::Scalar(*carrier, Qualification::NONE)
                    })
            {
                return Err(
                    "public requirement changed a rigid value parameter's carrier".to_owned(),
                );
            }
        }
        let mut parameter_qualifications = Vec::new();
        let mut parameter_policies = Vec::new();
        let mut structural_parameter_positions = Vec::new();
        for (position, value) in formals.iter().enumerate() {
            let structural = signature.is_place(position);
            let position = u32::try_from(position)
                .map_err(|_| "public requirement parameter position exceeds u32")?;
            if structural {
                structural_parameter_positions.push(position);
            }
            let qualification = value.qualification();
            if let Some(policy) = qualification.policy {
                let carrier = value
                    .scalar()
                    .ok_or("an arithmetic policy needs a scalar carrier")?;
                parameter_policies.push((position, carrier, Policy::domain(Some(policy))));
            }
            for domain in qualification.domains.members() {
                if structural {
                    // Public structural preconditions carry nominal declarations.
                    // The exact application is in `parameter_types`: closed for
                    // a closed applied requirement, and over the declaration's
                    // own type parameters for an indexed domain such as
                    // `Payload in Tagged<Value>` on a requirement of
                    // `Identity<Value>`.
                    self.typed.domain_definition(domain.declaration).ok_or(
                        "public requirement qualification lost its exact domain declaration",
                    )?;
                }
                parameter_qualifications.push((position, domain));
            }
        }
        Ok(RequirementReviewMetadata {
            parameter_types,
            structural_parameter_positions,
            result_type: source.return_type.is_valid().then_some(result),
            lifetime_parameter_count,
            service_reach,
            synchronous_invocations,
            published_crash_routes: signature.declared_crash_routes().map(<[_]>::to_vec),
            result_lifetimes,
            parameter_qualifications,
            parameter_policies,
            suspends: envelope.suspends,
            blocks: envelope.blocks,
            admitted_same_stack_bytes: source.admitted_same_stack_bytes,
            terminates,
        })
    }
}

impl Program<'_> {
    // Whether the requirement, or the template of its closed application,
    // returns exactly one of its own type parameters and names no lifetime
    // a type argument could share with a place parameter.
    fn template_result_names_no_place(&self, source: &StateSignature) -> bool {
        let template = match self.typed.closed_requirement_application(source.symbol) {
            Some(closed) => match self.typed.trait_machine_signature(closed.template) {
                Some((_, template)) => template,
                None => return false,
            },
            None => source,
        };
        template.lifetime_parameters.is_empty() && self.returns_own_type_parameter(template)
    }

    // Whether the declared result is exactly one of the requirement's type
    // parameters, rather than a type built from it.
    fn returns_own_type_parameter(&self, source: &StateSignature) -> bool {
        let result = source.return_type;
        self.typed.contains_type_reference(result)
            && matches!(
                self.typed.type_reference_table.type_reference(result),
                crate::source_state::types::TypeReferenceNode::Named { symbol, .. }
                    if self.typed.symbols.symbols().nodes().is_valid(*symbol)
                        && self.typed.symbols.get(*symbol).kind
                            == symbols::SymbolKind::TypeParameter
            )
    }
}

// Module-local table positions lose their meaning when this check form is released.
// Keep the declaration names in the paths used for package comparison.
fn review_lifetime_path(
    module: &TerminalModule,
    path: &[terminal_psi::StructuralPathSegment],
) -> Result<Vec<terminal_psi::LifetimeMember>, &'static str> {
    use terminal_psi::{LifetimeMember as M, StructuralPathSegment as S};
    let name = |index| {
        module
            .identities
            .text(index)
            .map(str::to_owned)
            .ok_or("public requirement lifetime path has no member identity")
    };
    path.iter()
        .map(|segment| {
            Ok(match segment {
                S::Field(id) => M::Field(name(*id)?),
                S::Case(id) => {
                    let case = module
                        .types
                        .structural_types
                        .iter()
                        .flat_map(|ty| ty.shape.cases())
                        .find(|case| case.id == *id)
                        .ok_or("public requirement lifetime path has no declared case")?;
                    M::Case(name(case.identity)?)
                }
                S::AllElements => M::AllElements,
                S::Referent => M::Referent,
                S::FixedIndex(index) => M::FixedIndex(*index),
                _ => return Err("public requirement lifetime path is not declaration-relative"),
            })
        })
        .collect()
}
