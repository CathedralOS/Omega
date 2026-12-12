//! Validate checked provider methods and boundary requirement contracts,
//! parameters, reference outputs, and crash routes.

use super::AcceptedDeclarations;
use super::crash_and_callables::{
    BoundaryCallable, boundary_callable, check_requirement_result_lifetimes, service_method_policy,
};
use crate::planning::package_review::declarations::unavailable;
use crate::planning::package_review::input::PolicySource;
use crate::planning::package_review::services::reviewed_services;
use build_providers::plans::{ServiceMethod, ServiceSchema};
use diagnostics::Diagnostic;
use review_evidence::record::{
    PackagePolicyCallable, PackagePolicyServiceAuthority, PackagePolicyServiceMethod,
    PackagePolicyServiceSignature, PackagePolicyTermination, PackageReviewNominalIdentity,
    PackageReviewSignatureParameter,
};
use source_compiler::representations::source_state::signature::StateSignature;
use terminal_psi::{BoundaryDeclarationRole, BoundaryMachineDeclaration, CheckedBoundaryExecution};

impl PolicySource<'_> {
    #[allow(clippy::too_many_arguments)]
    pub(in crate::planning::package_review) fn checked_method(
        &self,
        signature: &StateSignature,
        boundary: &BoundaryMachineDeclaration,
        method: &ServiceMethod,
        schema: &ServiceSchema,
        requirement: PackageReviewNominalIdentity,
        requirement_owner: PackageReviewNominalIdentity,
        expected_service: Option<&review_evidence::record::PackageReviewServiceIdentity>,
        declarations: &AcceptedDeclarations<'_>,
        shared_by_instances: bool,
    ) -> Result<(PackagePolicyServiceMethod, PackagePolicyCallable), Vec<Diagnostic>> {
        let owner = boundary
            .owning_service
            .ok_or_else(|| unavailable("the selected requirement's owning service"))?;
        let published_owner = &declarations.service(owner)?.identity;
        let mut declaring_receivers = schema.declaration.declaring_receivers(method);
        let declaring = declaring_receivers.next();
        let exact_receiver = match (&published_owner.application, declaring) {
            (Some(term), Some(receiver)) => {
                schema.identity_text(receiver.application) == term.canonical
            }
            (None, Some(receiver)) => {
                receiver.argument_identities.is_empty()
                    && receiver.lifetime_argument_identities.is_empty()
            }
            (None, None) => schema.declaration.receiver_applications.is_empty(),
            _ => false,
        };
        let owner_matches = match expected_service {
            Some(expected) => published_owner == expected,
            None => published_owner.declaration == requirement_owner,
        };
        if !owner_matches || !exact_receiver || declaring_receivers.next().is_some() {
            return Err(unavailable(
                "the selected requirement's exact owning service",
            ));
        }

        if !method_scalar_contract_matches(method, signature, boundary) {
            return Err(unavailable(
                "the selected requirement's complete exported contract",
            ));
        }

        let reach = &boundary.published_service_ceiling;
        let authority = reviewed_services(declarations.services, reach)?;
        let mut surface_reach = reach
            .iter()
            .map(|service| declarations.surface_service_name(*service))
            .collect::<Result<Vec<_>, _>>()?;
        if surface_reach.len() > 1 && !surface_reach.is_sorted() {
            surface_reach.sort_unstable();
        }
        // A generic method's schema names its reach over the method's own
        // parameters. The checked instance reaches that row at its arguments.
        let ceiling_matches = match source_compiler::representations::source_state::service_declarations::projection::closed_requirement_service_reach_names(
            self.typed(),
            signature.symbol,
        ) {
            Some(names) => {
                let (declared, applied) = names.map_err(unavailable)?;
                declared == method.service_reach && applied == surface_reach
            }
            None => surface_reach == method.service_reach,
        };
        if !ceiling_matches {
            return Err(unavailable(
                "the selected requirement's complete exported contract",
            ));
        }

        let invocation_contract = declarations
            .accepted
            .module()
            .execution
            .callables
            .boundary_envelope(boundary.id)
            .ok_or_else(|| unavailable("the selected requirement's invocation contract"))?;
        let mut invocations = invocation_contract
            .invocations
            .iter()
            .map(|entry| {
                entry.try_map_service(|service| declarations.surface_service_name(*service))
            })
            .collect::<Result<Vec<_>, _>>()?;
        if invocations.len() > 1 && !invocations.is_sorted() {
            invocations.sort_unstable();
        }
        if invocations != method.synchronous_invocations {
            return Err(unavailable(
                "the selected requirement's complete exported contract",
            ));
        }
        let closed_application = self
            .typed()
            .closed_requirement_application(signature.symbol);
        let declared_signature = if let Some(application) = closed_application {
            self.typed()
                .trait_machine_signature(application.template)
                .map(|(_, signature)| signature)
                .ok_or_else(|| unavailable("the closed requirement's original signature"))?
        } else {
            signature
        };
        let callable = self.checked_requirement(
            declared_signature,
            signature,
            boundary,
            requirement.clone(),
            declarations,
        )?;
        // Static arguments can change the formal types while each call still
        // introduces its own loans. Render the whole applied signature in one
        // scope so an elided input and a result can refer to the same binder.
        let (parameters, result, lifetime_count) = if let Some(application) = closed_application {
            let scope = application
                .trait_scope
                .scope(self.typed())
                .ok_or_else(|| unavailable("the selected requirement's exact receiver"))?;
            let (types, result, elided) = self
                .typed()
                .exact_requirement_definition_types(
                    &scope,
                    signature,
                    self.sources().exact_toolchain_sources(),
                )
                .ok_or_else(|| unavailable("the selected requirement's exact signature"))?;
            let count = signature
                .lifetime_parameters
                .len()
                .checked_add(elided)
                .ok_or_else(|| unavailable("a portable requirement lifetime count"))?;
            let module = declarations.accepted.module();
            let groups = terminal_semantics::references::boundary_result_lifetimes(
                &module.types.structural_types,
                boundary,
            )
            .map_err(unavailable)?;
            let private_owner = self
                .typed()
                .trait_machine_signature(declared_signature.symbol)
                .and_then(|(owner, _)| {
                    (!owner.is_public)
                        .then(|| self.typed().symbols.symbol_package_identity(owner.symbol))
                        .flatten()
                });
            check_requirement_result_lifetimes(
                declarations.accepted,
                signature,
                boundary,
                groups,
                count,
                &types,
                signature.return_type.is_valid().then_some(result.as_str()),
                private_owner,
            )?;
            // Several checked instances of one generic method publish one
            // method. Each instance is checked above on its own closed types;
            // the method they share is the declared signature in the same
            // applied trait scope, with the method's own parameters left open.
            let (published, types, result) = if shared_by_instances
                || self.typed().state_signature_parameters(signature).len()
                    != self
                        .typed()
                        .state_signature_parameters(declared_signature)
                        .len()
            {
                let (types, result, _) = self
                    .typed()
                    .exact_requirement_definition_types(
                        &scope,
                        declared_signature,
                        self.sources().exact_toolchain_sources(),
                    )
                    .ok_or_else(|| unavailable("the selected requirement's exact signature"))?;
                (declared_signature, types, result)
            } else {
                (signature, types, result)
            };
            let parameters = self.scoped_requirement_parameters(
                published, &types,
                review_evidence::record::PackageReviewSemanticDependencyExposure::PrivateImplementation,
            )?;
            let result = published.return_type.is_valid().then_some(
                review_evidence::record::PackageReviewTypeIdentity { canonical: result },
            );
            (parameters, result, count)
        } else {
            (
                callable.parameters.clone(),
                callable.return_type.clone(),
                callable.lifetime_parameter_count,
            )
        };
        let invocation_authority = callable
            .declared_synchronous_invocations
            .clone()
            .ok_or_else(|| unavailable("the selected requirement's synchronous entry limit"))?;
        let arguments = |receiver: Option<&service_surface::ServiceReceiverApplication>| {
            receiver
                .into_iter()
                .flat_map(|receiver| &receiver.argument_identities)
                .map(
                    |identity| review_evidence::record::PackageReviewTypeIdentity {
                        canonical: schema.identity_text(*identity).to_owned(),
                    },
                )
                .collect()
        };
        let selected = service_method_policy(
            method,
            schema,
            requirement,
            requirement_owner.clone(),
            PackagePolicyServiceSignature {
                schema_arguments: arguments(schema.declaration.receiver_applications.first()),
                requirement_arguments: arguments(declaring),
                schema_lifetime_parameter_count: 0,
                schema_lifetime_arguments: Vec::new(),
                application_lifetime_parameter_count: 0,
                requirement_lifetime_arguments: Vec::new(),
                requirement_lifetime_parameter_count: u32::try_from(lifetime_count)
                    .map_err(|_| unavailable("a portable requirement lifetime count"))?,
                static_parameters: callable.type_parameters.clone(),
                parameters,
                result,
            },
            PackagePolicyServiceAuthority {
                service_reach: authority,
                synchronous_invocations: invocation_authority,
                progress_premises: Vec::new(),
            },
        );
        Ok((selected, callable))
    }

    fn requirement_parameters(
        &self,
        signature: &StateSignature,
    ) -> Result<Vec<PackageReviewSignatureParameter>, Vec<Diagnostic>> {
        self.typed()
            .state_signature_parameters(signature)
            .iter()
            .map(|parameter| {
                Ok(PackageReviewSignatureParameter {
                    name: parameter.name.as_str().to_owned(),
                    type_identity: self.type_identity_for_private_contract(
                        signature.symbol,
                        parameter.type_reference,
                    )?,
                    is_const: parameter.is_const,
                    is_mutable: parameter.is_mutable,
                })
            })
            .collect()
    }

    pub(super) fn checked_requirement(
        &self,
        signature: &StateSignature,
        applied_signature: &StateSignature,
        boundary: &BoundaryMachineDeclaration,
        requirement: PackageReviewNominalIdentity,
        declarations: &AcceptedDeclarations<'_>,
    ) -> Result<PackagePolicyCallable, Vec<Diagnostic>> {
        let source = self.typed();
        let declaration = boundary
            .declaration
            .as_ref()
            .ok_or_else(|| unavailable("the exact checked boundary declaration"))?;
        // An external completion retains its source result type for review,
        // but cannot deliver storage to the caller.
        let completes_normally =
            boundary.completion == semantic_vocabulary::BoundaryCompletion::NormalReturn;
        let contracts = self.signature_contracts(
            source.state_signature_contracts(signature).iter(),
            crate::planning::package_review::contracts::ContractScope {
                owner: signature.symbol,
                subject: None,
                statics: source.state_signature_type_parameters(signature),
                parameters: source.state_signature_parameters(signature).into(),
                result: None,
            },
            signature.return_type,
        )?;
        let (owner, _) = source
            .trait_machine_signature(signature.symbol)
            .ok_or_else(|| unavailable("the boundary requirement's original source"))?;
        let private_owner = if owner.is_public {
            None
        } else {
            source.symbols.symbol_package_identity(owner.symbol)
        };
        if !declaration.method_arguments.is_empty() {
            let abi = direct_boundary_bindings::DirectBoundaryLeaf::declared_calling_abi(
                declarations.accepted.module(),
                boundary.id,
            )
            .map_err(|reason| unavailable(&reason))?;
            let module = declarations.accepted.module();
            if module.identities.text(abi.requirement_identity)
                != Some(
                    source
                        .trait_requirement_callable_identity_text(owner, signature)
                        .as_str(),
                )
            {
                return Err(unavailable(
                    "the boundary requirement's exact original calling method",
                ));
            }
        }
        let authored_routes = source.state_signature_contracts(signature).iter().any(|clause| {
            matches!(clause.kind, source_compiler::representations::source_state::signature::SignatureContractKind::Crashes { .. })
        });
        let review_signature = if source
            .closed_requirement_application(applied_signature.symbol)
            .is_some()
        {
            applied_signature
        } else {
            signature
        };
        declarations.validate_parameter_domains(
            review_signature,
            &requirement,
            boundary,
            &contracts,
            private_owner,
        )?;
        declarations.validate_boundary_predicates(signature, &requirement, boundary)?;
        let mut fields = Vec::new();
        macro_rules! unretained {
            ($field:expr, $when:expr) => {
                if $when {
                    fields.push(stringify!($field));
                }
            };
            ($field:expr) => {
                unretained!($field, !$field.is_empty());
            };
        }
        unretained!(signature.conformance_bounds);
        unretained!(signature.is_default, signature.is_default);
        unretained!(
            signature.contract_axes,
            signature.contract_axes.declares_no_crash_route() == authored_routes
        );
        unretained!(
            boundary.crash_routes,
            signature.contract_axes.declares_no_crash_route() != boundary.crash_routes.is_empty()
        );
        unretained!(
            boundary.role,
            boundary.role != BoundaryDeclarationRole::Callable
        );
        unretained!(
            declaration.execution,
            declaration.execution != CheckedBoundaryExecution::Provider
        );
        let mut structural_positions: Option<Vec<usize>> = None;
        let source_parameters = source.state_signature_parameters(review_signature);
        for parameter in &boundary.structural_parameters {
            let parameter_multiplicity_ok =
                matches!(
                    parameter.multiplicity,
                    terminal_psi::nonlinear_multiplicity_pair_pattern!()
                ) || (parameter.access == terminal_psi::StructuralAccess::Owned && {
                    let positions = structural_positions.get_or_insert_with(|| {
                        boundary
                            .parameter_positions(terminal_psi::BoundaryParameterKind::Structural)
                            .collect()
                    });
                    positions
                        .get(parameter.position as usize)
                        .and_then(|&position| source_parameters.get(position))
                        .is_some_and(|declared| {
                            super::structural_data::multiplicity_retained(
                                declarations.accepted,
                                parameter.structural_type,
                                parameter.multiplicity,
                                declared.type_reference,
                                private_owner,
                            )
                        })
                });
            unretained!(parameter.multiplicity, !parameter_multiplicity_ok);
            unretained!(parameter.additional_input_qualifications);
        }
        unretained!(boundary.normal_qualifications);
        unretained!(
            boundary.reference_outputs,
            !boundary.reference_outputs.is_empty()
                && !super::reference_outputs::retained(
                    declarations.accepted,
                    applied_signature,
                    boundary,
                    private_owner,
                )
        );
        unretained!(boundary.program_local_root_introductions);
        let content_guarantees_retained = boundary.content_guarantees.is_empty()
            || (boundary.content_guarantees.iter().all(|guarantee| {
                matches!(
                    guarantee,
                    terminal_psi::BoundaryContentGuarantee::Conservation(_)
                )
            }) && {
                use review_evidence::record::{
                    PackageReviewContractCallTarget, PackageReviewContractExpression,
                    PackageReviewContractFact, PackageReviewContractKind,
                };
                let reviewed_identities = contracts
                    .iter()
                    .filter(|clause| {
                        clause.kind == PackageReviewContractKind::Ensures
                            && matches!(
                                &clause.fact,
                                PackageReviewContractFact::Expression(
                                    PackageReviewContractExpression::Call {
                                        target: PackageReviewContractCallTarget::ProofView { name },
                                        static_arguments,
                                        arguments,
                                        ..
                                    }
                                ) if name == "Identity"
                                    && static_arguments.len() == 1
                                    && arguments.len() == 2
                            )
                    })
                    .count();
                reviewed_identities == boundary.content_guarantees.len()
            });
        unretained!(boundary.content_guarantees, !content_guarantees_retained);
        unretained!(boundary.result_reference_regions);
        if let terminal_psi::BoundaryMachineResult::Structural(result) = &boundary.result {
            unretained!(
                result.multiplicity,
                completes_normally
                    && !super::structural_data::result_multiplicity_retained(
                        declarations.accepted,
                        result,
                        review_signature.return_type,
                        private_owner,
                    )
            );
            let result_domains_ok = if completes_normally {
                super::structural_data::result_domains_retained(
                    declarations.accepted,
                    result,
                    review_signature.return_type,
                    private_owner,
                )
            } else {
                result.qualifications.is_empty()
            };
            unretained!(result.qualifications, !result_domains_ok);
            let fields_retained = if completes_normally {
                super::structural_data::field_domains_retained(
                    declarations.accepted,
                    result.structural_type,
                    &result.projected_qualifications,
                    review_signature.return_type,
                    private_owner,
                )
            } else {
                result.projected_qualifications.is_empty()
            };
            unretained!(result.projected_qualifications, !fields_retained);
        }
        if !fields.is_empty() {
            if fields.len() > 1 && !fields.windows(2).all(|pair| pair[0] < pair[1]) {
                if !fields.is_sorted() {
                    fields.sort_unstable();
                }
                fields.dedup();
            }
            return Err(unavailable(format!(
                "{} on boundary requirement `{}`",
                fields.join(", "),
                requirement.path()
            )));
        }
        let groups = terminal_semantics::references::boundary_result_lifetimes(
            &declarations.accepted.module().types.structural_types,
            boundary,
        )
        .map_err(unavailable)?;
        let metadata = declarations
            .accepted
            .requirement_review(review_signature.symbol);
        let scoped = !groups.is_empty()
            || !boundary.reference_outputs.is_empty()
            || !signature.lifetime_parameters.is_empty()
            || metadata
                .as_ref()
                .is_ok_and(|row| row.lifetime_parameter_count != 0);
        let (parameters, return_type, lifetime_parameter_count) = if scoped {
            let metadata = metadata.map_err(unavailable)?;
            check_requirement_result_lifetimes(
                declarations.accepted,
                review_signature,
                boundary,
                groups,
                metadata.lifetime_parameter_count,
                &metadata.parameter_types,
                metadata.result_type.as_deref(),
                private_owner,
            )?;
            let parameters = self.scoped_requirement_parameters(
                    signature, &metadata.parameter_types,
                    review_evidence::record::PackageReviewSemanticDependencyExposure::PrivateImplementation,
                )?;
            let result = metadata.result_type.as_ref().map(|canonical| {
                review_evidence::record::PackageReviewTypeIdentity {
                    canonical: canonical.clone(),
                }
            });
            (parameters, result, metadata.lifetime_parameter_count)
        } else {
            let parameters = self.requirement_parameters(signature)?;
            let return_type = signature
                .return_type
                .is_valid()
                .then(|| {
                    self.type_identity_for_private_contract(signature.symbol, signature.return_type)
                })
                .transpose()?;
            (parameters, return_type, 0)
        };
        let type_parameters = source
            .state_signature_type_parameters(signature)
            .iter()
            .map(|parameter| {
                use review_evidence::record::PackagePolicyTypeParameterKind as Kind;
                use source_compiler::representations::source_state::data::{
                    MachineParameterContract, TypeParameterKind as Source,
                };
                let kind = match &parameter.kind {
                    Source::Type => Kind::Type,
                    Source::Const { type_reference } => Kind::Const(
                        self.type_identity_for_private_contract(signature.symbol, *type_reference)?,
                    ),
                    Source::Value { type_reference } => Kind::Value(
                        self.type_identity_for_private_contract(signature.symbol, *type_reference)?,
                    ),
                    Source::Machine {
                        contract: MachineParameterContract::Structural(nested),
                    } => Kind::Machine(self.structural_machine_parameter_contract(nested)?),
                    Source::Machine {
                        contract:
                            MachineParameterContract::Nominal {
                                trait_definition,
                                requirement,
                                trait_arguments,
                                ..
                            },
                    } => {
                        let trait_identity = self.nominal(*trait_definition)?;
                        let requirement_identity = self.nominal(*requirement)?;
                        let trait_arguments = trait_arguments
                            .iter()
                            .map(|argument| {
                                self.type_identity_for_private_contract(signature.symbol, *argument)
                            })
                            .collect::<Result<Vec<_>, _>>()?;
                        Kind::Machine(
                            review_evidence::record::PackagePolicyMachineParameterContract::Nominal {
                                trait_identity,
                                requirement_identity,
                                trait_arguments,
                            },
                        )
                    }
                    _ => {
                        return Err(unavailable(
                            "the requirement's complete static parameter contract",
                        ));
                    }
                };
                Ok(review_evidence::record::PackagePolicyTypeParameter {
                    kind,
                    bounds: review_evidence::record::PackageReviewDataProperties {
                        multiplicity: parameter.bounds.multiplicity,
                    },
                })
            })
            .collect::<Result<Vec<_>, Vec<Diagnostic>>>()?;
        let termination = if boundary.unconditional_termination {
            PackagePolicyTermination::Terminates {
                premises: Vec::new(),
            }
        } else {
            PackagePolicyTermination::NoGuarantee
        };
        if !declarations.has_authored_reach(signature.symbol) {
            return Err(unavailable(
                "the boundary requirement's declared service limit",
            ));
        }
        let declared_reach =
            reviewed_services(declarations.services, &boundary.published_service_ceiling)?;
        let synchronous_invocations =
            crate::planning::package_review::callables::reviewed_invocations(
                declarations.services,
                declarations
                    .accepted
                    .module()
                    .execution
                    .callables
                    .boundary_envelope(boundary.id)
                    .ok_or_else(|| unavailable("the boundary requirement's invocation contract"))?,
            )?;
        let published_crash =
            crate::planning::package_review::callables::published_source_crash_routes(
                &boundary.crash_routes,
                || {
                    self.signature_crash_routes(
                        source.state_signature_contracts(signature).iter(),
                        crate::planning::package_review::contracts::ContractScope {
                            owner: signature.symbol,
                            subject: None,
                            statics: source.state_signature_type_parameters(signature),
                            parameters: source.state_signature_parameters(signature).into(),
                            result: None,
                        },
                    )
                },
            )?;
        let native_callback_parameters = signature
            .native_callback_parameters
            .iter()
            .map(
                |callback| review_evidence::record::PackageReviewNativeCallbackParameter {
                    name: callback.name.as_str().to_owned(),
                    binder: callback.binder.as_str().to_owned(),
                    native_ordinal: callback.native_ordinal,
                },
            )
            .collect();
        Ok(boundary_callable(BoundaryCallable {
            identity: requirement,
            spelling: signature.spelling,
            lifetime_parameter_count,
            type_parameters,
            conformance_bounds: Vec::new(),
            parameters,
            native_callback_parameters,
            return_type,
            contracts,
            reach: declared_reach,
            installation: signature.service_reach_is_installation_bound,
            synchronous_invocations,
            may_suspend: declaration.source.published_may_suspend,
            may_block: declaration.source.published_may_block,
            termination,
            published_crash,
        }))
    }
}

fn method_scalar_contract_matches(
    method: &ServiceMethod,
    signature: &StateSignature,
    boundary: &BoundaryMachineDeclaration,
) -> bool {
    method.completion == boundary.completion
        && method.admitted_same_stack_bytes == signature.admitted_same_stack_bytes
        && method.terminates_guarantee == boundary.unconditional_termination
        && method.termination_premises.is_empty()
        && boundary.declaration.as_ref().is_some_and(|declaration| {
            method.may_suspend == declaration.source.published_may_suspend
                && method.may_block == declaration.source.published_may_block
        })
}
