//! Generic declaration identities use the same ordered binders as checked signatures.
use super::super::{declarations::unavailable, input::PolicySource};
use diagnostics::Diagnostic;
use review_evidence::record::PackageReviewTypeIdentity;
use review_evidence::record::{
    PackagePolicyMachineParameterContract, PackagePolicyTypeParameter,
    PackagePolicyTypeParameterKind, PackageReviewConformanceBound, PackageReviewDataProperties,
};
use source_compiler::representations::source_state::{
    data::{MachineParameterContract, TypeParameterKind},
    machine::GenericConformanceBound,
    name::Identifier,
};
use source_compiler::representations::source_state::{
    type_identity::{
        AppliedTypeIdentityScope, ExactOwnerTypeIdentityRequest, LifetimeParameterIdentity,
        declaration_lifetime_parameters,
    },
    types::TypeReferenceHandle,
};
use symbols::SymbolHandle;

/// Declaration binders keep their two lexical namespaces when a boundary
/// requirement is reviewed as part of its service.
#[derive(Default, Clone)]
pub(in crate::planning::package_review) struct SignatureScope {
    binders: Vec<(SymbolHandle, String)>,
    lifetimes: Vec<(LifetimeParameterIdentity, usize)>,
}

impl SignatureScope {
    fn extend(
        &mut self,
        input: &PolicySource<'_>,
        owner: SymbolHandle,
        name: impl Fn(usize) -> String,
    ) -> Result<(), Vec<Diagnostic>> {
        let program = input.typed();
        for (ordinal, binder) in program
            .declaration_type_parameters(owner)
            .iter()
            .enumerate()
        {
            if !binder.symbol.is_valid()
                || self
                    .binders
                    .iter()
                    .any(|(symbol, _)| *symbol == binder.symbol)
            {
                return Err(unavailable(
                    "a unique static binder in the checked signature",
                ));
            }
            self.binders.push((binder.symbol, name(ordinal)));
        }
        for ordinal in 0..declaration_lifetime_parameters(program, owner)
            .unwrap_or_default()
            .len()
        {
            self.lifetimes.push((
                LifetimeParameterIdentity {
                    declaration: owner,
                    ordinal,
                },
                self.lifetimes.len(),
            ));
        }
        Ok(())
    }

    /// Public type identities number the enclosing trait's binders before its method's.
    pub(in crate::planning::package_review) fn declaration(
        input: &PolicySource<'_>,
        owners: &[SymbolHandle],
    ) -> Result<Self, Vec<Diagnostic>> {
        let mut scope = Self::default();
        for &owner in owners {
            let start = scope.binders.len();
            scope.extend(input, owner, |index| format!("$T{}", start + index))?;
        }
        Ok(scope)
    }

    pub(in crate::planning::package_review) fn service(
        input: &PolicySource<'_>,
        symbol: SymbolHandle,
    ) -> Result<Self, Vec<Diagnostic>> {
        let mut scope = Self::default();
        scope.extend(input, symbol, |index| format!("service-parameter:{index}"))?;
        Ok(scope)
    }

    pub(in crate::planning::package_review) fn method(
        &self,
        input: &PolicySource<'_>,
        symbol: SymbolHandle,
    ) -> Result<Self, Vec<Diagnostic>> {
        let mut scope = self.clone();
        scope.extend(input, symbol, |index| format!("type-parameter:{index}"))?;
        Ok(scope)
    }
}

impl PolicySource<'_> {
    pub(in crate::planning::package_review) fn type_parameters(
        &self,
        owner: SymbolHandle,
    ) -> Result<Vec<PackagePolicyTypeParameter>, Vec<Diagnostic>> {
        let scope = SignatureScope::declaration(self, &[owner])?;
        self.scoped_parameters(owner, &scope)
    }

    pub(in crate::planning::package_review) fn scoped_parameters(
        &self,
        owner: SymbolHandle,
        scope: &SignatureScope,
    ) -> Result<Vec<PackagePolicyTypeParameter>, Vec<Diagnostic>> {
        self.typed()
            .declaration_type_parameters(owner)
            .iter()
            .map(|parameter| {
                let kind = match &parameter.kind {
                    TypeParameterKind::Type => PackagePolicyTypeParameterKind::Type,
                    TypeParameterKind::Implementation => {
                        PackagePolicyTypeParameterKind::Implementation
                    }
                    TypeParameterKind::Const { type_reference } => {
                        PackagePolicyTypeParameterKind::Const(self.scoped_type(
                            owner,
                            *type_reference,
                            scope,
                        )?)
                    }
                    TypeParameterKind::Value { type_reference } => {
                        PackagePolicyTypeParameterKind::Value(self.scoped_type(
                            owner,
                            *type_reference,
                            scope,
                        )?)
                    }
                    TypeParameterKind::Machine {
                        contract: MachineParameterContract::RequirementIdentity,
                    } => PackagePolicyTypeParameterKind::Machine(
                        PackagePolicyMachineParameterContract::RequirementIdentity,
                    ),
                    TypeParameterKind::Machine {
                        contract: MachineParameterContract::Structural(nested),
                    } => PackagePolicyTypeParameterKind::Machine(
                        self.structural_machine_parameter_contract(nested)?,
                    ),
                    TypeParameterKind::Machine {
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
                            .map(|argument| self.scoped_type(owner, *argument, scope))
                            .collect::<Result<Vec<_>, _>>()?;
                        PackagePolicyTypeParameterKind::Machine(
                            PackagePolicyMachineParameterContract::Nominal {
                                trait_identity,
                                requirement_identity,
                                trait_arguments,
                            },
                        )
                    }
                    TypeParameterKind::Proof { .. } | TypeParameterKind::Proposition { .. } => {
                        return Err(unavailable(
                            "a higher-order generic parameter's complete contract",
                        ));
                    }
                };
                Ok(PackagePolicyTypeParameter {
                    kind,
                    bounds: PackageReviewDataProperties {
                        multiplicity: parameter.bounds.multiplicity,
                    },
                })
            })
            .collect()
    }

    pub(in crate::planning::package_review) fn structural_machine_parameter_contract(
        &self,
        nested: &source_compiler::representations::source_state::signature::StateSignature,
    ) -> Result<PackagePolicyMachineParameterContract, Vec<Diagnostic>> {
        let source = self.typed();
        let closed_reach = nested.contract_axes.reaches.is_closed();
        if !nested.type_parameters.is_empty()
            || !nested.conformance_bounds.is_empty()
            || !nested.native_callback_parameters.is_empty()
            || (!closed_reach
                && (nested.service_reach_is_installation_bound
                    || !source
                        .service_reach_rows
                        .services(nested.service_reach_row)
                        .is_empty()))
        {
            return Err(unavailable(
                "the requirement's complete static parameter contract",
            ));
        }
        let termination = match &nested.termination_guarantee {
            source_declarations::TerminationGuarantee::NoGuarantee => {
                review_evidence::record::PackagePolicyTermination::NoGuarantee
            }
            source_declarations::TerminationGuarantee::Terminates { premises }
                if premises.is_empty() =>
            {
                review_evidence::record::PackagePolicyTermination::Terminates {
                    premises: Vec::new(),
                }
            }
            _ => {
                return Err(unavailable(
                    "the requirement's complete static parameter contract",
                ));
            }
        };
        let lifetime_owner = source.lifetime_declaration_owner(nested.symbol);
        let lifetimes: Vec<(LifetimeParameterIdentity, usize)> =
            (0..nested.lifetime_parameters.len())
                .map(|ordinal| {
                    (
                        LifetimeParameterIdentity {
                            declaration: lifetime_owner,
                            ordinal,
                        },
                        ordinal,
                    )
                })
                .collect();
        let nested_type_identity =
            |reference: TypeReferenceHandle| -> Result<PackageReviewTypeIdentity, Vec<Diagnostic>> {
                if lifetimes.is_empty() {
                    return self.type_identity_for_private_contract(nested.symbol, reference);
                }
                self.require_type_dependencies(
                nested.symbol,
                reference,
                review_evidence::record::PackageReviewSemanticDependencyExposure::PrivateImplementation,
            )?;
                let canonical = source
                    .exact_owner_type_identity(ExactOwnerTypeIdentityRequest {
                        type_reference: reference,
                        lifetime_scope: Some((nested.symbol, lifetimes.as_slice())),
                        binders: &[],
                        substitutions: &[],
                        exact_toolchain_sources: self.sources().exact_toolchain_sources(),
                    })
                    .and_then(|identity| source.type_identity_text(identity))
                    .filter(|identity| !identity.is_empty())
                    .ok_or_else(|| {
                        unavailable("a callback parameter type in its lifetime scope")
                    })?;
                Ok(PackageReviewTypeIdentity { canonical })
            };
        let nested_parameters = source
            .state_signature_parameters(nested)
            .iter()
            .map(|parameter| {
                Ok(review_evidence::record::PackageReviewSignatureParameter {
                    name: parameter.name.as_str().to_owned(),
                    type_identity: nested_type_identity(parameter.type_reference)?,
                    is_const: parameter.is_const,
                    is_mutable: parameter.is_mutable,
                })
            })
            .collect::<Result<Vec<_>, Vec<Diagnostic>>>()?;
        let nested_return_type = nested
            .return_type
            .is_valid()
            .then(|| nested_type_identity(nested.return_type))
            .transpose()?;
        let nested_scope = crate::planning::package_review::contracts::ContractScope {
            owner: nested.symbol,
            subject: None,
            statics: source.state_signature_type_parameters(nested),
            parameters: source.state_signature_parameters(nested).into(),
            result: None,
        };
        let nested_contracts = self.signature_contracts(
            source.state_signature_contracts(nested).iter(),
            nested_scope,
            nested.return_type,
        )?;
        let nested_published_crash = nested
            .contract_axes
            .crashes
            .is_closed()
            .then(|| {
                self.signature_crash_routes(
                    source.state_signature_contracts(nested).iter(),
                    nested_scope,
                )
            })
            .transpose()?;
        let nested_service_reach = closed_reach
            .then(|| self.signature_service_reach(nested, None))
            .transpose()?;
        Ok(PackagePolicyMachineParameterContract::Structural(
            review_evidence::record::PackagePolicyMachineParameterSignature {
                lifetime_parameter_count: nested.lifetime_parameters.len(),
                type_parameters: Vec::new(),
                conformance_bounds: Vec::new(),
                parameters: nested_parameters,
                return_type: nested_return_type,
                contracts: nested_contracts,
                published_crash: nested_published_crash,
                service_reach: nested_service_reach,
                service_reach_is_installation_bound: nested.service_reach_is_installation_bound,
                synchronous_invocations: self.signature_invocations(nested, None)?,
                suspends: nested.suspends,
                blocks: nested.blocks,
                termination,
            },
        ))
    }

    pub(in crate::planning::package_review) fn conformance_bounds(
        &self,
        owner: SymbolHandle,
        lifetimes: &[Identifier],
        bounds: &[GenericConformanceBound],
    ) -> Result<Vec<PackageReviewConformanceBound>, Vec<Diagnostic>> {
        let parameters = self.typed().declaration_type_parameters(owner);
        let mut rows = Vec::new();
        for bound in bounds {
            let ordinal = parameters
                .iter()
                .position(|p| p.symbol == bound.binder)
                .and_then(|ordinal| u32::try_from(ordinal).ok())
                .ok_or_else(|| unavailable("a conformance bound's binder ordinal"))?;
            let lifetime_arguments = bound
                .lifetime_arguments
                .iter()
                .map(|name| {
                    lifetimes
                        .iter()
                        .position(|p| p.as_str() == name.as_str())
                        .and_then(|i| u32::try_from(i).ok())
                        .ok_or_else(|| unavailable("a conformance bound's declared lifetime"))
                })
                .collect::<Result<_, _>>()?;
            rows.push(PackageReviewConformanceBound {
                binder_ordinal: ordinal,
                trait_identity: self.nominal(bound.trait_symbol)?,
                trait_lifetime_arguments: lifetime_arguments,
                arguments: bound
                    .arguments
                    .iter()
                    .map(|reference| self.declared_type(owner, *reference))
                    .collect::<Result<_, _>>()?,
            });
        }
        rows.sort();
        Ok(rows)
    }

    pub(in crate::planning::package_review) fn declared_type(
        &self,
        owner: SymbolHandle,
        reference: TypeReferenceHandle,
    ) -> Result<PackageReviewTypeIdentity, Vec<Diagnostic>> {
        self.declared_type_with_exposure(
            owner,
            reference,
            review_evidence::record::PackageReviewSemanticDependencyExposure::PublicInterface,
        )
    }

    pub(in crate::planning::package_review) fn declared_type_with_exposure(
        &self,
        owner: SymbolHandle,
        reference: TypeReferenceHandle,
        exposure: review_evidence::record::PackageReviewSemanticDependencyExposure,
    ) -> Result<PackageReviewTypeIdentity, Vec<Diagnostic>> {
        let scope = SignatureScope::declaration(self, &[owner])?;
        self.applied_scoped_type_with_exposure(owner, reference, &scope, &[], exposure)
    }

    pub(in crate::planning::package_review) fn scoped_type(
        &self,
        owner: SymbolHandle,
        reference: TypeReferenceHandle,
        scope: &SignatureScope,
    ) -> Result<PackageReviewTypeIdentity, Vec<Diagnostic>> {
        self.applied_scoped_type(owner, reference, scope, &[])
    }

    pub(in crate::planning::package_review) fn applied_scoped_type(
        &self,
        owner: SymbolHandle,
        reference: TypeReferenceHandle,
        scope: &SignatureScope,
        applications: &[AppliedTypeIdentityScope<'_>],
    ) -> Result<PackageReviewTypeIdentity, Vec<Diagnostic>> {
        self.applied_scoped_type_with_exposure(
            owner,
            reference,
            scope,
            applications,
            review_evidence::record::PackageReviewSemanticDependencyExposure::PublicInterface,
        )
    }

    fn applied_scoped_type_with_exposure(
        &self,
        owner: SymbolHandle,
        reference: TypeReferenceHandle,
        scope: &SignatureScope,
        applications: &[AppliedTypeIdentityScope<'_>],
        exposure: review_evidence::record::PackageReviewSemanticDependencyExposure,
    ) -> Result<PackageReviewTypeIdentity, Vec<Diagnostic>> {
        let program = self.typed();
        self.require_type_dependencies(owner, reference, exposure)?;
        let request = ExactOwnerTypeIdentityRequest {
            type_reference: reference,
            lifetime_scope: Some((owner, &scope.lifetimes)),
            binders: &scope.binders,
            substitutions: &[],
            exact_toolchain_sources: self.sources().exact_toolchain_sources(),
        };
        let canonical = program
            .exact_applied_owner_type_identity(request, applications)
            .and_then(|identity| program.type_identity_text(identity))
            .ok_or_else(|| unavailable("a signature type in its generic declaration"))?;
        Ok(PackageReviewTypeIdentity { canonical })
    }
}
