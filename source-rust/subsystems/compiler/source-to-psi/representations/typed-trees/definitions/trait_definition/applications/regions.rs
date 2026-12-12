use super::AppliedTraitScope;
use crate::source_state::TypedTrees;
use crate::source_state::data::{MachineParameterContract, TypeParameterKind};
use crate::source_state::name::Identifier;
use crate::source_state::static_applications::StaticMachineApplicationHandle;
use crate::source_state::type_identity::lifetime_parameter_identity;
use crate::source_state::type_identity::{
    AppliedTypeIdentityScope, IndexIdentityArgument, NormalizedTypeIdentity,
    applied_index_identity, applied_lifetime_identity, applied_type_identity,
    local_trait_application_identity,
};
use symbols::SymbolHandle;

impl TypedTrees {
    /// A selected trait requirement has a declaration, but no executable
    /// machine or entry state. A concrete machine and its entry select the
    /// same callable index even when the argument only describes it.
    pub(crate) fn trait_argument_uses_index_value(
        &self,
        kind: &TypeParameterKind,
        reference: crate::source_state::types::TypeReferenceHandle,
    ) -> bool {
        match kind {
            TypeParameterKind::Machine {
                contract: MachineParameterContract::RequirementIdentity,
            } => !self
                .static_operand_from_type_reference(reference)
                .is_ok_and(|operand| self.trait_machine_signature(operand.symbol).is_some()),
            TypeParameterKind::Machine { .. } => true,
            // An implementation argument that is a closed named
            // implementation or a forwarded const record binder is one
            // const record value, so it takes the same identity as the
            // const operand a call site supplies for it.
            TypeParameterKind::Implementation => {
                // A lifetime-generic implementation applied to lifetimes only,
                // such as `StandardWriteFirst<'value>`, is still one record.
                if let crate::source_state::types::TypeReferenceNode::Generic {
                    base_symbol,
                    arguments,
                    ..
                } = self.type_reference_node(reference)
                {
                    return base_symbol.is_valid()
                        && arguments.is_empty()
                        && self
                            .conformance_by_symbol(*base_symbol)
                            .is_some_and(|record| {
                                self.conformance_type_parameters(record).is_empty()
                            });
                }
                let crate::source_state::types::TypeReferenceNode::Named { symbol, .. } =
                    self.type_reference_node(reference)
                else {
                    return false;
                };
                symbol.is_valid()
                    && (self.conformance_by_symbol(*symbol).is_some_and(|record| {
                        record.lifetime_parameters.is_empty()
                            && self.conformance_type_parameters(record).is_empty()
                    }) || self
                        .data_type_parameter_by_symbol(*symbol)
                        .is_some_and(|binder| {
                            matches!(binder.kind, TypeParameterKind::Const { .. })
                        }))
            }
            _ => kind.is_const_or_value(),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct AppliedDeclarationRegionScope {
    pub(crate) declaration: SymbolHandle,
    pub(crate) argument_owner: SymbolHandle,
    pub(crate) product_head: StaticMachineApplicationHandle,
    pub(crate) lifetimes: Vec<(String, String)>,
}

impl AppliedDeclarationRegionScope {
    pub(crate) fn new(
        declaration: SymbolHandle,
        argument_owner: SymbolHandle,
        parameters: &[Identifier],
        arguments: &[Identifier],
    ) -> Self {
        let lifetimes = if parameters.is_empty() || arguments.is_empty() {
            Vec::new()
        } else {
            let mut pairs = Vec::with_capacity(parameters.len().min(arguments.len()));
            for (parameter, argument) in parameters.iter().zip(arguments) {
                pairs.push((parameter.as_str().to_owned(), argument.as_str().to_owned()));
            }
            pairs
        };
        Self {
            declaration,
            argument_owner,
            product_head: Default::default(),
            lifetimes,
        }
    }
}

impl AppliedTraitScope<'_> {
    pub fn under_invocation(
        mut self,
        program: &TypedTrees,
        declaration: SymbolHandle,
        argument_owner: SymbolHandle,
        arguments: &[(
            SymbolHandle,
            crate::source_state::types::TypeReferenceHandle,
        )],
        bindings: &[crate::source_state::static_applications::StaticMachineLifetimeBinding],
    ) -> Option<Self> {
        let enclosing = program.enclosing_invocation_frames(argument_owner).ok()?;
        let region = invocation_region_scope(program, declaration, argument_owner, bindings)?;
        self.argument_owner = argument_owner;
        if !arguments.is_empty() {
            self.substitutions.splice(0..0, arguments.iter().copied());
            for start in &mut self.substitution_scope_starts {
                *start += arguments.len();
            }
        }
        self.substitution_scope_starts.insert(0, 0);
        self.region_scopes.insert(0, region);
        let mut frame_arguments = Vec::new();
        for frame in enclosing {
            // Untyped bindings remain unresolved. They cannot close a
            // demanded trait operand, but unrelated traits still form.
            frame_arguments.clear();
            for binding in frame.bindings {
                use crate::source_state::static_applications::StaticMachineBindingValue;
                let reference = match &binding.value {
                    StaticMachineBindingValue::Type(reference)
                    | StaticMachineBindingValue::Const(reference) => *reference,
                    StaticMachineBindingValue::Machine(argument)
                    | StaticMachineBindingValue::Conformance(argument) => argument.type_reference,
                    // Logical evidence supplies no runtime type or region.
                    StaticMachineBindingValue::Proof(_)
                    | StaticMachineBindingValue::RuntimeValue { .. } => continue,
                };
                if reference.is_valid() {
                    frame_arguments.push((binding.parameter, reference));
                }
            }
            let region = invocation_region_scope(
                program,
                frame.declaration,
                frame.argument_owner,
                &frame.lifetimes,
            )?;
            self.argument_owner = frame.argument_owner;
            if !frame_arguments.is_empty() {
                self.substitutions
                    .splice(0..0, frame_arguments.iter().copied());
                for start in &mut self.substitution_scope_starts {
                    *start += frame_arguments.len();
                }
            }
            self.substitution_scope_starts.insert(0, 0);
            self.region_scopes.insert(0, region);
        }
        Some(self)
    }

    /// Whether a member of this trait keeps the signature it was
    /// declared with, so no applied signature exists for it.
    ///
    /// `under_invocation` puts the invoking machine's own bindings
    /// in front. A trait member cannot name another machine's
    /// parameters, so those frames leave its signature alone; only
    /// the frames after them, which apply the trait, can change it.
    pub fn keeps_declared_signatures(&self, program: &TypedTrees) -> bool {
        let invocation_frames = self
            .region_scopes
            .iter()
            .take_while(|frame| {
                frame.declaration.is_valid()
                    && program.symbols.get(frame.declaration).kind == symbols::SymbolKind::Machine
            })
            .count();
        self.declaration.lifetime_parameters.is_empty()
            && self
                .substitution_scope_starts
                .get(invocation_frames)
                .is_some_and(|start| *start == self.substitutions.len())
    }

    /// Whether projecting this scope as a service surface produces the exact
    /// same declaration, requirements, and correspondence as
    /// `AppliedTraitScope::abstract_scope(self.declaration)`.
    pub fn is_abstract_projection_equivalent(&self, program: &TypedTrees) -> bool {
        if !program.trait_type_parameters(self.declaration).is_empty()
            || !self.declaration.lifetime_parameters.is_empty()
        {
            return false;
        }
        let invocation_frames = self
            .region_scopes
            .iter()
            .take_while(|frame| {
                frame.declaration.is_valid()
                    && program.symbols.get(frame.declaration).kind == symbols::SymbolKind::Machine
            })
            .count();
        self.substitution_scope_starts
            .get(invocation_frames)
            .is_some_and(|start| *start == self.substitutions.len())
            && self.region_scopes[invocation_frames..]
                .iter()
                .all(|frame| frame.lifetimes.is_empty())
    }

    pub fn portable_application_identity(
        &self,
        program: &TypedTrees,
    ) -> Option<NormalizedTypeIdentity> {
        self.portable_application_identity_with_region_projection(program, None)
    }

    /// Canonical service identity for `reaches`, `invokes`, and the published
    /// service namespace. Captured caller lifetimes are alpha-canonicalized in
    /// encounter order to `region(owner(schema), ordinal(k))` so callers and
    /// callees naming the same lifetime-bearing service (such as
    /// `StaticInterruptWorkWithState<Context, WorkState<'ram>>`) share one
    /// `ServiceId` while keeping distinct lifetime relationships distinct.
    pub fn canonical_service_application_identity(
        &self,
        program: &TypedTrees,
    ) -> Option<NormalizedTypeIdentity> {
        let canonical = crate::source_state::type_identity::CanonicalServiceRegions::new();
        let project = |region| canonical.project_application(region);
        self.portable_application_identity_with_region_projection(program, Some(&project))
    }

    pub fn same_service_application(&self, program: &TypedTrees, other: &Self) -> bool {
        self.declaration.symbol == other.declaration.symbol
            && self
                .canonical_service_application_identity(program)
                .zip(other.canonical_service_application_identity(program))
                .is_some_and(|(left, right)| left == right)
    }

    pub(crate) fn portable_application_identity_with_region_projection(
        &self,
        program: &TypedTrees,
        region_projection: Option<
            &dyn Fn(
                crate::source_state::type_identity::identity_context::SignatureRegion,
            )
                -> crate::source_state::type_identity::identity_context::SignatureRegion,
        >,
    ) -> Option<NormalizedTypeIdentity> {
        if program.trait_type_parameters(self.declaration).is_empty()
            && self.declaration.lifetime_parameters.is_empty()
        {
            return crate::source_state::type_identity::portable_trait_application_identity(
                program,
                self.declaration.symbol,
                &[],
                &[],
            );
        }
        self.with_identity_scopes(program, |scopes| {
            self.portable_application_identity_in_scopes(
                program,
                self.argument_owner,
                scopes,
                0,
                region_projection,
            )
        })
    }

    fn portable_application_identity_in_scopes(
        &self,
        program: &TypedTrees,
        argument_owner: SymbolHandle,
        scopes: &[AppliedTypeIdentityScope<'_>],
        preceding: usize,
        region_projection: Option<
            &dyn Fn(
                crate::source_state::type_identity::identity_context::SignatureRegion,
            )
                -> crate::source_state::type_identity::identity_context::SignatureRegion,
        >,
    ) -> Option<NormalizedTypeIdentity> {
        let arguments = program
            .trait_type_parameters(self.declaration)
            .iter()
            .map(|parameter| {
                let (reference, outer) = self.parameter_application(parameter.symbol)?;
                let supplying = &scopes[..outer + preceding];
                if program.trait_argument_uses_index_value(&parameter.kind, reference) {
                    crate::source_state::type_identity::portable_applied_index_identity_with_region_projection(
                        program,
                        IndexIdentityArgument::TypeReference(reference),
                        argument_owner,
                        supplying,
                        region_projection,
                    )
                } else {
                    crate::source_state::type_identity::portable_applied_type_identity_with_region_projection(
                        program,
                        reference,
                        argument_owner,
                        supplying,
                        region_projection,
                    )
                }
            })
            .collect::<Option<Vec<_>>>()?;
        let lifetimes = self
            .declaration
            .lifetime_parameters
            .iter()
            .map(|parameter| {
                crate::source_state::type_identity::portable_applied_lifetime_identity_with_region_projection(
                    program,
                    parameter.as_str(),
                    self.declaration.symbol,
                    scopes,
                    region_projection,
                )
            })
            .collect::<Option<Vec<_>>>()?;
        crate::source_state::type_identity::portable_trait_application_identity(
            program,
            self.declaration.symbol,
            &arguments,
            &lifetimes,
        )
    }

    pub fn portable_parameter_identity(
        &self,
        program: &TypedTrees,
        parameter: SymbolHandle,
    ) -> Option<NormalizedTypeIdentity> {
        self.portable_parameter_identity_with_region_projection(program, parameter, None)
    }

    pub(crate) fn portable_parameter_identity_with_region_projection(
        &self,
        program: &TypedTrees,
        parameter: SymbolHandle,
        region_projection: Option<
            &dyn Fn(
                crate::source_state::type_identity::identity_context::SignatureRegion,
            )
                -> crate::source_state::type_identity::identity_context::SignatureRegion,
        >,
    ) -> Option<NormalizedTypeIdentity> {
        let (reference, outer) = self.parameter_application(parameter)?;
        let binder = program
            .trait_type_parameters(self.declaration)
            .iter()
            .find(|binder| binder.symbol == parameter)?;
        self.with_identity_scopes(program, |scopes| {
            if program.trait_argument_uses_index_value(&binder.kind, reference) {
                crate::source_state::type_identity::portable_applied_index_identity_with_region_projection(
                    program,
                    IndexIdentityArgument::TypeReference(reference),
                    self.argument_owner,
                    &scopes[..outer],
                    region_projection,
                )
            } else {
                crate::source_state::type_identity::portable_applied_type_identity_with_region_projection(
                    program,
                    reference,
                    self.argument_owner,
                    &scopes[..outer],
                    region_projection,
                )
            }
        })
    }

    pub fn portable_lifetime_arguments(
        &self,
        program: &TypedTrees,
    ) -> Option<Vec<NormalizedTypeIdentity>> {
        self.portable_lifetime_arguments_with_region_projection(program, None)
    }

    pub(crate) fn portable_lifetime_arguments_with_region_projection(
        &self,
        program: &TypedTrees,
        region_projection: Option<
            &dyn Fn(
                crate::source_state::type_identity::identity_context::SignatureRegion,
            )
                -> crate::source_state::type_identity::identity_context::SignatureRegion,
        >,
    ) -> Option<Vec<NormalizedTypeIdentity>> {
        if self.declaration.lifetime_parameters.is_empty() {
            return Some(Vec::new());
        }
        self.with_identity_scopes(program, |scopes| {
            self.declaration
                .lifetime_parameters
                .iter()
                .map(|parameter| {
                    crate::source_state::type_identity::portable_applied_lifetime_identity_with_region_projection(
                        program,
                        parameter.as_str(),
                        self.declaration.symbol,
                        scopes,
                        region_projection,
                    )
                })
                .collect()
        })
    }

    pub fn parameter_application(
        &self,
        parameter: SymbolHandle,
    ) -> Option<(crate::source_state::types::TypeReferenceHandle, usize)> {
        let (ordinal, (_, reference)) = self
            .substitutions
            .iter()
            .enumerate()
            .rev()
            .find(|(_, (binder, _))| *binder == parameter)?;
        let outer = self
            .substitution_scope_starts
            .partition_point(|start| *start <= ordinal)
            .checked_sub(1)?;
        Some((*reference, outer))
    }

    pub fn argument_identity(
        &self,
        program: &TypedTrees,
        parameter: SymbolHandle,
    ) -> Option<NormalizedTypeIdentity> {
        let (reference, outer) = self.parameter_application(parameter)?;
        let binder = program
            .trait_type_parameters(self.declaration)
            .iter()
            .find(|binder| binder.symbol == parameter)?;
        self.with_identity_scopes(program, |scopes| {
            if program.trait_argument_uses_index_value(&binder.kind, reference) {
                applied_index_identity(
                    program,
                    IndexIdentityArgument::TypeReference(reference),
                    self.argument_owner,
                    &scopes[..outer],
                )
            } else {
                applied_type_identity(program, reference, self.argument_owner, &scopes[..outer])
            }
        })
    }

    pub fn with_identity_scopes<Result>(
        &self,
        program: &TypedTrees,
        use_scopes: impl FnOnce(&[AppliedTypeIdentityScope<'_>]) -> Result,
    ) -> Result {
        let mut flat_arguments = Vec::with_capacity(self.substitutions.len());
        for (parameter, argument) in &self.substitutions {
            let is_type = program
                .data_type_parameter_by_symbol(*parameter)
                .is_some_and(|binder| {
                    binder.kind == TypeParameterKind::Type
                        || (matches!(binder.kind, TypeParameterKind::Machine { .. })
                            && !program.trait_argument_uses_index_value(&binder.kind, *argument))
                });
            flat_arguments.push((
                *parameter,
                if is_type {
                    IndexIdentityArgument::TypeArgument(*argument)
                } else {
                    IndexIdentityArgument::TypeReference(*argument)
                },
            ));
        }
        let scopes = self
            .region_scopes
            .iter()
            .zip(self.substitution_scope_starts.iter().enumerate())
            .map(|(region, (ordinal, start))| {
                let end = self
                    .substitution_scope_starts
                    .get(ordinal + 1)
                    .copied()
                    .unwrap_or(flat_arguments.len());
                AppliedTypeIdentityScope {
                    declaration: region.declaration,
                    argument_owner: region.argument_owner,
                    arguments: &flat_arguments[*start..end],
                    lifetimes: &region.lifetimes,
                }
            })
            .collect::<Vec<_>>();
        use_scopes(&scopes)
    }

    pub fn application_identity(&self, program: &TypedTrees) -> Option<NormalizedTypeIdentity> {
        if program.trait_type_parameters(self.declaration).is_empty()
            && self.declaration.lifetime_parameters.is_empty()
        {
            return local_trait_application_identity(program, self.declaration.symbol, &[], &[]);
        }
        self.with_identity_scopes(program, |scopes| {
            let arguments = program
                .trait_type_parameters(self.declaration)
                .iter()
                .map(|parameter| {
                    let Some((reference, scope)) = self.parameter_application(parameter.symbol)
                    else {
                        return program.normalized_nominal_type_identity(parameter.symbol);
                    };
                    if program.trait_argument_uses_index_value(&parameter.kind, reference) {
                        applied_index_identity(
                            program,
                            IndexIdentityArgument::TypeReference(reference),
                            self.argument_owner,
                            &scopes[..scope],
                        )
                    } else {
                        applied_type_identity(
                            program,
                            reference,
                            self.argument_owner,
                            &scopes[..scope],
                        )
                    }
                })
                .collect::<Option<Vec<_>>>()?;
            let lifetimes = self
                .declaration
                .lifetime_parameters
                .iter()
                .map(|parameter| {
                    applied_lifetime_identity(
                        program,
                        parameter.as_str(),
                        self.declaration.symbol,
                        scopes,
                    )
                })
                .collect::<Option<Vec<_>>>()?;
            local_trait_application_identity(
                program,
                self.declaration.symbol,
                &arguments,
                &lifetimes,
            )
        })
    }
}

fn invocation_region_scope(
    program: &TypedTrees,
    declaration: SymbolHandle,
    argument_owner: SymbolHandle,
    bindings: &[crate::source_state::static_applications::StaticMachineLifetimeBinding],
) -> Option<AppliedDeclarationRegionScope> {
    let declaration = program.lifetime_declaration_owner(declaration);
    let mut lifetimes = Vec::with_capacity(bindings.len());
    for binding in bindings {
        let parameter =
            lifetime_parameter_identity(program, declaration, binding.parameter.as_str())?;
        if parameter.declaration != declaration
            || lifetimes
                .iter()
                .any(|(previous, _)| previous == binding.parameter.as_str())
        {
            return None;
        }
        lifetime_parameter_identity(program, argument_owner, binding.argument.as_str())?;
        lifetimes.push((
            binding.parameter.as_str().to_owned(),
            binding.argument.as_str().to_owned(),
        ));
    }
    Some(AppliedDeclarationRegionScope {
        declaration,
        argument_owner,
        product_head: Default::default(),
        lifetimes,
    })
}
