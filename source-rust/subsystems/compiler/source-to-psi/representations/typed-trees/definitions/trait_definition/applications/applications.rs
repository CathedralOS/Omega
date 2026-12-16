use super::TraitDefinition;
use crate::source_state::TypedTrees;
use crate::source_state::name::Identifier;
use crate::source_state::type_identity::{
    NormalizedTypeIdentity, TypeIdentityQualification, TypeIdentityRequest,
};
use crate::source_state::types::{TypeReferenceHandle, TypeReferenceNode};
use symbols::SymbolHandle;

pub(crate) mod regions;
use regions::AppliedDeclarationRegionScope;
pub(crate) mod enclosing;
pub(crate) mod evidence;
pub use evidence::GenericBoundRequirement;
pub(crate) mod refinement_views;
pub(crate) mod retention;
mod service_reach;

pub(crate) use retention::RetainedTraitApplicationFrame;
pub use retention::{RetainedTraitScope, TraitApplicationEnvironment};

/// One const/value index parameter where two applications of the same
/// originating trait schema differ and owe a checked equality proof.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SameFamilyIndexDifference {
    pub parameter: SymbolHandle,
    pub expected: TypeReferenceHandle,
    pub actual: TypeReferenceHandle,
    pub carrier: crate::source_state::types::PrimitiveType,
}

/// A closed implementation nominated for a trait's implementation binder,
/// together with its prepared capture group when the implementation is generic.
#[derive(Debug, Clone, Copy)]
pub struct NamedImplementationArgument<'program> {
    pub conformance: &'program super::Conformance,
    pub capture: Option<arena::Handle<crate::source_state::CapturedMachineApplication>>,
}

impl TypedTrees {
    pub fn lexical_conformance_scope(
        &self,
        caller: SymbolHandle,
    ) -> Option<(&super::Conformance, AppliedTraitScope<'_>)> {
        let authored = self.lifetime_declaration_owner(caller);
        let selecting = self.conformance_by_symbol(self.declaration_scope_parent(caller))?;
        if !selecting
            .rows
            .iter()
            .any(|row| row.source.owns_realization() && row.realization_machine == authored)
        {
            return None;
        }
        let scope = if let Some(capture) = self.enclosing_map_capture(caller).ok()? {
            if capture.conformance_application.declaration != selecting.symbol {
                return None;
            }
            capture.conformance_application.trait_scope.scope(self)?
        } else {
            if caller != authored && !self.conformance_type_parameters(selecting).is_empty() {
                return None;
            }
            AppliedTraitScope::from_conformance(self, selecting)?
        };
        Some((selecting, scope))
    }

    pub fn machine_conformance_requirement_scope(
        &self,
        machine: SymbolHandle,
        declaring_trait: SymbolHandle,
        requirement: SymbolHandle,
    ) -> Result<Option<AppliedTraitScope<'_>>, &'static str> {
        let Some((implementation, scope)) = self.lexical_conformance_scope(machine) else {
            return Ok(None);
        };
        let authored = self.lifetime_declaration_owner(machine);
        let mut rows = implementation.rows.iter().filter(|row| {
            row.source.owns_realization()
                && row.realization_machine == authored
                && row.declaring_trait == declaring_trait
                && row.requirement == requirement
        });
        let Some(row) = rows.next() else {
            return Ok(None);
        };
        if rows.next().is_some() {
            return Err("inline member repeats an exact requirement row");
        }
        let entry = self
            .machine_by_symbol(authored)
            .and_then(|machine| self.machine_states(machine).first())
            .ok_or("inline requirement member lost its authored entry")?;
        if row.realization_state != entry.symbol {
            return Err("inline requirement row does not name its member entry");
        }
        scope
            .declaring_scope(self, declaring_trait)
            .map(Some)
            .ok_or("inline requirement row lost its exact declaring application")
    }

    /// Every trait declaration that is itself a boundary trait or inherits
    /// (transitively via `requires` or `refines`) from a boundary trait.
    pub(crate) fn boundary_reaching_traits(&self) -> crate::storage::HandleSet<symbols::Symbol> {
        let mut reaching = crate::storage::HandleSet::new();
        for declaration in self.traits() {
            if declaration.is_boundary {
                reaching.insert(declaration.symbol);
            }
        }
        if reaching.is_empty() {
            return reaching;
        }
        let mut changed = true;
        while changed {
            changed = false;
            for declaration in self.traits() {
                if reaching.contains(&declaration.symbol) {
                    continue;
                }
                if self
                    .trait_requirements(declaration)
                    .iter()
                    .chain(declaration.refines.iter())
                    .any(|parent| reaching.contains(&parent.symbol))
                {
                    reaching.insert(declaration.symbol);
                    changed = true;
                }
            }
        }
        reaching
    }

    /// Collect applied trait roots restricted to traits in `boundary_reaching`,
    /// skipping ordinary non-boundary traits before constructing scopes.
    pub(crate) fn applied_boundary_trait_roots(
        &self,
        boundary_reaching: &crate::storage::HandleSet<symbols::Symbol>,
    ) -> Vec<AppliedTraitScope<'_>> {
        if boundary_reaching.is_empty() {
            return Vec::new();
        }
        let occurrences =
            crate::source_state::references::collect_program_application_occurrences(self);
        self.machines()
            .iter()
            .flat_map(|machine| {
                self.machine_trait_conformances(machine)
                    .iter()
                    .filter(|edge| boundary_reaching.contains(&edge.symbol))
                    .filter_map(move |edge| {
                        AppliedTraitScope::from_machine_conformance(self, machine, edge)
                    })
            })
            .chain(
                self.conformances()
                    .iter()
                    .filter(|edge| boundary_reaching.contains(&edge.trait_symbol))
                    .filter_map(|edge| AppliedTraitScope::from_conformance(self, edge)),
            )
            .chain(
                self.machines()
                    .iter()
                    .map(|machine| (machine.symbol, &machine.conformance_bounds))
                    .chain(
                        self.traits().iter().map(|declaration| {
                            (declaration.symbol, &declaration.conformance_bounds)
                        }),
                    )
                    .flat_map(|(owner, bounds)| {
                        bounds
                            .iter()
                            .filter(|bound| boundary_reaching.contains(&bound.trait_symbol))
                            .filter_map(move |bound| {
                                AppliedTraitScope::new(
                                    self,
                                    self.trait_definition_by_symbol(bound.trait_symbol)?,
                                    TraitApplicationArguments {
                                        lexical_owner: owner,
                                        enclosing_data_applications: &[],
                                        arguments: &bound.arguments,
                                        lifetimes: &bound.lifetime_arguments,
                                    },
                                )
                            })
                    }),
            )
            .chain(
                self.traits()
                    .iter()
                    .filter(|declaration| {
                        boundary_reaching.contains(&declaration.symbol)
                            && self.trait_type_parameters(declaration).is_empty()
                    })
                    .map(AppliedTraitScope::abstract_scope),
            )
            .chain(
                self.closed_conformance_application_sites_from_occurrences(
                    &occurrences.conformance_applications,
                )
                .into_iter()
                .filter_map(|(_, _, _, application)| {
                    application
                        .trait_scope
                        .scope(self)
                        .filter(|scope| boundary_reaching.contains(&scope.declaration.symbol))
                }),
            )
            .chain(
                self.live_product_operand_applications()
                    .into_iter()
                    .filter_map(|handle| {
                        let application = self.product_operand_applications.get(handle);
                        matches!(
                            self.product_operand_application_role(application),
                            Ok(Some(
                                crate::declaration_selection::ProductOperandRole::BoundarySubject
                                    | crate::declaration_selection::ProductOperandRole::Requirement
                                    | crate::declaration_selection::ProductOperandRole::TestRequirement
                            ))
                        )
                        .then(|| {
                            application.scope.scope(self).filter(|scope| {
                                boundary_reaching.contains(&scope.declaration.symbol)
                            })
                        })
                        .flatten()
                    }),
            )
            .chain(self.service_reaches.all_definitions().filter_map(|(_, row)| {
                row.application
                    .as_ref()?
                    .arguments
                    .scope(self)
                    .filter(|scope| boundary_reaching.contains(&scope.declaration.symbol))
            }))
            .chain(
                occurrences
                    .requirement_applications
                    .into_iter()
                    .filter_map(|occurrence| {
                        self.applied_requirement_scope(
                            occurrence.lexical_owner,
                            occurrence.reference,
                        )
                        .filter(|scope| boundary_reaching.contains(&scope.declaration.symbol))
                    }),
            )
            .collect()
    }

    pub fn applied_trait_roots(&self) -> Vec<AppliedTraitScope<'_>> {
        self.applied_trait_roots_from(
            crate::source_state::references::collect_program_application_occurrences(self),
        )
    }

    /// `occurrences` must come from a walk of this program as it is now.
    pub fn applied_trait_roots_from(
        &self,
        occurrences: crate::source_state::references::ProgramApplicationOccurrences,
    ) -> Vec<AppliedTraitScope<'_>> {
        self.machines()
            .iter()
            .flat_map(|machine| {
                self.machine_trait_conformances(machine)
                    .iter()
                    .filter_map(move |edge| {
                        AppliedTraitScope::from_machine_conformance(self, machine, edge)
                    })
            })
            .chain(
                self.conformances()
                    .iter()
                    .filter_map(|edge| AppliedTraitScope::from_conformance(self, edge)),
            )
            .chain(
                self.machines()
                    .iter()
                    .map(|machine| (machine.symbol, &machine.conformance_bounds))
                    .chain(
                        self.traits().iter().map(|declaration| {
                            (declaration.symbol, &declaration.conformance_bounds)
                        }),
                    )
                    .flat_map(|(owner, bounds)| {
                        bounds.iter().filter_map(move |bound| {
                            AppliedTraitScope::new(
                                self,
                                self.trait_definition_by_symbol(bound.trait_symbol)?,
                                TraitApplicationArguments {
                                    lexical_owner: owner,
                                    enclosing_data_applications: &[],
                                    arguments: &bound.arguments,
                                    lifetimes: &bound.lifetime_arguments,
                                },
                            )
                        })
                    }),
            )
            .chain(
                self.traits()
                    .iter()
                    .filter(|declaration| self.trait_type_parameters(declaration).is_empty())
                    .map(AppliedTraitScope::abstract_scope),
            )
            .chain(
                self.closed_conformance_application_sites_from_occurrences(
                    &occurrences.conformance_applications,
                )
                .into_iter()
                .filter_map(|(_, _, _, application)| application.trait_scope.scope(self)),
            )
            .chain(
                self.live_product_operand_applications()
                    .into_iter()
                    .filter_map(|handle| {
                        let application = self.product_operand_applications.get(handle);
                        matches!(
                            self.product_operand_application_role(application),
                            Ok(Some(
                                crate::declaration_selection::ProductOperandRole::BoundarySubject
                                    | crate::declaration_selection::ProductOperandRole::Requirement
                                    | crate::declaration_selection::ProductOperandRole::TestRequirement
                            ))
                        )
                        .then(|| application.scope.scope(self))
                        .flatten()
                    }),
            )
            .chain(self.service_reaches.all_definitions().filter_map(|(_, row)| {
                row.application.as_ref()?.arguments.scope(self)
            }))
            .chain(
                occurrences
                    .requirement_applications
                    .into_iter()
                    .filter_map(|occurrence| {
                        self.applied_requirement_scope(
                            occurrence.lexical_owner,
                            occurrence.reference,
                        )
                    }),
            )
            .collect()
    }

    pub fn applied_requirement_scope(
        &self,
        lexical_owner: SymbolHandle,
        application: TypeReferenceHandle,
    ) -> Option<AppliedTraitScope<'_>> {
        if let TypeReferenceNode::Named { symbol, .. } =
            self.type_reference_table.type_reference(application)
        {
            let selected = self.conformance_by_symbol(*symbol)?;
            // A missing generic tuple cannot become a zero-argument
            // selection. Only a genuinely closed declaration has this view.
            if !selected.type_parameters.is_empty() || !selected.lifetime_parameters.is_empty() {
                return None;
            }
            return AppliedTraitScope::from_conformance(self, selected);
        }
        let TypeReferenceNode::Generic {
            base_symbol,
            lifetime_arguments,
            arguments,
            ..
        } = self.type_reference_table.type_reference(application)
        else {
            return None;
        };
        // A named map's application binds its own telescope first;
        // its trait arguments can then refer to those exact binders.
        if let Some(conformance) = self.conformance_by_symbol(*base_symbol) {
            return AppliedTraitScope::from_conformance_application(
                self,
                conformance,
                TraitApplicationArguments {
                    lexical_owner,
                    enclosing_data_applications: &[],
                    arguments: self.type_reference_table.type_reference_handles(*arguments),
                    lifetimes: lifetime_arguments,
                },
            );
        }
        AppliedTraitScope::new(
            self,
            self.trait_definition_by_symbol(*base_symbol)?,
            TraitApplicationArguments {
                lexical_owner,
                enclosing_data_applications: &[],
                arguments: self.type_reference_table.type_reference_handles(*arguments),
                lifetimes: lifetime_arguments,
            },
        )
    }
}

#[derive(Clone, Copy)]
pub struct TraitApplicationArguments<'arguments> {
    pub lexical_owner: SymbolHandle,
    pub enclosing_data_applications: &'arguments [TypeReferenceHandle],
    pub arguments: &'arguments [TypeReferenceHandle],
    pub lifetimes: &'arguments [Identifier],
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct AppliedTypeReference<'scope> {
    pub reference: TypeReferenceHandle,
    substitutions: &'scope [(SymbolHandle, TypeReferenceHandle)],
    scope_starts: &'scope [usize],
}

impl<'scope> AppliedTypeReference<'scope> {
    pub fn parameter_argument(self, program: &TypedTrees, parameter: SymbolHandle) -> Option<Self> {
        let (ordinal, (_, reference)) = self
            .substitutions
            .iter()
            .enumerate()
            .rev()
            .find(|(_, (binder, _))| *binder == parameter)?;
        let visible_scopes = self
            .scope_starts
            .partition_point(|start| *start <= ordinal)
            .checked_sub(1)?;
        let visible = self.scope_starts.get(visible_scopes).copied()?;
        Some(project_type_reference(
            program,
            *reference,
            &self.substitutions[..visible],
            &self.scope_starts[..visible_scopes],
        ))
    }

    pub fn child(self, program: &TypedTrees, reference: TypeReferenceHandle) -> Self {
        project_type_reference(program, reference, self.substitutions, self.scope_starts)
    }

    pub fn type_identity(self, program: &TypedTrees) -> NormalizedTypeIdentity {
        program.scoped_type_identity(
            TypeIdentityRequest {
                substitutions: self.substitutions,
                ..TypeIdentityRequest::ordinary(self.reference)
            },
            self.scope_starts,
        )
    }

    pub fn multiplicity(self, program: &TypedTrees) -> language_core::Multiplicity {
        if !self.reference.is_valid() {
            return language_core::Multiplicity::Affine;
        }
        match program.type_reference_table.type_reference(self.reference) {
            TypeReferenceNode::Constrained { base_type, .. } => {
                self.child(program, *base_type).multiplicity(program)
            }
            TypeReferenceNode::FixedArray { element_type, .. } => {
                self.child(program, *element_type).multiplicity(program)
            }
            _ => program.type_multiplicity(self.reference),
        }
    }
}

fn project_type_reference<'scope>(
    program: &TypedTrees,
    mut reference: TypeReferenceHandle,
    substitutions: &'scope [(SymbolHandle, TypeReferenceHandle)],
    scope_starts: &'scope [usize],
) -> AppliedTypeReference<'scope> {
    let mut visible = substitutions.len();
    let mut visible_scopes = scope_starts.len();
    if visible != 0 && reference.is_valid() {
        while let TypeReferenceNode::Named { symbol, .. } =
            program.type_reference_table.type_reference(reference)
        {
            let Some((ordinal, (_, replacement))) = substitutions[..visible]
                .iter()
                .enumerate()
                .rev()
                .find(|(_, (parameter, _))| parameter == symbol)
            else {
                break;
            };
            visible_scopes = scope_starts
                .partition_point(|start| *start <= ordinal)
                .saturating_sub(1);
            visible = scope_starts.get(visible_scopes).copied().unwrap_or(0);
            reference = *replacement;
            if visible == 0 || !reference.is_valid() {
                break;
            }
        }
    }
    AppliedTypeReference {
        reference,
        substitutions: &substitutions[..visible],
        scope_starts: &scope_starts[..visible_scopes],
    }
}

#[derive(Clone)]
pub struct AppliedTraitScope<'program> {
    pub declaration: &'program TraitDefinition,
    pub substitutions: Vec<(SymbolHandle, TypeReferenceHandle)>,
    pub substitution_scope_starts: Vec<usize>,
    pub argument_owner: SymbolHandle,
    region_scopes: Vec<AppliedDeclarationRegionScope>,
}

impl<'program> AppliedTraitScope<'program> {
    pub fn from_type_reference(
        program: &'program TypedTrees,
        reference: TypeReferenceHandle,
        lexical_owner: SymbolHandle,
    ) -> Option<Self> {
        match program.type_reference_table.type_reference(reference) {
            TypeReferenceNode::Reference { referee, .. } => {
                Self::from_type_reference(program, *referee, lexical_owner)
            }
            TypeReferenceNode::Constrained { base_type, .. } => {
                Self::from_type_reference(program, *base_type, lexical_owner)
            }
            TypeReferenceNode::Named { symbol, .. } => Some(Self::abstract_scope(
                program.trait_definition_by_symbol(*symbol)?,
            )),
            TypeReferenceNode::Generic {
                base_symbol,
                arguments,
                lifetime_arguments,
                ..
            } => Self::new(
                program,
                program.trait_definition_by_symbol(*base_symbol)?,
                TraitApplicationArguments {
                    lexical_owner,
                    enclosing_data_applications: &[],
                    arguments: program.type_reference_handles(*arguments),
                    lifetimes: lifetime_arguments,
                },
            ),
            _ => None,
        }
    }

    pub fn from_conformance_application(
        program: &'program TypedTrees,
        conformance: &super::Conformance,
        application: TraitApplicationArguments<'_>,
    ) -> Option<Self> {
        Self::from_conformance(program, conformance)?.with_conformance_arguments(
            program,
            conformance,
            application,
        )
    }

    /// Preserve the implementation arguments supplied by the caller alongside
    /// the target trait arguments already prepared for the member bodies.
    pub fn with_conformance_arguments(
        mut self,
        program: &TypedTrees,
        conformance: &super::Conformance,
        application: TraitApplicationArguments<'_>,
    ) -> Option<Self> {
        let parameters = program.conformance_type_parameters(conformance);
        if self.declaration.symbol != conformance.trait_symbol
            || parameters.len() != application.arguments.len()
            || conformance.lifetime_parameters.len() != application.lifetimes.len()
        {
            return None;
        }
        for start in &mut self.substitution_scope_starts {
            *start += parameters.len();
        }
        self.substitution_scope_starts.insert(0, 0);
        self.substitutions.splice(
            0..0,
            parameters
                .iter()
                .zip(application.arguments)
                .map(|(parameter, actual)| (parameter.symbol, *actual)),
        );
        self.region_scopes.insert(
            0,
            AppliedDeclarationRegionScope::new(
                conformance.symbol,
                application.lexical_owner,
                &conformance.lifetime_parameters,
                application.lifetimes,
            ),
        );
        self.argument_owner = application.lexical_owner;
        Some(self)
    }

    /// Instantiate a conformance's trait scope from a type reference that
    /// either names a plain conformance (`Named`) or applies a generic
    /// conformance (`Generic`), validating lifetime and static-argument arity.
    pub fn from_conformance_type_reference(
        program: &'program TypedTrees,
        reference: TypeReferenceHandle,
        lexical_owner: SymbolHandle,
    ) -> Option<Self> {
        if !program
            .type_reference_table
            .contains_type_reference(reference)
        {
            return None;
        }
        match program.type_reference_table.type_reference(reference) {
            TypeReferenceNode::Named { symbol, .. } => {
                let conformance = program.conformance_by_symbol(*symbol)?;
                if !program.implementation_is_closed_value(*symbol)
                    && (!conformance.lifetime_parameters.is_empty()
                        || !program.conformance_type_parameters(conformance).is_empty())
                {
                    return None;
                }
                Self::from_conformance(program, conformance)
            }
            TypeReferenceNode::Generic {
                base_symbol,
                lifetime_arguments,
                arguments,
                ..
            } => {
                let conformance = program.conformance_by_symbol(*base_symbol)?;
                Self::from_conformance_application(
                    program,
                    conformance,
                    TraitApplicationArguments {
                        lexical_owner,
                        enclosing_data_applications: &[],
                        arguments: program
                            .type_reference_table
                            .type_reference_handles(*arguments),
                        lifetimes: lifetime_arguments,
                    },
                )
            }
            _ => None,
        }
    }

    pub fn from_conformance(
        program: &'program TypedTrees,
        conformance: &super::Conformance,
    ) -> Option<Self> {
        let declaration = program.trait_definition_by_symbol(conformance.trait_symbol)?;
        let arguments = program.type_reference_handles(conformance.arguments);
        if conformance.trait_lifetime_arguments.is_empty() {
            return Self::new(
                program,
                declaration,
                TraitApplicationArguments {
                    lexical_owner: conformance.symbol,
                    enclosing_data_applications: &[],
                    arguments,
                    lifetimes: &[],
                },
            );
        }
        let lifetimes = conformance
            .trait_lifetime_arguments
            .iter()
            .map(|ordinal| {
                conformance
                    .lifetime_parameters
                    .get(usize::try_from(*ordinal).ok()?)
                    .cloned()
            })
            .collect::<Option<Vec<_>>>()?;
        Self::new(
            program,
            declaration,
            TraitApplicationArguments {
                lexical_owner: conformance.symbol,
                enclosing_data_applications: &[],
                arguments,
                lifetimes: &lifetimes,
            },
        )
    }

    pub fn from_machine_conformance(
        program: &'program TypedTrees,
        machine: &crate::source_state::machine::Machine,
        conformance: &crate::source_state::machine::TraitConformance,
    ) -> Option<Self> {
        let declaration = program.trait_definition_by_symbol(conformance.symbol)?;
        let owner = program.lifetime_declaration_owner(machine.symbol);
        let original = program.machine_by_symbol(owner)?;
        let arguments = program.type_reference_handles(conformance.arguments);
        if conformance.trait_lifetime_arguments.is_empty() {
            return Self::new(
                program,
                declaration,
                TraitApplicationArguments {
                    lexical_owner: owner,
                    enclosing_data_applications: &[],
                    arguments,
                    lifetimes: &[],
                },
            );
        }
        let lifetimes = conformance
            .trait_lifetime_arguments
            .iter()
            .map(|ordinal| {
                original
                    .lifetime_parameters
                    .get(usize::try_from(*ordinal).ok()?)
                    .cloned()
            })
            .collect::<Option<Vec<_>>>()?;
        Self::new(
            program,
            declaration,
            TraitApplicationArguments {
                lexical_owner: owner,
                enclosing_data_applications: &[],
                arguments,
                lifetimes: &lifetimes,
            },
        )
    }

    pub fn from_machine_conformance_application(
        program: &'program TypedTrees,
        machine: &crate::source_state::machine::Machine,
        conformance: &crate::source_state::machine::TraitConformance,
        lexical_owner: SymbolHandle,
        lifetimes: &[Identifier],
    ) -> Option<Self> {
        let mut scope = Self::from_machine_conformance(program, machine, conformance)?;
        let owner = program.lifetime_declaration_owner(machine.symbol);
        if machine.lifetime_parameters.len() != lifetimes.len() {
            return None;
        }
        if !lifetimes.is_empty() {
            scope.substitution_scope_starts.insert(0, 0);
            scope.region_scopes.insert(
                0,
                AppliedDeclarationRegionScope::new(
                    owner,
                    lexical_owner,
                    &machine.lifetime_parameters,
                    lifetimes,
                ),
            );
            scope.argument_owner = lexical_owner;
        }
        Some(scope)
    }

    pub fn new(
        program: &TypedTrees,
        declaration: &'program TraitDefinition,
        application: TraitApplicationArguments<'_>,
    ) -> Option<Self> {
        let parameters = program.trait_type_parameters(declaration);
        if parameters.len() != application.arguments.len()
            || declaration.lifetime_parameters.len() != application.lifetimes.len()
        {
            return None;
        }
        let frame_count = application.enclosing_data_applications.len() + 1;
        let mut scope = Self {
            declaration,
            substitutions: Vec::with_capacity(parameters.len()),
            substitution_scope_starts: Vec::with_capacity(frame_count),
            argument_owner: application.lexical_owner,
            region_scopes: Vec::with_capacity(frame_count),
        };
        for reference in application.enclosing_data_applications {
            enclosing::append_data_application(program, *reference, &mut scope)?;
        }
        scope
            .substitution_scope_starts
            .push(scope.substitutions.len());
        scope.substitutions.extend(
            parameters
                .iter()
                .zip(application.arguments)
                .map(|(parameter, argument)| (parameter.symbol, *argument)),
        );
        scope.region_scopes.push(AppliedDeclarationRegionScope::new(
            declaration.symbol,
            application.lexical_owner,
            &declaration.lifetime_parameters,
            application.lifetimes,
        ));
        Some(scope)
    }

    pub fn abstract_scope(declaration: &'program TraitDefinition) -> Self {
        Self {
            declaration,
            substitutions: Vec::new(),
            substitution_scope_starts: vec![0],
            argument_owner: declaration.symbol,
            region_scopes: vec![AppliedDeclarationRegionScope::new(
                declaration.symbol,
                declaration.symbol,
                &declaration.lifetime_parameters,
                &[],
            )],
        }
    }

    pub fn type_identity(
        &self,
        program: &TypedTrees,
        reference: TypeReferenceHandle,
    ) -> NormalizedTypeIdentity {
        program.scoped_type_identity(
            TypeIdentityRequest {
                substitutions: &self.substitutions,
                ..TypeIdentityRequest::ordinary(reference)
            },
            &self.substitution_scope_starts,
        )
    }

    pub fn package_qualified_type_identity(
        &self,
        program: &TypedTrees,
        reference: TypeReferenceHandle,
    ) -> NormalizedTypeIdentity {
        program.scoped_type_identity(
            TypeIdentityRequest {
                substitutions: &self.substitutions,
                ..TypeIdentityRequest::package_qualified(reference)
            },
            &self.substitution_scope_starts,
        )
    }

    pub fn argument_reference(
        &self,
        program: &TypedTrees,
        reference: TypeReferenceHandle,
    ) -> TypeReferenceHandle {
        self.type_reference(program, reference).reference
    }

    pub fn type_reference(
        &self,
        program: &TypedTrees,
        reference: TypeReferenceHandle,
    ) -> AppliedTypeReference<'_> {
        project_type_reference(
            program,
            reference,
            &self.substitutions,
            &self.substitution_scope_starts,
        )
    }

    pub(crate) fn supplied_type_reference(
        &self,
        program: &TypedTrees,
        reference: TypeReferenceHandle,
        preceding_frames: usize,
    ) -> Option<AppliedTypeReference<'_>> {
        let starts = self.substitution_scope_starts.get(..preceding_frames)?;
        let end = self
            .substitution_scope_starts
            .get(preceding_frames)
            .copied()
            .unwrap_or(self.substitutions.len());
        Some(project_type_reference(
            program,
            reference,
            self.substitutions.get(..end)?,
            starts,
        ))
    }

    pub fn parameter_argument(
        &self,
        program: &TypedTrees,
        parameter: SymbolHandle,
    ) -> TypeReferenceHandle {
        self.supplied_parameter_application(program, parameter)
            .map_or(TypeReferenceHandle::invalid(), |(reference, _)| reference)
    }

    /// A forwarded argument belongs to the frame that supplied its source
    /// reference. Nested types and lifetimes still depend on the outer frames.
    pub fn supplied_parameter_application(
        &self,
        program: &TypedTrees,
        parameter: SymbolHandle,
    ) -> Option<(TypeReferenceHandle, usize)> {
        let (reference, outer) = self.parameter_application(parameter)?;
        let supplied = self.supplied_type_reference(program, reference, outer)?;
        Some((supplied.reference, supplied.scope_starts.len()))
    }

    pub fn same_application(&self, program: &TypedTrees, other: &Self) -> bool {
        self.declaration.symbol == other.declaration.symbol
            && self
                .application_identity(program)
                .zip(other.application_identity(program))
                .is_some_and(|(left, right)| left == right)
    }

    /// Compare two applications of the same originating trait declaration.
    /// Returns `Some(differences)` when both name the same trait with matching
    /// non-index type and lifetime arguments, and every differing parameter is
    /// a const or value scalar index whose equality can be proved by Stage 06
    /// (`wiki/spec/proofs/contracts.md#exact-matching-and-evidence-transport`).
    /// Returns `None` if the declarations differ, any non-index argument
    /// differs, or two closed scalar arguments are already known unequal.
    pub fn same_family_index_differences(
        &self,
        program: &TypedTrees,
        other: &Self,
    ) -> Option<Vec<SameFamilyIndexDifference>> {
        use crate::source_state::data::TypeParameterKind;
        use crate::source_state::domain::index_argument_is_closed_with_substitutions;

        if self.declaration.symbol != other.declaration.symbol {
            return None;
        }
        if self.same_application(program, other) {
            return Some(Vec::new());
        }
        if !self.declaration.lifetime_parameters.is_empty() {
            return None;
        }
        let parameters = program.trait_type_parameters(self.declaration);
        let mut differences = Vec::new();
        for parameter in parameters {
            // Compare region-preserving applied identities rather than
            // lifetime-erased `parameter_identity`, so distinct lifetimes in
            // non-index type arguments (`Frame<'a>` vs `Frame<'b>`) are never
            // mistaken for equal applications.
            let left_id = if self.parameter_application(parameter.symbol).is_some() {
                self.argument_identity(program, parameter.symbol)?
            } else {
                program.normalized_nominal_type_identity(parameter.symbol)?
            };
            let right_id = if other.parameter_application(parameter.symbol).is_some() {
                other.argument_identity(program, parameter.symbol)?
            } else {
                program.normalized_nominal_type_identity(parameter.symbol)?
            };
            if !left_id.is_valid() || !right_id.is_valid() {
                return None;
            }
            if left_id == right_id {
                continue;
            }
            let (TypeParameterKind::Const { type_reference }
            | TypeParameterKind::Value { type_reference }) = parameter.kind
            else {
                return None;
            };
            let primitive = program.primitive_type_reference(type_reference)?;
            let left_arg = self.parameter_argument(program, parameter.symbol);
            let right_arg = other.parameter_argument(program, parameter.symbol);
            if !left_arg.is_valid() || !right_arg.is_valid() {
                return None;
            }
            // Two closed scalar indices with distinct canonical identities can
            // never become equal in a generic body.
            let left_closed =
                index_argument_is_closed_with_substitutions(program, left_arg, &self.substitutions);
            let right_closed = index_argument_is_closed_with_substitutions(
                program,
                right_arg,
                &other.substitutions,
            );
            if left_closed && right_closed {
                return None;
            }
            differences.push(SameFamilyIndexDifference {
                parameter: parameter.symbol,
                expected: left_arg,
                actual: right_arg,
                carrier: primitive,
            });
        }
        (!differences.is_empty()).then_some(differences)
    }

    /// Nominate the closed operation record supplied to this exact
    /// implementation binder. The retained substitution fixes source
    /// identity; this proves no refinement, law, or body property.
    pub fn named_implementation_argument(
        &self,
        program: &'program TypedTrees,
        parameter: SymbolHandle,
    ) -> Result<NamedImplementationArgument<'program>, &'static str> {
        let declared = program
            .trait_type_parameters(self.declaration)
            .iter()
            .find(|declared| declared.symbol == parameter)
            .ok_or("implementation binder is not declared by this trait scope")?;
        let required_trait = match declared.kind {
            crate::source_state::data::TypeParameterKind::Implementation => {
                let mut bounds = self
                    .declaration
                    .conformance_bounds
                    .iter()
                    .filter(|bound| bound.binder == parameter);
                let (Some(bound), None) = (bounds.next(), bounds.next()) else {
                    return Err("implementation binder has no unique exact bound");
                };
                bound.trait_symbol
            }
            crate::source_state::data::TypeParameterKind::Const { type_reference } => {
                let schema = program
                    .static_record_schema(type_reference, self.declaration.symbol)
                    .ok_or("trait argument is not an implementation binder")?;
                schema.declaration.symbol
            }
            _ => return Err("trait argument is not an implementation binder"),
        };
        let argument = self.parameter_argument(program, parameter);
        if !program
            .type_reference_table
            .contains_type_reference(argument)
        {
            return Err("implementation argument is not closed in its source scope");
        }
        match program.type_reference_table.type_reference(argument) {
            TypeReferenceNode::Named { symbol, .. } => {
                let selected = program
                    .conformance_by_symbol(*symbol)
                    .ok_or("implementation argument does not name an exact operation record")?;
                if selected.trait_symbol != required_trait {
                    return Err("implementation argument supplies another nominal trait");
                }
                if !selected.arguments.is_empty()
                    || !selected.trait_lifetime_arguments.is_empty()
                    || !selected.lifetime_parameters.is_empty()
                    || !program.conformance_type_parameters(selected).is_empty()
                {
                    return Err("generic implementation argument needs closed source preparation");
                }
                if !self.implementation_fits_bound(program, parameter, selected) {
                    return Err(
                        "implementation argument supplies another application of its trait",
                    );
                }
                Ok(NamedImplementationArgument {
                    conformance: selected,
                    capture: None,
                })
            }
            TypeReferenceNode::Generic {
                base_symbol,
                lifetime_arguments,
                ..
            } => {
                if !lifetime_arguments.is_empty() {
                    return Err("applied implementation argument needs closed source preparation");
                }
                let selected = program
                    .conformance_by_symbol(*base_symbol)
                    .ok_or("implementation argument does not name an exact operation record")?;
                if selected.trait_symbol != required_trait {
                    return Err("implementation argument supplies another nominal trait");
                }
                if !selected.arguments.is_empty()
                    || !selected.trait_lifetime_arguments.is_empty()
                    || !selected.lifetime_parameters.is_empty()
                {
                    return Err("applied implementation argument needs closed source preparation");
                }
                let static_arg = program
                    .static_operand_from_type_reference(argument)
                    .map_err(
                        |_| "applied implementation argument needs closed source preparation",
                    )?;
                let encoding = crate::source_state::type_identity::applied_index_identity(
                    program,
                    crate::source_state::type_identity::IndexIdentityArgument::StaticArgument(
                        &static_arg,
                    ),
                    self.argument_owner,
                    &[],
                )
                .and_then(|identity| program.type_identity_text(identity))
                .ok_or("applied implementation argument needs closed source preparation")?;
                let encoding_bytes = encoding.as_bytes();
                let mut same_owner: Option<
                    arena::Handle<crate::source_state::CapturedMachineApplication>,
                > = None;
                let mut any_match: Option<
                    arena::Handle<crate::source_state::CapturedMachineApplication>,
                > = None;
                let mut any_ambiguous = false;
                for (handle, capture) in program.captured_machine_applications.iter() {
                    if capture.conformance_application.declaration != selected.symbol
                        || capture.conformance_application.identity_encoding.as_ref()
                            != encoding_bytes
                    {
                        continue;
                    }
                    if program
                        .expression_table
                        .static_machine_application(capture.binding_application())
                        .lexical_owner
                        == self.argument_owner
                    {
                        if same_owner.is_some() {
                            return Err(
                                "applied implementation argument has competing prepared bodies",
                            );
                        }
                        same_owner = Some(handle);
                    }
                    if any_match.is_some() {
                        any_ambiguous = true;
                    } else {
                        any_match = Some(handle);
                    }
                }
                let handle = if let Some(first) = same_owner {
                    first
                } else {
                    let first = any_match
                        .ok_or("applied implementation argument needs closed source preparation")?;
                    if any_ambiguous {
                        return Err(
                            "applied implementation argument has competing prepared bodies",
                        );
                    }
                    first
                };
                Ok(NamedImplementationArgument {
                    conformance: selected,
                    capture: Some(handle),
                })
            }
            _ => Err("applied implementation argument needs closed source preparation"),
        }
    }

    pub fn parameter_identity(
        &self,
        program: &TypedTrees,
        parameter: SymbolHandle,
        qualification: TypeIdentityQualification,
    ) -> NormalizedTypeIdentity {
        let Some((request, scopes)) = self.parameter_identity_request(parameter, qualification)
        else {
            return program
                .normalized_nominal_type_identity(parameter)
                .unwrap_or_default();
        };
        program.scoped_type_identity(request, scopes)
    }

    fn parameter_identity_request(
        &self,
        parameter: SymbolHandle,
        qualification: TypeIdentityQualification,
    ) -> Option<(TypeIdentityRequest<'_>, &[usize])> {
        let (ordinal, (_, reference)) = self
            .substitutions
            .iter()
            .enumerate()
            .rev()
            .find(|(_, (binder, _))| *binder == parameter)?;
        let outer = self
            .substitution_scope_starts
            .iter()
            .rev()
            .find(|start| **start <= ordinal)
            .copied()
            .unwrap_or(0);
        Some((
            TypeIdentityRequest {
                substitutions: &self.substitutions[..outer],
                qualification,
                ..TypeIdentityRequest::ordinary(*reference)
            },
            &self.substitution_scope_starts[..self
                .substitution_scope_starts
                .partition_point(|start| *start < outer)],
        ))
    }

    pub fn declaring_scope(
        &self,
        program: &'program TypedTrees,
        declaration: SymbolHandle,
    ) -> Option<Self> {
        if self.declaration.requires.is_empty() && self.declaration.refines.is_none() {
            return (self.declaration.symbol == declaration).then(|| self.clone());
        }
        let mut selected: Option<Self> = None;
        let mut ambiguous = false;
        self.visit(program, &mut |scope| {
            if scope.declaration.symbol != declaration {
                return;
            }
            if let Some(known) = &selected {
                ambiguous |= !known.same_application(program, scope);
            } else {
                selected = Some(scope.clone());
            }
        });
        if ambiguous { None } else { selected }
    }

    /// Match `self` against `required` either directly or through a unique
    /// declared parent application (deduplicating diamond inheritance of the
    /// same parent application), returning the matched scope at
    /// `required.declaration`.
    pub fn matched_schema_scope(
        &self,
        program: &'program TypedTrees,
        required: &AppliedTraitScope<'program>,
        closed_schema: bool,
    ) -> Option<Self> {
        let mut matched: Option<Self> = None;
        let mut ambiguous = false;
        self.visit(program, &mut |scope| {
            if scope.declaration.symbol != required.declaration.symbol {
                return;
            }
            let fits = if closed_schema {
                required.same_application(program, scope)
                    || required
                        .same_family_index_differences(program, scope)
                        .is_some()
            } else {
                true
            };
            if !fits {
                return;
            }
            if let Some(known) = &matched {
                ambiguous |= !known.same_application(program, scope);
            } else {
                matched = Some(scope.clone());
            }
        });
        if ambiguous {
            return None;
        }
        if matched.is_none()
            && let Some(base) = &required.declaration.refines
        {
            let base = required.refined_base_scope(program, base)?;
            return self.matched_schema_scope(program, &base, closed_schema);
        }
        matched
    }

    /// Whether the closed operation record `selected` supplies exactly the
    /// application its binder's bound names in this scope. An unapplied
    /// bound, such as `const Encode: Encoding`, admits every record of its
    /// trait; an applied bound, such as `const Model:
    /// RepresentationModel<Value, Frame>`, admits only a record whose own
    /// application of that trait has the same identity once this scope's
    /// arguments are substituted.
    pub fn implementation_fits_bound(
        &self,
        program: &'program TypedTrees,
        binder: SymbolHandle,
        selected: &'program super::Conformance,
    ) -> bool {
        let Some(expected) = self.bound_scope(program, binder) else {
            return false;
        };
        if expected.substitutions.len() == self.substitutions.len()
            && expected.declaration.lifetime_parameters.is_empty()
        {
            return true;
        }
        let Some(supplied) = Self::from_conformance(program, selected) else {
            return false;
        };
        // A record selected for a transparent refinement conforms to the
        // refinement's base at the base's written application.
        let mut expected = expected;
        loop {
            if let Some(actual) = supplied.declaring_scope(program, expected.declaration.symbol) {
                return actual.same_application(program, &expected);
            }
            let Some(base) = expected
                .declaration
                .refines
                .as_ref()
                .and_then(|base| expected.refined_base_scope(program, base))
            else {
                return false;
            };
            expected = base;
        }
    }

    /// Whether the record `selected` conforms to `bound` or, when `bound` is
    /// a transparent refinement, to the base it refines.
    pub fn conforms_through_refinement(
        program: &'program TypedTrees,
        selected: &'program super::Conformance,
        bound: SymbolHandle,
    ) -> bool {
        let Some(supplied) = Self::from_conformance(program, selected) else {
            return false;
        };
        let mut bound = bound;
        let mut visited = Vec::new();
        while !visited.contains(&bound) {
            if supplied.declaring_scope(program, bound).is_some() {
                return true;
            }
            visited.push(bound);
            let Some(base) = program
                .trait_definition_by_symbol(bound)
                .and_then(|declaration| declaration.refines.as_ref())
            else {
                return false;
            };
            bound = base.symbol;
        }
        false
    }

    pub fn bound_scope(&self, program: &'program TypedTrees, binder: SymbolHandle) -> Option<Self> {
        let mut bounds = self
            .declaration
            .conformance_bounds
            .iter()
            .filter(|bound| bound.binder == binder);
        if let Some(bound) = bounds.next() {
            if bounds.next().is_some() {
                return None;
            }
            let nested = Self::new(
                program,
                program.trait_definition_by_symbol(bound.trait_symbol)?,
                TraitApplicationArguments {
                    lexical_owner: self.declaration.symbol,
                    enclosing_data_applications: &[],
                    arguments: &bound.arguments,
                    lifetimes: &bound.lifetime_arguments,
                },
            )?;
            return Some(nested.preceded_by(self));
        }
        let declared = program
            .trait_type_parameters(self.declaration)
            .iter()
            .find(|parameter| parameter.symbol == binder)?;
        let crate::source_state::data::TypeParameterKind::Const { type_reference } = declared.kind
        else {
            return None;
        };
        let nested = program.static_record_schema(type_reference, self.declaration.symbol)?;
        Some(nested.preceded_by(self))
    }

    fn preceded_by(mut self, outer: &Self) -> Self {
        let mut substitutions =
            Vec::with_capacity(outer.substitutions.len() + self.substitutions.len());
        substitutions.extend_from_slice(&outer.substitutions);
        let mut scope_starts = Vec::with_capacity(outer.substitution_scope_starts.len() + 1);
        scope_starts.extend_from_slice(&outer.substitution_scope_starts);
        scope_starts.push(substitutions.len());
        substitutions.append(&mut self.substitutions);
        self.substitutions = substitutions;
        self.substitution_scope_starts = scope_starts;
        let mut regions = Vec::with_capacity(outer.region_scopes.len() + self.region_scopes.len());
        regions.extend_from_slice(&outer.region_scopes);
        regions.append(&mut self.region_scopes);
        self.region_scopes = regions;
        self.argument_owner = outer.argument_owner;
        self
    }

    /// A retained service needs every declared parent application.
    /// Return missing declarations or incomplete argument frames to
    /// that producer instead of silently publishing a smaller graph.
    pub fn parent_scopes(&self, program: &'program TypedTrees) -> Result<Vec<Self>, &'static str> {
        let parents = program.trait_requirements(self.declaration);
        if parents.len() != self.declaration.requires.len() {
            return Err("applied trait lost its complete parent declaration span");
        }
        if parents.is_empty() && self.declaration.refines.is_none() {
            return Ok(Vec::new());
        }
        let mut result =
            Vec::with_capacity(parents.len() + usize::from(self.declaration.refines.is_some()));
        for parent in parents.iter().chain(self.declaration.refines.iter()) {
            result.push(self.parent_scope(program, parent)?);
        }
        Ok(result)
    }

    /// The base application of a transparent refinement, in this scope.
    pub fn refined_base_scope(
        &self,
        program: &'program TypedTrees,
        base: &super::TraitRequirement,
    ) -> Option<Self> {
        self.parent_scope(program, base).ok()
    }

    fn parent_scope(
        &self,
        program: &'program TypedTrees,
        parent: &super::TraitRequirement,
    ) -> Result<Self, &'static str> {
        let declaration = program
            .trait_definition_by_symbol(parent.symbol)
            .ok_or("applied trait parent has no exact declaration")?;
        let scope = Self::new(
            program,
            declaration,
            TraitApplicationArguments {
                lexical_owner: self.declaration.symbol,
                enclosing_data_applications: &[],
                arguments: program.type_reference_handles(parent.arguments),
                lifetimes: &parent.lifetime_arguments,
            },
        )
        .ok_or("applied trait parent has no complete type and lifetime application")?;
        Ok(scope.preceded_by(self))
    }

    /// Visit the complete applied inheritance graph or report its
    /// missing relationship. Parent formation has one owner.
    pub fn try_visit(
        &self,
        program: &'program TypedTrees,
        visit: &mut impl FnMut(&Self) -> Result<(), &'static str>,
    ) -> Result<(), &'static str> {
        fn walk<'p>(
            scope: &AppliedTraitScope<'p>,
            program: &'p TypedTrees,
            active: &mut Vec<SymbolHandle>,
            visit: &mut impl FnMut(&AppliedTraitScope<'p>) -> Result<(), &'static str>,
        ) -> Result<(), &'static str> {
            if active.contains(&scope.declaration.symbol) {
                return Err("applied trait traversal has an inherited declaration cycle");
            }
            active.push(scope.declaration.symbol);
            visit(scope)?;
            for parent in scope.parent_scopes(program)? {
                walk(&parent, program, active, visit)?;
            }
            active.pop();
            Ok(())
        }
        walk(self, program, &mut Vec::new(), visit)
    }

    pub fn visit(&self, program: &'program TypedTrees, visit: &mut impl FnMut(&Self)) {
        self.visit_inherited(program, &mut Vec::new(), visit, &mut |_| {});
    }

    pub fn visit_parents_first(
        &self,
        program: &'program TypedTrees,
        visit: &mut impl FnMut(&Self),
    ) {
        self.visit_inherited(program, &mut Vec::new(), &mut |_| {}, visit);
    }

    fn visit_inherited(
        &self,
        program: &'program TypedTrees,
        active: &mut Vec<SymbolHandle>,
        visit: &mut impl FnMut(&Self),
        after: &mut impl FnMut(&Self),
    ) {
        if active.contains(&self.declaration.symbol) {
            return;
        }
        active.push(self.declaration.symbol);
        visit(self);
        for parent in program
            .trait_requirements(self.declaration)
            .iter()
            .chain(self.declaration.refines.iter())
        {
            let Ok(scope) = self.parent_scope(program, parent) else {
                continue;
            };
            scope.visit_inherited(program, active, visit, after);
        }
        after(self);
        active.pop();
    }
}
