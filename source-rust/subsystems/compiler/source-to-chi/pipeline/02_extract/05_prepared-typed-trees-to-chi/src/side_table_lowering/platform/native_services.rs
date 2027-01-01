// Builds native boundary service facts, calling policy specs, and ABI
// signatures so Build capture and Product lowering commit to the same
// declaration while retaining all methods of a selected receiver.
use super::SyntaxTrees;
pub use chi_internal::handoff::{
    BoundaryRequirementKey, BoundaryServiceFact, DeclaredBoundaryMethod, NativeMethodDeclaration,
    NativeServiceAttachInput, NativeServicePolicyAttach, PhysicalArrivalScalar, complete_receiver,
};
use service_surface::{
    ServiceDomainMembership, ServiceMembershipProjection, ServiceMembershipSubject, ServiceMethod,
    ServiceSurface,
};
use symbol_resolved_trees::side_table::ResolvedSideTable;
use syntax_trees::DenseSyntaxIndex;
use syntax_trees::types::{TypeReferenceHandle, TypeReferenceNode};

fn runtime_parameters(
    syntax: &SyntaxTrees,
    parameters: arena::HandleSpan<syntax_trees::item::StateParameterHandle>,
) -> impl Iterator<Item = TypeReferenceHandle> {
    syntax
        .items
        .state_parameters(parameters)
        .iter()
        .map(|&handle| syntax.items.state_parameter(handle))
        .filter(|parameter| parameter.relevance != language_core::BindingRelevance::Erased)
        .map(|parameter| parameter.type_reference)
}

pub(super) fn declared_types(
    syntax: &SyntaxTrees,
    parameters: arena::HandleSpan<syntax_trees::item::StateParameterHandle>,
    result: TypeReferenceHandle,
) -> Result<(Vec<String>, Option<String>), &'static str> {
    let parameter_types = runtime_parameters(syntax, parameters)
        .map(|reference| declared_type(syntax, reference))
        .collect::<Result<Vec<_>, _>>()?;
    let result_type = result
        .is_valid()
        .then(|| declared_type(syntax, result))
        .transpose()?;
    Ok((parameter_types, result_type))
}

pub(super) fn declared_type(
    syntax: &SyntaxTrees,
    reference: TypeReferenceHandle,
) -> Result<String, &'static str> {
    if !reference.is_valid() {
        return Err("native requirement lost its declared type");
    }
    let nested = |reference| declared_type(syntax, reference);
    Ok(match syntax.type_references.type_reference(reference) {
        TypeReferenceNode::Named(name) => name.as_str(syntax).to_owned(),
        TypeReferenceNode::Reference {
            access,
            referee,
            lifetime,
        } => {
            let mode = match access {
                language_core::ReferenceAccess::Shared => "",
                language_core::ReferenceAccess::Mutable => "mutable ",
                language_core::ReferenceAccess::WriteOnly => "write ",
            };
            let lifetime = lifetime
                .as_ref()
                .map(|name| format!("{} ", name.as_str(syntax)))
                .unwrap_or_default();
            format!("@{lifetime}{mode}{}", nested(*referee)?)
        }
        TypeReferenceNode::Slice { element_type } => format!("[{}]", nested(*element_type)?),
        TypeReferenceNode::FixedArray {
            element_type,
            length,
        } => format!(
            "[{}; {}]",
            nested(*element_type)?,
            length.display_name(syntax)
        ),
        TypeReferenceNode::Generic {
            base_name,
            lifetime_arguments,
            arguments,
        } => {
            let mut names = lifetime_arguments
                .iter()
                .map(|name| name.as_str(syntax).to_owned())
                .collect::<Vec<_>>();
            for &argument in syntax.type_references.type_reference_handles(*arguments) {
                names.push(nested(argument)?);
            }
            format!("{}<{}>", base_name.as_str(syntax), names.join(", "))
        }
        TypeReferenceNode::Constrained {
            base_type,
            constraints,
        } => {
            let domains = syntax
                .type_references
                .constraints(*constraints)
                .iter()
                .map(|domain| domain.name.as_str(syntax))
                .collect::<Vec<_>>();
            format!("{} in {}", nested(*base_type)?, domains.join(" + "))
        }
        TypeReferenceNode::StaticSelection(selection)
        | TypeReferenceNode::ConstructorCarrier(selection) => {
            declared_static_argument(syntax, selection)?
        }
        TypeReferenceNode::ConstExpression(expression) if expression.is_valid() => {
            let syntax_trees::expression::ExpressionNode::Integer(literal) =
                syntax.expressions.expression(*expression)
            else {
                return Err("native requirement has an unsupported constant argument");
            };
            match literal.landing() {
                None => literal.to_string(),
                Some(landing)
                    if landing.domain == numerics::arithmetic::ArithmeticDomain::Exact =>
                {
                    format!("{literal}{}", landing.landed_type)
                }
                Some(_) => return Err("native requirement has a non-exact integer argument"),
            }
        }
        TypeReferenceNode::SomeOpening(name) => format!("some {}", name.as_str(syntax)),
        TypeReferenceNode::Unit => "unit".to_owned(),
        _ => return Err("native requirement has an unsupported declared type"),
    })
}

fn declared_static_argument(
    syntax: &SyntaxTrees,
    argument: &syntax_trees::expression::StaticMachineArgument,
) -> Result<String, &'static str> {
    if argument.type_reference.is_valid() {
        return declared_type(syntax, argument.type_reference);
    }
    if let Some(literal) = &argument.const_literal {
        return Ok(literal.canonical_spelling().as_str().to_owned());
    }
    if let Some(projection) = &argument.evidence_projection {
        return Ok(format!(
            "{}.{}",
            projection.term.as_str(syntax),
            projection.member.as_str(syntax)
        ));
    }
    let mut rendered = argument
        .path
        .iter()
        .map(|ident| ident.as_str(syntax))
        .collect::<Vec<_>>()
        .join("::");
    if let Some(application) = &argument.application {
        let mut items = application
            .lifetime_arguments
            .iter()
            .map(|name| name.as_str(syntax).to_owned())
            .collect::<Vec<_>>();
        for nested in application.arguments.iter() {
            items.push(declared_static_argument(syntax, nested)?);
        }
        if !items.is_empty() {
            rendered.push('<');
            rendered.push_str(&items.join(", "));
            rendered.push('>');
        }
        if application.member.is_valid()
            && let Some(member) = syntax.expressions.static_member(application.member)
        {
            rendered.push_str("::");
            rendered.push_str(&declared_static_argument(syntax, member)?);
        }
    }
    if rendered.is_empty() {
        return Err("native requirement has an empty static selection");
    }
    Ok(rendered)
}

use std::sync::Arc;
use symbol_resolved_trees::side_table::SymbolId;
use syntax_trees::item::StateSignatureHandle;

/// Local to one frozen syntax arena. Labels are only for publication.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BoundaryRequirement {
    pub owner: SymbolId, // Trait symbol owning this boundary method.
    pub signature: StateSignatureHandle,
}

impl BoundaryRequirement {
    pub const fn key(self) -> BoundaryRequirementKey {
        BoundaryRequirementKey::new(
            self.owner.raw(),
            self.signature.arena_index(),
            self.signature.generation(),
        )
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ClosedNativeSpecialization {
    pub requirement: BoundaryRequirement,
    pub const_overrides: Vec<(usize, u64)>,
}

fn classify_physical_arrival_storage(
    syntax: &SyntaxTrees,
    dense: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    typed: &typed_trees::side_table::TypedSideTable,
    type_id: typed_trees::side_table::TypeId,
) -> super::PhysicalArrivalStorage {
    use typed_trees::side_table::{
        REFERENCE_ACCESS_MUTABLE, REFERENCE_ACCESS_SHARED, TypeId, TypeKind,
    };

    let to_arrival_scalar = |candidate: TypeId| match candidate {
        TypeId::ADDRESS => Some(PhysicalArrivalScalar::Address),
        TypeId::I32 => Some(PhysicalArrivalScalar::I32),
        TypeId::I64 => Some(PhysicalArrivalScalar::I64),
        TypeId::U32 => Some(PhysicalArrivalScalar::U32),
        TypeId::U64 => Some(PhysicalArrivalScalar::U64),
        _ => None,
    };
    if let Some(scalar) = to_arrival_scalar(type_id) {
        return super::PhysicalArrivalStorage::Scalar(scalar);
    }
    let Some(row) = typed.type_pool.row(type_id) else {
        return super::PhysicalArrivalStorage::Unsupported;
    };
    if row.kind == TypeKind::Reference {
        let Some(referee) = TypeId::new(row.data_first) else {
            return super::PhysicalArrivalStorage::Unsupported;
        };
        if typed.type_pool.kind(referee) == Some(TypeKind::Slice) {
            return super::PhysicalArrivalStorage::Unsupported;
        }
        let access = match row.data_second {
            REFERENCE_ACCESS_SHARED => terminal_psi::StructuralAccess::SharedBorrow,
            REFERENCE_ACCESS_MUTABLE => terminal_psi::StructuralAccess::MutableBorrow,
            _ => terminal_psi::StructuralAccess::WriteOnlyBorrow,
        };
        return super::PhysicalArrivalStorage::ThinReference(access);
    }
    let mut current = type_id;
    for _ in 0..4 {
        let Some(current_row) = typed.type_pool.row(current) else {
            break;
        };
        if current_row.kind != TypeKind::Data {
            break;
        }
        let Some(data_sym) = SymbolId::new(current_row.data_first) else {
            break;
        };
        let Some(data_def) = syntax.root_item_handles().iter().find_map(|&handle| {
            let syntax_trees::item::Item::Data(def) = syntax.root_item(handle) else {
                return None;
            };
            (resolved.item_symbol(dense, handle) == Some(data_sym)).then_some(def)
        }) else {
            break;
        };
        if !data_def.type_parameters.is_empty() {
            break;
        }
        let mut sole_field = None;
        let mut valid_wrapper = true;
        for member in syntax.items.data_members(data_def.members) {
            match member {
                syntax_trees::item::DataMember::Field(field) => {
                    if field.relevance == language_core::BindingRelevance::Erased {
                        continue;
                    }
                    if sole_field.replace(field.type_reference).is_some() {
                        valid_wrapper = false;
                        break;
                    }
                }
                syntax_trees::item::DataMember::Variant(_)
                | syntax_trees::item::DataMember::Retired(_) => {
                    valid_wrapper = false;
                    break;
                }
            }
        }
        if !valid_wrapper {
            break;
        }
        let Some(field_ref) = sole_field else {
            break;
        };
        let Some(field_ty) = dense
            .type_reference_slot(field_ref)
            .and_then(|slot| typed.type_reference_type(slot))
        else {
            break;
        };
        if let Some(scalar) = to_arrival_scalar(field_ty) {
            return super::PhysicalArrivalStorage::TransparentScalar(scalar);
        }
        current = field_ty;
    }
    super::PhysicalArrivalStorage::Unsupported
}

pub trait DeclaredBoundaryMethodExt: Sized {
    fn physical_types(
        self,
        syntax: &SyntaxTrees,
        dense: &DenseSyntaxIndex,
        resolved: &ResolvedSideTable,
        typed: &typed_trees::side_table::TypedSideTable,
    ) -> Result<
        (
            Vec<super::PhysicalEntryType>,
            Option<super::PhysicalEntryType>,
        ),
        &'static str,
    >;

    fn requirement_identity_for_signature(
        syntax: &SyntaxTrees,
        definition: &syntax_trees::item::TraitDefinition,
        signature: syntax_trees::item::StateSignatureHandle,
        parameter_types: &[String],
    ) -> String;

    fn for_trait(
        syntax: &SyntaxTrees,
        owner: SymbolId,
        definition: &syntax_trees::item::TraitDefinition,
    ) -> Result<Vec<Self>, &'static str>;

    fn for_trait_with_parents(
        syntax: &SyntaxTrees,
        dense_index: &syntax_trees::DenseSyntaxIndex,
        resolved: &symbol_resolved_trees::side_table::ResolvedSideTable,
        owner: SymbolId,
        definition: &syntax_trees::item::TraitDefinition,
    ) -> Result<Vec<Self>, &'static str>;
}

impl DeclaredBoundaryMethodExt for DeclaredBoundaryMethod {
    /// Keep each published type identity paired with the canonical physical
    /// ABI storage of the same runtime formal. Erased parameters have no arrival storage.
    fn physical_types(
        self,
        syntax: &SyntaxTrees,
        dense: &DenseSyntaxIndex,
        resolved: &ResolvedSideTable,
        typed: &typed_trees::side_table::TypedSideTable,
    ) -> Result<
        (
            Vec<super::PhysicalEntryType>,
            Option<super::PhysicalEntryType>,
        ),
        &'static str,
    > {
        let declaration = syntax
            .items
            .state_signature(StateSignatureHandle::from_parts(
                self.requirement.signature_index,
                self.requirement.signature_generation,
            ));
        let entry_type = |name: Arc<str>, reference| {
            dense
                .type_reference_slot(reference)
                .and_then(|slot| typed.type_reference_type(slot))
                .map(|ty| super::PhysicalEntryType {
                    name: name.as_ref().to_owned(),
                    storage: classify_physical_arrival_storage(syntax, dense, resolved, typed, ty),
                })
                .ok_or("physical arrival lost its declared type")
        };
        let parameters = runtime_parameters(syntax, declaration.parameters);
        let mut names = self.parameter_types.into_iter();
        let types = parameters
            .map(|reference| {
                entry_type(
                    names.next().ok_or("physical arrival lost a parameter")?,
                    reference,
                )
            })
            .collect::<Result<Vec<_>, _>>()?;
        if names.next().is_some() {
            return Err("physical arrival has excess parameter types");
        }
        let result = self
            .result_type
            .map(|name| entry_type(name, declaration.return_type))
            .transpose()?;
        Ok((types, result))
    }

    fn requirement_identity_for_signature(
        syntax: &SyntaxTrees,
        definition: &syntax_trees::item::TraitDefinition,
        signature: syntax_trees::item::StateSignatureHandle,
        parameter_types: &[String],
    ) -> String {
        let owner_name = definition.name.as_str(syntax);
        let method_name = syntax.items.state_signature(signature).name.as_str(syntax);
        let overload_count = syntax
            .items
            .state_signatures(definition.machines)
            .iter()
            .filter(|&&other| {
                syntax.items.state_signature(other).name.as_str(syntax) == method_name
            })
            .count();
        if overload_count > 1 {
            format!(
                "{owner_name}::{method_name}({})",
                parameter_types.join(", ")
            )
        } else {
            format!("{owner_name}::{method_name}")
        }
    }

    fn for_trait(
        syntax: &SyntaxTrees,
        owner: SymbolId,
        definition: &syntax_trees::item::TraitDefinition,
    ) -> Result<Vec<Self>, &'static str> {
        let owner_name: Arc<str> = Arc::from(definition.name.as_str(syntax));
        syntax
            .items
            .state_signatures(definition.machines)
            .iter()
            .map(|&signature| {
                let requirement = BoundaryRequirement { owner, signature };
                let declaration = syntax.items.state_signature(signature);
                let method_name = declaration.name.as_str(syntax);
                let (parameter_types, result_type) =
                    declared_types(syntax, declaration.parameters, declaration.return_type)?;
                let requirement_name = DeclaredBoundaryMethod::requirement_identity_for_signature(
                    syntax,
                    definition,
                    signature,
                    &parameter_types,
                );
                Ok(DeclaredBoundaryMethod {
                    requirement: requirement.key(),
                    method_name: Arc::from(method_name),
                    requirement_owner: owner_name.clone(),
                    requirement_name: Arc::from(requirement_name),
                    parameter_types: parameter_types.into_iter().map(Arc::from).collect(),
                    result_type: result_type.map(Arc::from),
                })
            })
            .collect()
    }

    fn for_trait_with_parents(
        syntax: &SyntaxTrees,
        dense_index: &syntax_trees::DenseSyntaxIndex,
        resolved: &symbol_resolved_trees::side_table::ResolvedSideTable,
        owner: SymbolId,
        definition: &syntax_trees::item::TraitDefinition,
    ) -> Result<Vec<Self>, &'static str> {
        let mut visited = Vec::new();
        let mut methods = Vec::new();
        let mut trait_by_symbol = None;
        collect_trait_hierarchy(
            TraitMethodLookup {
                syntax,
                dense_index,
                resolved,
            },
            TraitSlot { owner, definition },
            TraitSlot { owner, definition },
            &mut trait_by_symbol,
            &mut visited,
            &mut methods,
        )?;
        Ok(methods)
    }
}

fn collect_trait_hierarchy(
    lookup: TraitMethodLookup<'_>,
    slot: TraitSlot<'_>,
    current: TraitSlot<'_>,
    trait_by_symbol: &mut Option<arena::FlatFnvMap<u32, syntax_trees::item::ItemHandle>>,
    visited: &mut Vec<SymbolId>,
    methods: &mut Vec<DeclaredBoundaryMethod>,
) -> Result<(), &'static str> {
    let TraitMethodLookup {
        syntax,
        dense_index,
        resolved,
    } = lookup;
    let TraitSlot {
        owner: slot_owner,
        definition: slot_definition,
    } = slot;
    let TraitSlot { owner, definition } = current;
    if visited.contains(&owner) {
        return Ok(());
    }
    visited.push(owner);
    let effective_owner = if definition.is_boundary {
        owner
    } else {
        slot_owner
    };
    let effective_owner_name: Arc<str> = Arc::from(if definition.is_boundary {
        definition.name.as_str(syntax)
    } else {
        slot_definition.name.as_str(syntax)
    });
    for mut method in DeclaredBoundaryMethod::for_trait(syntax, effective_owner, definition)? {
        if !definition.is_boundary {
            method.requirement_owner = effective_owner_name.clone();
        }
        if !methods
            .iter()
            .any(|existing| existing.requirement == method.requirement)
        {
            methods.push(method);
        }
    }
    let parents = syntax
        .type_references
        .type_reference_handles(definition.parents);
    if parents.is_empty() {
        return Ok(());
    }
    let trait_index = trait_by_symbol.get_or_insert_with(|| {
        let mut map = arena::FlatFnvMap::new();
        for &handle in syntax.root_item_handles() {
            if matches!(syntax.root_item(handle), syntax_trees::item::Item::Trait(_))
                && let Some(symbol) = resolved.item_symbol(dense_index, handle)
                && !map.contains_key(symbol.raw())
            {
                map.insert(symbol.raw(), handle);
            }
        }
        map
    });
    let mut parent_handles = Vec::with_capacity(parents.len());
    for &parent in parents {
        let Some(parent_symbol) = resolved.type_symbol(dense_index, parent) else {
            continue;
        };
        let Some(&parent_handle) = trait_index.get(parent_symbol.raw()) else {
            continue;
        };
        if resolved
            .calling_contracts
            .iter()
            .any(|(calling, _)| *calling == parent_symbol)
        {
            continue;
        }
        parent_handles.push((parent_symbol, parent_handle));
    }
    for (parent_symbol, parent_handle) in parent_handles {
        let syntax_trees::item::Item::Trait(parent_definition) = syntax.root_item(parent_handle)
        else {
            continue;
        };
        let next_slot = if parent_definition.is_boundary {
            TraitSlot {
                owner: parent_symbol,
                definition: parent_definition,
            }
        } else {
            slot
        };
        collect_trait_hierarchy(
            lookup,
            next_slot,
            TraitSlot {
                owner: parent_symbol,
                definition: parent_definition,
            },
            trait_by_symbol,
            visited,
            methods,
        )?;
    }
    Ok(())
}

#[derive(Clone, Copy)]
struct TraitMethodLookup<'a> {
    syntax: &'a SyntaxTrees,
    dense_index: &'a syntax_trees::DenseSyntaxIndex,
    resolved: &'a symbol_resolved_trees::side_table::ResolvedSideTable,
}

#[derive(Clone, Copy)]
struct TraitSlot<'a> {
    owner: SymbolId,
    definition: &'a syntax_trees::item::TraitDefinition,
}

pub fn boundary_service_fact_from_trait(
    syntax: &SyntaxTrees,
    dense: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    sources: &source_symbol_table::source_inputs::SourceMap,
    owner: SymbolId,
    definition: &syntax_trees::item::TraitDefinition,
) -> Result<BoundaryServiceFact, &'static str> {
    let (surface, methods) =
        service_surface_for_declaration(syntax, dense, resolved, sources, owner, definition)?;
    let declaring_package = sources
        .get(definition.name.source_span().source_id)
        .and_then(|file| file.package_identity);
    BoundaryServiceFact::from_parts(declaring_package, owner.raw(), methods, surface)
}

fn service_surface_for_declaration(
    syntax: &SyntaxTrees,
    dense: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    sources: &source_symbol_table::source_inputs::SourceMap,
    symbol: SymbolId,
    definition: &syntax_trees::item::TraitDefinition,
) -> Result<(ServiceSurface, Vec<NativeMethodDeclaration>), &'static str> {
    if !definition.is_boundary {
        return Err("native service must be a boundary trait");
    }
    let owner = definition.name.as_str(syntax);
    let source_id = definition.name.source_span().source_id;
    let source_file = sources.get(source_id);
    let has_generic_method = syntax
        .items
        .state_signatures(definition.machines)
        .iter()
        .any(|&sig| !syntax.items.state_signature(sig).type_parameters.is_empty());
    let canonical_owner_atom = has_generic_method
        .then(|| {
            use application_identity::type_identity::{
                encoding::{atom, byte_atom},
                vocabulary::OwnerForm,
            };
            let file = source_file?;
            if let Some(package) = file.package_identity {
                Some((
                    Some(package),
                    byte_atom(OwnerForm::Package, &package.digest()),
                ))
            } else if file.origin.is_toolchain() {
                Some((None, atom(OwnerForm::Toolchain, "")))
            } else {
                None
            }
        })
        .flatten();
    // A native service belongs to the declaring module, even when two
    // modules in one package expose identically spelled requirements.
    // Use the same source-relative path for Build capture and Product use.
    let module_path = if let Some(file) = source_file.filter(|file| !file.origin.is_toolchain()) {
        let filename = file
            .logical_filename()
            .map_err(|_| "native service has no logical filename")?;
        Some(format!("{filename}::{owner}"))
    } else {
        None
    };
    let canonical_trait_name = canonical_owner_atom.as_ref().map(|(_, owner_atom)| {
        use application_identity::type_identity::{
            encoding::{CoordinateTag as Tag, atom, compound},
            vocabulary::{Label, NameForm},
        };
        let owner_nominal = compound(
            NameForm::Nominal,
            [
                owner_atom.clone(),
                atom(Label::Path, module_path.as_deref().unwrap_or(owner)),
            ],
        );
        compound(
            Tag::TraitApplication,
            [
                atom(Tag::Declaration, &owner_nominal),
                compound(Tag::Arguments, std::iter::empty::<String>()),
                compound(Tag::Lifetimes, std::iter::empty::<String>()),
            ],
        )
    });
    // Keep the captured declaration commitment stable. The non-generic
    // application already includes the package in its qualified name.
    let mut surface = ServiceSurface::default();
    if let Some((package, _)) = canonical_owner_atom {
        surface.trait_package_identity = package;
    }
    let service_name = canonical_trait_name.or_else(|| {
        let path = module_path?;
        Some(match source_file?.package_identity {
            Some(package) => {
                application_identity::type_identity::package_declaration_identity(package, &path)
            }
            None => path,
        })
    });
    let surface_owner_text = service_name.as_deref().unwrap_or(owner);
    let trait_name = surface.identities.intern(surface_owner_text);
    surface.trait_name = trait_name;
    let mut content_projected_domains: Option<Vec<SymbolId>> = None;
    let declared = DeclaredBoundaryMethod::for_trait(syntax, symbol, definition)?;
    let mut methods = Vec::with_capacity(declared.len());
    for method in declared {
        let signature = syntax
            .items
            .state_signature(StateSignatureHandle::from_parts(
                method.requirement.signature_index,
                method.requirement.signature_generation,
            ));
        let domain_memberships = collect_method_domain_memberships(
            syntax,
            dense,
            resolved,
            sources,
            signature,
            &mut content_projected_domains,
        )?;
        let name = method.method_name;
        let requirement_name = if let Some((_, owner_atom)) = &canonical_owner_atom {
            use application_identity::type_identity::{
                encoding::{CoordinateTag as Tag, atom, compound},
                vocabulary::{Label, NameForm},
            };
            let method_nominal = compound(
                NameForm::Nominal,
                [
                    owner_atom.clone(),
                    atom(Label::Path, &method.requirement_name),
                ],
            );
            compound(
                Tag::NamedCallable,
                [
                    atom(Tag::Path, &method_nominal),
                    atom(Tag::Parameters, ""),
                    atom(Tag::ResultDispatch, ""),
                ],
            )
        } else {
            format!("{surface_owner_text}::{name}")
        };
        methods.push(NativeMethodDeclaration {
            signature_index: method.requirement.signature_index,
            signature_generation: method.requirement.signature_generation,
            path: method.requirement_name,
        });
        let requirement_identity = surface.identities.intern(&requirement_name);
        let parameters = method.parameter_types;
        let result = method.result_type;
        let declared_type_signature = service_surface::declared_type_signature(
            parameters.iter(),
            result.as_deref().unwrap_or("unit"),
        )?;
        let mut service_reach = Vec::new();
        for &reference in syntax
            .type_references
            .type_reference_handles(signature.service_reaches)
        {
            let path = declared_type(syntax, reference)?;
            if path != "none" {
                service_reach.push(path.into_boxed_str());
            }
        }
        service_reach.sort_unstable();
        service_reach.dedup();
        let completion = if owner == "ProcessExit"
            && name.as_ref() == "exit_process"
            && resolved.core_exit_sources.contains(&source_id)
        {
            semantic_vocabulary::BoundaryCompletion::External(
                semantic_vocabulary::ExternalCompletionKind::ProcessExit,
            )
        } else {
            semantic_vocabulary::BoundaryCompletion::NormalReturn
        };
        surface.methods.push(ServiceMethod {
            name: Box::from(name.as_ref()),
            requirement_owner: Box::from(surface_owner_text),
            requirement_identity,
            parameter_count: parameters.len(),
            parameter_type_identities: parameters
                .iter()
                .map(|text| surface.identities.intern(text))
                .collect(),
            has_result: result.is_some(),
            result_type_identity: result
                .as_deref()
                .map(|text| surface.identities.intern(text))
                .unwrap_or_default(),
            declared_type_signature,
            domain_memberships,
            service_reach,
            may_suspend: signature.suspends,
            may_block: signature.blocks,
            admitted_same_stack_bytes: signature.admitted_same_stack_bytes,
            terminates_guarantee: signature.terminates_guarantee,
            completion,
            ..Default::default()
        });
    }
    Ok((complete_receiver(surface)?, methods))
}

fn collect_method_domain_memberships(
    syntax: &SyntaxTrees,
    dense: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    _sources: &source_symbol_table::source_inputs::SourceMap,
    signature: &syntax_trees::item::StateSignature,
    content_projected_domains: &mut Option<Vec<SymbolId>>,
) -> Result<Vec<ServiceDomainMembership>, &'static str> {
    use syntax_trees::expression::{ExpressionHandle, ExpressionNode, UnaryOperator};
    use syntax_trees::item::{CapabilityContractKind, DomainDefinition, Item, ProofFact};

    let contracts = syntax.items.capability_contracts(signature.contracts);
    if contracts.is_empty() {
        return Ok(Vec::new());
    }
    let formal_names: Vec<&str> = syntax
        .items
        .state_parameters(signature.parameters)
        .iter()
        .map(|&handle| syntax.items.state_parameter(handle))
        .filter(|parameter| parameter.relevance != language_core::BindingRelevance::Erased)
        .map(|parameter| parameter.name.as_str(syntax))
        .collect();
    let mut memberships = Vec::new();
    for contract in contracts {
        let ensures = match contract.kind {
            CapabilityContractKind::Requires => false,
            CapabilityContractKind::Ensures => true,
            CapabilityContractKind::EnsuresForResultCase { .. }
            | CapabilityContractKind::Crashes { .. }
            | CapabilityContractKind::CallbackDelegation { .. } => continue,
        };
        for fact in syntax.items.proof_facts(contract.facts) {
            let (value_expression, domain_members, expression_handle) = match fact {
                ProofFact::Membership(membership) => (
                    membership.value,
                    syntax.items.identifier_path_members(membership.domain),
                    None,
                ),
                ProofFact::Expression(handle) => match syntax.expressions.expression(*handle) {
                    ExpressionNode::Membership(membership_handle) => {
                        let membership = syntax.expressions.membership(*membership_handle);
                        (
                            membership.value,
                            syntax
                                .expressions
                                .identifier_path_members(membership.domain),
                            Some(*handle),
                        )
                    }
                    ExpressionNode::Match(_)
                    | ExpressionNode::Block(_)
                    | ExpressionNode::SavedSubject(_)
                    | ExpressionNode::ArrayLiteral(_)
                    | ExpressionNode::Atomic(_)
                    | ExpressionNode::Binary(_)
                    | ExpressionNode::Boolean(_)
                    | ExpressionNode::Cast(_)
                    | ExpressionNode::Call(_)
                    | ExpressionNode::Float(_)
                    | ExpressionNode::UndeterminedNaN(_)
                    | ExpressionNode::Indexed(_)
                    | ExpressionNode::Integer(_)
                    | ExpressionNode::Member(_)
                    | ExpressionNode::Borrow(_)
                    | ExpressionNode::Name { .. }
                    | ExpressionNode::Range(_)
                    | ExpressionNode::RequirementBinding(_)
                    | ExpressionNode::StructLiteral(_)
                    | ExpressionNode::String(_)
                    | ExpressionNode::Unary(_)
                    | ExpressionNode::TypeExpression(_)
                    | ExpressionNode::ZeroValue(_) => continue,
                },
            };
            let Some((domain_symbol, domain_definition)) = resolve_domain_definition(
                syntax,
                dense,
                resolved,
                domain_members,
                expression_handle,
            ) else {
                continue;
            };
            let has_content_projection = if domain_definition.access_policy.is_some() {
                false
            } else {
                let projected = content_projected_domains.get_or_insert_with(|| {
                    syntax
                        .root_item_handles()
                        .iter()
                        .filter_map(|&item_handle| {
                            let Item::Machine(machine) = syntax.items.item(item_handle) else {
                                return None;
                            };
                            if !super::contracts::content::is_projection_in_resolved(
                                syntax, resolved, machine,
                            ) {
                                return None;
                            }
                            let machine_symbol = resolved.item_symbol(dense, item_handle)?;
                            resolved.attached_owner(machine_symbol)
                        })
                        .collect()
                });
                projected.contains(&domain_symbol)
            };
            if domain_definition.access_policy.is_none() && !has_content_projection {
                continue;
            }
            if !ensures
                && domain_definition.classification
                    == Some(language_core::DomainClassification::ProgressProfile)
            {
                continue;
            }
            let Some((subject, path)) =
                extract_membership_subject(syntax, &formal_names, value_expression, ensures)
            else {
                return Err("routed membership has no matching method input or normal result");
            };
            memberships.push(ServiceDomainMembership {
                subject,
                path,
                domain: Box::from(domain_definition.name.as_str(syntax)),
            });
        }
    }
    if memberships.len() > 1 {
        if !memberships.is_sorted() {
            memberships.sort_unstable();
        }
        memberships.dedup();
    }
    return Ok(memberships);

    fn resolve_domain_definition<'a>(
        syntax: &'a SyntaxTrees,
        dense: &DenseSyntaxIndex,
        resolved: &ResolvedSideTable,
        domain_members: &[syntax_trees::identifier::Identifier],
        expression_handle: Option<ExpressionHandle>,
    ) -> Option<(SymbolId, &'a DomainDefinition)> {
        let proof_symbol = domain_members
            .last()
            .and_then(|member| {
                let span = member.source_span();
                let mut matches = resolved
                    .proof_memberships
                    .iter()
                    .filter_map(|&(position, symbol)| (position == span).then_some(symbol));
                let selected = matches.next()?;
                matches.all(|symbol| symbol == selected).then_some(selected)
            })
            .or_else(|| {
                expression_handle.and_then(|handle| resolved.expression_symbol(dense, handle))
            });
        if let Some(symbol) = proof_symbol {
            for &item_handle in syntax.root_item_handles() {
                if resolved.item_symbol(dense, item_handle) == Some(symbol)
                    && let Item::Domain(domain_definition) = syntax.items.item(item_handle)
                {
                    return Some((symbol, domain_definition));
                }
            }
        }
        let full_name = domain_members
            .iter()
            .map(|ident| ident.as_str(syntax))
            .collect::<Vec<_>>()
            .join("::");
        let find_by_name = |candidate_name: &str| {
            let mut found = None;
            for &item_handle in syntax.root_item_handles() {
                let Item::Domain(domain_definition) = syntax.items.item(item_handle) else {
                    continue;
                };
                let Some(symbol) = resolved.item_symbol(dense, item_handle) else {
                    continue;
                };
                if domain_definition.name.as_str(syntax) == candidate_name
                    || resolved.domain_named(symbol.raw(), candidate_name)
                {
                    if found.is_some() {
                        return None;
                    }
                    found = Some((symbol, domain_definition));
                }
            }
            found
        };
        if let Some(found) = find_by_name(&full_name) {
            return Some(found);
        }
        if domain_members.len() >= 2 {
            let first = domain_members[0].as_str(syntax);
            if first.starts_with('|') && first.ends_with('|') {
                let unqualified = domain_members[1..]
                    .iter()
                    .map(|ident| ident.as_str(syntax))
                    .collect::<Vec<_>>()
                    .join("::");
                return find_by_name(&unqualified);
            }
        }
        None
    }

    fn extract_membership_subject(
        syntax: &SyntaxTrees,
        formal_names: &[&str],
        mut expression: ExpressionHandle,
        ensures: bool,
    ) -> Option<(ServiceMembershipSubject, Vec<ServiceMembershipProjection>)> {
        let mut reversed = Vec::new();
        loop {
            match syntax.expressions.expression(expression) {
                ExpressionNode::Member(member_handle) => {
                    let member = syntax.expressions.member(*member_handle);
                    reversed.push(ServiceMembershipProjection::Field(
                        member.member.as_str(syntax).into(),
                    ));
                    if let Some(case_variant) = member.case_variant.as_deref() {
                        reversed.push(ServiceMembershipProjection::Case(
                            case_variant.as_str(syntax).into(),
                        ));
                    }
                    expression = member.receiver;
                }
                ExpressionNode::Indexed(indexed) => {
                    let ExpressionNode::Integer(literal) =
                        syntax.expressions.expression(indexed.index)
                    else {
                        return None;
                    };
                    reversed.push(ServiceMembershipProjection::FixedIndex(
                        literal.value_u64()?,
                    ));
                    expression = indexed.collection;
                }
                ExpressionNode::Unary(unary) if unary.operator == UnaryOperator::Dereference => {
                    expression = unary.operand;
                }
                ExpressionNode::Name {
                    members,
                    application: None,
                } => {
                    let [ident] = syntax.expressions.identifier_path_members(*members) else {
                        return None;
                    };
                    let name = ident.as_str(syntax);
                    if reversed.len() > 1 {
                        reversed.reverse();
                    }
                    if ensures && name == "result" {
                        return Some((ServiceMembershipSubject::NormalResult, reversed));
                    }
                    let position = formal_names
                        .iter()
                        .position(|&formal| formal == name)
                        .and_then(|index| u32::try_from(index).ok())?;
                    let subject = if ensures {
                        ServiceMembershipSubject::NormalInput(position)
                    } else {
                        ServiceMembershipSubject::Input(position)
                    };
                    return Some((subject, reversed));
                }
                _ => return None,
            }
        }
    }
}

pub struct NativeServiceInput<'source> {
    pub service: &'source BoundaryServiceFact,
    pub selected: Vec<BoundaryRequirement>,
    pub policy: Option<SideTableCallingPolicySpec>,
    pub custody: semantic_vocabulary::compiler_evaluation::DeclarationCustody,
}

impl<'source> NativeServiceInput<'source> {
    pub fn to_attach_input(
        &self,
        sources: &source_symbol_table::source_inputs::SourceMap,
    ) -> NativeServiceAttachInput<'source> {
        NativeServiceAttachInput {
            service: self.service,
            selected: self.selected.iter().map(|req| req.key()).collect(),
            policy: self.policy.map(|spec| NativeServicePolicyAttach {
                policy_member_symbol: spec.policy_member_symbol.raw(),
                origin: spec.origin(sources),
            }),
            custody: self.custody,
        }
    }
}

/// Calling policy attached to a boundary trait via `Calling<Policy>` or
/// `Calling<GenericPolicy<...>>`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SideTableCallingPolicySpec {
    pub calling_trait: SymbolId,
    pub calling_span: source_text::SourceSpan,
    pub owner_trait_symbol: u32,
    pub policy_conformance_symbol: u32,
    pub policy_member_symbol: SymbolId,
    pub policy_argument: TypeReferenceHandle,
}

impl SideTableCallingPolicySpec {
    pub fn origin(
        &self,
        sources: &source_symbol_table::source_inputs::SourceMap,
    ) -> Option<terminal_check_tables::program::CallingOrigin> {
        let file = sources.file_at(self.calling_span)?;
        let location = diagnostics::resolve_line_column(&file.source, self.calling_span.span.start);
        Some(terminal_check_tables::program::CallingOrigin {
            calling_trait: symbols::SymbolHandle::from_parts(self.calling_trait.raw(), 1),
            span: self.calling_span,
            path: file.logical_filename().ok()?.into_boxed_str(),
            line: location.line,
            column: location.column,
        })
    }
}

/// Resolve a `Calling<Policy>` parent on a boundary trait, supporting both
/// monomorphic and generic `CallingPolicy` conformances.
pub fn calling_policy_spec_for_trait(
    syntax: &SyntaxTrees,
    dense_index: &syntax_trees::DenseSyntaxIndex,
    resolved: &symbol_resolved_trees::side_table::ResolvedSideTable,
    owner_trait_symbol: u32,
    definition: &syntax_trees::item::TraitDefinition,
) -> Result<Option<SideTableCallingPolicySpec>, &'static str> {
    use syntax_trees::item::{ConformanceMember, Item};
    let mut selected = None;
    for &parent in syntax
        .type_references
        .type_reference_handles(definition.parents)
    {
        let TypeReferenceNode::Generic {
            arguments,
            base_name,
            ..
        } = syntax.type_references.type_reference(parent)
        else {
            continue;
        };
        let calling_trait = resolved
            .type_symbol(dense_index, parent)
            .ok_or("native service lost its resolved parent")?;
        let Some(&(_, contract)) = resolved
            .calling_contracts
            .iter()
            .find(|(symbol, _)| *symbol == calling_trait)
        else {
            continue;
        };
        let contract = contract.ok_or("native Calling lost the policy formal contract")?;
        let &[argument] = syntax.type_references.type_reference_handles(*arguments) else {
            return Err("native Calling requires exactly one policy");
        };
        let owner = resolved
            .type_symbol(dense_index, argument)
            .ok_or("native Calling lost its resolved policy")?;
        let conformance = syntax
            .root_item_handles()
            .iter()
            .find_map(|&handle| {
                let Item::Conformance(conformance) = syntax.root_item(handle) else {
                    return None;
                };
                (resolved.item_symbol(dense_index, handle) == Some(owner)).then_some(conformance)
            })
            .ok_or("native Calling needs a concrete policy conformance")?;
        if resolved.conformance_trait(owner) != Some(contract) {
            return Err("native Calling requires a CallingPolicy conformance");
        }
        let [ConformanceMember::Machine(machine)] =
            syntax.items.conformance_members(conformance.members)
        else {
            return Err("native Calling requires one plan machine");
        };
        if machine.name.as_str(syntax) != "plan" || selected.is_some() {
            return Err("native Calling requires a unique plan machine");
        }
        let member_symbol = resolved
            .conformance_member_symbol(owner.raw(), 0)
            .ok_or("native Calling lost its plan declaration")?;
        selected = Some(SideTableCallingPolicySpec {
            calling_trait,
            calling_span: base_name.source_span(),
            owner_trait_symbol,
            policy_conformance_symbol: owner.raw(),
            policy_member_symbol: member_symbol,
            policy_argument: argument,
        });
    }
    Ok(selected)
}

/// Resolve the policy through the argument's declaration, including imported aliases.
/// A declared policy that cannot supply its plan must never regain the default ABI.
pub fn native_calling_policy(
    syntax: &SyntaxTrees,
    dense_index: &syntax_trees::DenseSyntaxIndex,
    resolved: &symbol_resolved_trees::side_table::ResolvedSideTable,
    definition: &syntax_trees::item::TraitDefinition,
) -> Result<Option<symbol_resolved_trees::side_table::SymbolId>, &'static str> {
    let Some(spec) = calling_policy_spec_for_trait(syntax, dense_index, resolved, 0, definition)?
    else {
        return Ok(None);
    };
    Ok(Some(spec.policy_member_symbol))
}

#[cfg(test)]
mod tests {
    use chi_to_lowered_program::PolicySignatureBuckets;
    use semantic_vocabulary::{CallingOperandKind, CallingSignatureId};

    fn attach_fixture(
        workers: usize,
        missing: bool,
    ) -> Result<terminal_psi::TerminalModule, &'static str> {
        use super::{BoundaryRequirement, NativeServiceInput, SymbolId, SyntaxTrees};
        use crate::side_table_lowering::{
            LoweredRequirement, SideTableLoweringRequest, populate_side_table_proof_scope,
            test_inputs::*,
        };
        use semantic_vocabulary::compiler_evaluation::DeclarationCustody;
        use syntax_trees::item::{Item, StateSignature};

        worker_budget::ExecutionBudget::with_workers(workers)
            .unwrap()
            .run(|| {
                let mut syntax = SyntaxTrees::new(source_text::SourceId(1));
                let (trait_item, signature) = push_single_signature_trait(
                    &mut syntax,
                    make_identifier("Clock", 1),
                    true,
                    StateSignature {
                        name: make_identifier("tick", 10),
                        ..Default::default()
                    },
                );
                let entry = push_machine(
                    &mut syntax,
                    public_machine(make_identifier("main", 24)),
                    arena::HandleSpan::empty(),
                    arena::Handle::invalid(),
                    arena::HandleSpan::empty(),
                );
                let mut bundle = SideTableBundle::new(&syntax, 16);
                let owner = SymbolId::new(1).unwrap();
                let main = SymbolId::new(2).unwrap();
                bundle.bind_items(&[(trait_item, owner), (entry, main)]);
                bundle.register_monomorphic(main);
                let lowered = bundle
                    .lower_compilation(&syntax, None, SideTableLoweringRequest::default())
                    .expect("lower clock");
                let mut elaboration = lowered.elaboration;
                let sources = source_symbol_table::source_inputs::SourceMap::default();
                let Item::Trait(definition) = syntax.root_item(trait_item) else {
                    panic!("expected Clock")
                };
                let service = super::boundary_service_fact_from_trait(
                    &syntax,
                    &bundle.dense_index,
                    &bundle.resolved,
                    &sources,
                    owner,
                    definition,
                )?;
                let requirement = BoundaryRequirement { owner, signature };
                let boundary = &elaboration.module.interfaces.boundary_machines[0];
                let binding = LoweredRequirement {
                    requirement: requirement.key(),
                    constants: Vec::new(),
                    callbacks: Vec::new(),
                    boundary: if missing {
                        semantic_vocabulary::BoundaryMachineId::new(u64::MAX).unwrap()
                    } else {
                        boundary.id
                    },
                    service: boundary.owning_service.unwrap(),
                };
                let custody = DeclarationCustody::UnownedUser;
                let input = NativeServiceInput {
                    service: &service,
                    selected: vec![requirement],
                    policy: None,
                    custody,
                };
                elaboration = super::super::test_attach_native_services(
                    elaboration,
                    &[binding],
                    &[input],
                    &lowered.extra_roots,
                    &sources,
                )?;
                assert_eq!(elaboration.module.interfaces.calling_signatures.len(), 1);
                // Cross chunk boundaries with forward calls and owned cleanup.
                let first = elaboration.module.machines[0].id;
                let last = semantic_vocabulary::MachineId::new(u64::MAX).unwrap();
                for number in 2..=128 {
                    let mut machine = elaboration.module.machines[0].clone();
                    machine.id = if number == 128 {
                        last
                    } else {
                        semantic_vocabulary::MachineId::new(number).unwrap()
                    };
                    if number % 2 == 0 {
                        machine.blocks[0].terminator = terminal_psi::Terminator::Jump {
                            edge: semantic_vocabulary::EdgeId::new(1).unwrap(),
                            target: machine.entry,
                            arguments: Default::default(),
                            erased_arguments: Default::default(),
                            erased_proof_arguments: Default::default(),
                            structural_arguments: Default::default(),
                            cleanup_actions: vec![
                                terminal_psi::TerminalAffineCleanupAction::InvokeOwned(
                                    terminal_psi::OwnedCleanupInvocation {
                                        subject: terminal_psi::StructuralArgument::whole(
                                            semantic_vocabulary::PlaceId::new(1).unwrap(),
                                            terminal_psi::StructuralAccess::Owned,
                                        ),
                                        structural_type:
                                            semantic_vocabulary::StructuralTypeId::new(1).unwrap(),
                                        cleanup_machine: first,
                                        claim_transfers: Vec::new(),
                                        requirement_obligations: Vec::new(),
                                    },
                                ),
                            ]
                            .into(),
                        };
                    } else {
                        machine.blocks[0].terminator = terminal_psi::Terminator::InvokeNoNormal {
                            edge: semantic_vocabulary::EdgeId::new(1).unwrap(),
                            static_reach_binding: None,
                            required_contract: None,
                            callee: last,
                            arguments: Default::default(),
                            erased_arguments: Default::default(),
                            erased_proof_arguments: Default::default(),
                            structural_arguments: Default::default(),
                            claim_transfers: Default::default(),
                            requirement_obligations: Default::default(),
                            crash_continuations: Default::default(),
                        };
                    }
                    elaboration.module.machines.push(machine);
                }
                populate_side_table_proof_scope(&mut elaboration, custody, None);
                let scope = &elaboration.module.scalars.scalar_applications.proof_scope;
                assert_eq!(scope.plan.machines.len(), 128);
                assert_eq!(scope.calls.calls.len(), 63);
                assert!(
                    scope
                        .calls
                        .calls
                        .iter()
                        .all(|(_, call)| call.callee.0 == 128)
                );
                assert_eq!(scope.calls.cleanup.len(), 64);
                assert!(scope.calls.cleanup.iter().all(|(_, target)| target.0 == 1));
                for (position, (_, header)) in scope.callable_headers.iter().take(128).enumerate() {
                    assert_eq!(
                        header
                            .compiler_evaluation
                            .as_ref()
                            .unwrap()
                            .local_terminates,
                        position % 2 == 0
                    );
                }
                Ok(elaboration.module)
            })
    }

    #[test]
    fn native_attachment_and_loop_proofs_preserve_worker_order() {
        assert_eq!(
            attach_fixture(1, false).unwrap(),
            attach_fixture(16, false).unwrap()
        );
    }

    #[test]
    fn missing_native_boundary_is_refused_in_both_budgets() {
        for workers in [1, 16] {
            assert_eq!(
                attach_fixture(workers, true).unwrap_err(),
                "missing selected native boundary"
            );
        }
    }

    #[test]
    fn qualification_preserves_exact_service_authority_and_rejects_collisions() {
        use chi_to_lowered_program::qualify_service_references;
        use semantic_vocabulary::SynchronousInvocation::{Parameter, Service};
        use service_surface::{ServiceMethod, ServiceReceiverApplication, ServiceSurface};
        use std::sync::Arc;

        let mut base = ServiceSurface::default();
        let bytes = base.identities.intern("Bytes");
        base.trait_name = bytes;
        base.receiver_applications.push(ServiceReceiverApplication {
            application: bytes,
            trait_name: bytes,
            trait_package_identity: None,
            argument_identities: Vec::new(),
            lifetime_argument_identities: Vec::new(),
            requirement_identities: Vec::new(),
        });
        base.methods.push(ServiceMethod {
            requirement_owner: "Bytes".into(),
            service_reach: vec!["Bytes".into(), "Other::Bytes".into()],
            synchronous_invocations: vec![Parameter(0), Service("Bytes".into())],
            ..Default::default()
        });
        let mut surface = Arc::new(base);
        let original = Arc::clone(&surface);
        qualify_service_references(&mut surface, "Bytes", "package::Bytes").unwrap();
        assert_eq!(surface.identity_text(surface.trait_name), "package::Bytes");
        assert_eq!(
            surface.identity_text(surface.receiver_applications[0].trait_name),
            "package::Bytes"
        );
        assert_eq!(
            surface.identity_text(surface.receiver_applications[0].application),
            "package::Bytes"
        );
        let method = &surface.methods[0];
        assert_eq!(&*method.requirement_owner, "package::Bytes");
        assert_eq!(
            method.service_reach,
            [Box::from("Other::Bytes"), Box::from("package::Bytes")]
        );
        assert_eq!(
            method.synchronous_invocations,
            [Parameter(0), Service("package::Bytes".into())]
        );
        assert_eq!(original.identity_text(original.trait_name), "Bytes");
        assert_eq!(&*original.methods[0].service_reach[0], "Bytes");
        assert!(
            qualify_service_references(&mut surface, "package::Bytes", "Other::Bytes").is_err()
        );
    }

    #[test]
    fn native_requirement_distinguishes_integer_arguments() {
        let mut syntax = super::SyntaxTrees::new(source_text::SourceId(1));
        for value in [3, 4] {
            let expression =
                syntax
                    .expressions
                    .insert(syntax_trees::expression::ExpressionNode::Integer(
                        numeric_literals::IntegerLiteral::from_value(value),
                    ));
            let reference = syntax
                .type_references
                .insert(super::TypeReferenceNode::ConstExpression(expression));
            assert_eq!(
                super::declared_type(&syntax, reference).unwrap(),
                value.to_string()
            );
        }
    }

    #[test]
    fn policy_signature_buckets_collect_sorted_dedup_per_service() {
        let sig_a = CallingSignatureId::for_application(
            "alpha",
            "ServiceA",
            std::iter::empty::<(u32, CallingOperandKind, &str)>(),
        );
        let sig_b = CallingSignatureId::for_application(
            "beta",
            "ServiceA",
            std::iter::empty::<(u32, CallingOperandKind, &str)>(),
        );
        let sig_c = CallingSignatureId::for_application(
            "gamma",
            "ServiceC",
            std::iter::empty::<(u32, CallingOperandKind, &str)>(),
        );

        let mut buckets = PolicySignatureBuckets::new(3);
        buckets.push(0, sig_b);
        buckets.push(2, sig_c);
        buckets.push(0, sig_a);
        buckets.push(0, sig_b);

        let mut expected_zero = vec![sig_a, sig_b];
        expected_zero.sort_unstable();
        assert_eq!(buckets.collect_sorted_dedup(0), expected_zero);
        assert!(buckets.collect_sorted_dedup(1).is_empty());
        assert_eq!(buckets.collect_sorted_dedup(2), vec![sig_c]);
    }
}
