// Builds native boundary service facts, calling policy specs, and ABI
// signatures so Build capture and Product lowering commit to the same
// declaration while retaining all methods of a selected receiver.
use super::{Elaboration, SyntaxTrees, ensure_side_table_structural_scalar};
use service_surface::{
    ServiceDomainMembership, ServiceMembershipProjection, ServiceMembershipSubject, ServiceMethod,
    ServiceReceiverApplication, ServiceSurface,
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

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ClosedNativeSpecialization {
    pub requirement: BoundaryRequirement,
    pub const_overrides: Vec<(usize, u64)>,
}

#[derive(Clone, Debug)]
pub struct LoweredRequirement {
    /// Closed operands keyed by their formal position, independent of display identities.
    pub constants: Vec<(usize, u64)>,
    pub callbacks: Vec<(usize, source_text::SourceSpan)>,
    pub requirement: BoundaryRequirement,
    pub boundary: semantic_vocabulary::BoundaryMachineId,
    pub service: semantic_vocabulary::ServiceId,
}

#[derive(Clone)]
pub struct DeclaredBoundaryMethod {
    pub requirement: BoundaryRequirement,
    pub method_name: Arc<str>,
    pub requirement_owner: Arc<str>,
    pub requirement_name: Arc<str>,
    pub parameter_types: Vec<Arc<str>>,
    pub result_type: Option<Arc<str>>,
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

    let is_supported_scalar = |candidate: TypeId| {
        matches!(
            candidate,
            TypeId::ADDRESS | TypeId::I32 | TypeId::I64 | TypeId::U32 | TypeId::U64
        )
    };
    if is_supported_scalar(type_id) {
        return super::PhysicalArrivalStorage::Scalar(type_id);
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
        if is_supported_scalar(field_ty) {
            return super::PhysicalArrivalStorage::TransparentScalar(field_ty);
        }
        current = field_ty;
    }
    super::PhysicalArrivalStorage::Unsupported
}

impl DeclaredBoundaryMethod {
    /// Keep each published type identity paired with the canonical physical
    /// ABI storage of the same runtime formal. Erased parameters have no arrival storage.
    pub fn physical_types(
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
        let declaration = syntax.items.state_signature(self.requirement.signature);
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

    pub(crate) fn requirement_identity_for_signature(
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

    pub fn for_trait(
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
                let requirement_name = Self::requirement_identity_for_signature(
                    syntax,
                    definition,
                    signature,
                    &parameter_types,
                );
                Ok(Self {
                    requirement,
                    method_name: Arc::from(method_name),
                    requirement_owner: owner_name.clone(),
                    requirement_name: Arc::from(requirement_name),
                    parameter_types: parameter_types.into_iter().map(Arc::from).collect(),
                    result_type: result_type.map(Arc::from),
                })
            })
            .collect()
    }

    pub fn for_trait_with_parents(
        syntax: &SyntaxTrees,
        dense_index: &syntax_trees::DenseSyntaxIndex,
        resolved: &symbol_resolved_trees::side_table::ResolvedSideTable,
        owner: SymbolId,
        definition: &syntax_trees::item::TraitDefinition,
    ) -> Result<Vec<Self>, &'static str> {
        let mut visited = Vec::new();
        let mut methods = Vec::new();
        let mut trait_by_symbol = None;
        Self::collect_trait_hierarchy(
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

    fn collect_trait_hierarchy(
        lookup: TraitMethodLookup<'_>,
        slot: TraitSlot<'_>,
        current: TraitSlot<'_>,
        trait_by_symbol: &mut Option<arena::FlatFnvMap<u32, syntax_trees::item::ItemHandle>>,
        visited: &mut Vec<SymbolId>,
        methods: &mut Vec<Self>,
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
        for mut method in Self::for_trait(syntax, effective_owner, definition)? {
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
            let syntax_trees::item::Item::Trait(parent_definition) =
                syntax.root_item(parent_handle)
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
            Self::collect_trait_hierarchy(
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

/// The path names the declared method, including any overload signature.
/// The service owner can instead be a complete trait application.
#[derive(Clone, Debug, PartialEq, Eq)]
struct NativeMethodDeclaration {
    signature: StateSignatureHandle,
    path: Arc<str>,
}

/// The receiver, complete method roster and commitment share one construction.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BoundaryServiceFact {
    // Publication needs the declaring package even when a non-generic
    // surface encodes its owner only in the qualified application name.
    declaring_package: Option<semantic_vocabulary::PackageKeyIdentity>,
    pub owner: SymbolId,
    methods: Vec<NativeMethodDeclaration>, // Parallel to `surface.methods` in declaration order.
    surface: Arc<ServiceSurface>,
    commitment: [u8; 32], // Non-zero `surface.declaration_commitment()`.
}

impl BoundaryServiceFact {
    pub fn new(
        syntax: &SyntaxTrees,
        dense: &DenseSyntaxIndex,
        resolved: &ResolvedSideTable,
        sources: &source_symbol_table::source_inputs::SourceMap,
        owner: SymbolId,
        definition: &syntax_trees::item::TraitDefinition,
    ) -> Result<Self, &'static str> {
        let (surface, methods) =
            service_surface_for_declaration(syntax, dense, resolved, sources, owner, definition)?;
        let commitment = surface.declaration_commitment();
        if commitment == [0; 32] {
            return Err("empty native service commitment");
        }
        Ok(Self {
            owner,
            declaring_package: sources
                .get(definition.name.source_span().source_id)
                .and_then(|file| file.package_identity),
            methods,
            surface: Arc::new(surface),
            commitment,
        })
    }

    pub fn name(&self) -> &str {
        self.surface.identity_text(self.surface.trait_name)
    }

    pub fn commitment(&self) -> [u8; 32] {
        self.commitment
    }

    /// Seal the exact applications selected by typed function-field locators
    /// before emitting any boundary, proof header or calling signature.
    pub fn with_applications(
        &self,
        applications: &[(BoundaryRequirement, String)],
    ) -> Result<Self, &'static str> {
        let mut surface = self.surface.as_ref().clone();
        for (requirement, application) in applications {
            let position = self
                .method_index(*requirement)
                .ok_or("native binding lost its requirement declaration")?;
            let method = surface
                .methods
                .get_mut(position)
                .ok_or("missing selected method")?;
            method.requirement_identity = surface.identities.intern(application);
        }
        surface.receiver_applications.clear();
        let surface = Arc::new(complete_receiver(surface)?);
        let commitment = surface.declaration_commitment();
        if commitment == [0; 32] {
            return Err("empty native service commitment");
        }
        Ok(Self {
            surface,
            commitment,
            ..self.clone()
        })
    }

    fn method_index(&self, requirement: BoundaryRequirement) -> Option<usize> {
        if requirement.owner != self.owner {
            return None;
        }
        self.methods
            .iter()
            .position(|method| method.signature == requirement.signature)
    }

    pub fn method(&self, requirement: BoundaryRequirement) -> Option<&ServiceMethod> {
        self.surface.methods.get(self.method_index(requirement)?)
    }

    pub fn identity(&self, requirement: BoundaryRequirement) -> Option<&str> {
        let method = self.method(requirement)?;
        Some(self.surface.identity_text(method.requirement_identity))
    }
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
        let signature = syntax.items.state_signature(method.requirement.signature);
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
            signature: method.requirement.signature,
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

pub fn complete_receiver(mut surface: ServiceSurface) -> Result<ServiceSurface, &'static str> {
    let trait_name = surface.trait_name;
    let trait_name_text = surface.identity_text(trait_name).to_owned();
    let mut requirement_identities = surface
        .methods
        .iter()
        .map(|method| method.requirement_identity)
        .collect::<Vec<_>>();
    requirement_identities.sort_unstable_by(|left, right| {
        surface
            .identity_text(*left)
            .cmp(surface.identity_text(*right))
    });
    requirement_identities.dedup();
    surface
        .receiver_applications
        .push(ServiceReceiverApplication {
            application: trait_name,
            trait_name,
            trait_package_identity: surface.trait_package_identity,
            argument_identities: Vec::new(),
            lifetime_argument_identities: Vec::new(),
            requirement_identities,
        });
    let mut parent_owners: Vec<Box<str>> = surface
        .methods
        .iter()
        .filter(|method| *method.requirement_owner != *trait_name_text)
        .map(|method| method.requirement_owner.clone())
        .collect();
    parent_owners.sort_unstable();
    parent_owners.dedup();
    for owner in parent_owners {
        let mut parent_reqs: Vec<_> = surface
            .methods
            .iter()
            .filter(|method| method.requirement_owner == owner)
            .map(|method| method.requirement_identity)
            .collect();
        parent_reqs.sort_unstable_by(|left, right| {
            surface
                .identity_text(*left)
                .cmp(surface.identity_text(*right))
        });
        parent_reqs.dedup();
        let owner_id = surface.identities.intern(&owner);
        surface
            .receiver_applications
            .push(ServiceReceiverApplication {
                application: owner_id,
                trait_name: owner_id,
                trait_package_identity: surface.trait_package_identity,
                argument_identities: Vec::new(),
                lifetime_argument_identities: Vec::new(),
                requirement_identities: parent_reqs,
            });
    }
    surface.validate_receiver_applications()?;
    Ok(surface)
}

pub struct NativeServiceInput<'source> {
    pub service: &'source BoundaryServiceFact,
    pub selected: Vec<BoundaryRequirement>,
    pub policy: Option<SideTableCallingPolicySpec>,
    pub custody: semantic_vocabulary::compiler_evaluation::DeclarationCustody,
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

fn ensure_boundary_scalar_storage(
    module: &mut terminal_psi::TerminalModule,
    identities: &mut terminal_psi::TerminalIdentityTableBuilder,
    scalar: semantic_vocabulary::ScalarType,
    missing_error: &'static str,
) -> Result<semantic_vocabulary::StructuralTypeId, &'static str> {
    let scalar_name = match scalar {
        semantic_vocabulary::ScalarType::Callable(contract_id) => {
            let identity = module
                .execution
                .callables
                .contract(contract_id)
                .ok_or(missing_error)?
                .identity;
            identities.text(identity).ok_or(missing_error)?.to_owned()
        }
        _ => terminal_semantics::calls::owned_activation::scalar_identity(scalar)
            .ok_or(missing_error)?,
    };
    Ok(ensure_side_table_structural_scalar(
        &mut module.types.structural_types,
        identities,
        scalar,
        &scalar_name,
    ))
}

pub(super) fn build_calling_abi_storage_from_boundary(
    module: &mut terminal_psi::TerminalModule,
    identities: &mut terminal_psi::TerminalIdentityTableBuilder,
    boundary: &terminal_psi::BoundaryMachineDeclaration,
) -> Result<terminal_psi::CallingAbiStorage, &'static str> {
    use semantic_vocabulary::NativeParameterId;
    use terminal_psi::{
        BoundaryMachineResult, BoundaryParameterKind, CallingAbiParameter, CallingAbiStorage,
        CallingRuntimeFormal, CallingSignatureTelescope, StructuralAccess,
    };
    let parameter_order = boundary.parameter_order.clone();
    let scalar_parameters = boundary.scalar_parameters.clone();
    let structural_parameters = boundary.structural_parameters.clone();
    let result = boundary.result.clone();
    let mut scalar_iter = scalar_parameters.into_iter();
    let mut structural_iter = structural_parameters.into_iter();
    let mut abi_parameters = Vec::with_capacity(parameter_order.len());
    let mut abi_formals = Vec::with_capacity(parameter_order.len());

    for (parameter_index, kind) in parameter_order.iter().enumerate() {
        match kind {
            BoundaryParameterKind::Scalar => {
                let Some(scalar) = scalar_iter.next() else {
                    return Err("native requirement lost ABI storage");
                };
                let structural_type = ensure_boundary_scalar_storage(
                    module,
                    identities,
                    scalar,
                    "missing native scalar type",
                )?;
                abi_parameters.push(CallingAbiParameter {
                    structural_type,
                    callback_backing: Some(structural_type),
                    access: StructuralAccess::Owned,
                });
            }
            BoundaryParameterKind::Structural => {
                let Some(parameter) = structural_iter.next() else {
                    return Err("native requirement lost ABI storage");
                };
                abi_parameters.push(CallingAbiParameter {
                    structural_type: parameter.structural_type,
                    callback_backing: Some(parameter.structural_type),
                    access: parameter.access,
                });
            }
        }
        abi_formals.push(CallingRuntimeFormal {
            identity: NativeParameterId::new((parameter_index as u64) + 1)
                .expect("nonzero native parameter id"),
            native_ordinal: parameter_index as u32,
        });
    }
    if scalar_iter.next().is_some() || structural_iter.next().is_some() {
        return Err("unclaimed native parameter storage");
    }
    let abi_result = match result {
        BoundaryMachineResult::Unit => None,
        BoundaryMachineResult::Scalar(qualified) => Some(ensure_boundary_scalar_storage(
            module,
            identities,
            qualified.scalar_type,
            "missing native scalar result",
        )?),
        BoundaryMachineResult::Structural(structural) => Some(structural.structural_type),
    };
    Ok(CallingAbiStorage {
        parameters: abi_parameters,
        result: abi_result,
        telescope: CallingSignatureTelescope {
            parameters: abi_formals,
            binders: Vec::new(),
            direct_callbacks: Vec::new(),
        },
    })
}

fn declaration_package(
    identities: &terminal_psi::TerminalIdentityTableBuilder,
    declaration: terminal_psi::TerminalIdentityIndex,
) -> Option<semantic_vocabulary::PackageKeyIdentity> {
    use application_identity::type_identity::{
        TypeIdentityPackageOwnerVisitor, TypeIdentityVisitError, visit_type_identity_package_owners,
    };
    struct SingleOwner {
        package: Option<semantic_vocabulary::PackageKeyIdentity>,
        depth: usize,
        remaining: usize,
    }
    impl TypeIdentityPackageOwnerVisitor for SingleOwner {
        fn enter(&mut self) -> Result<(), TypeIdentityVisitError> {
            if self.depth == 128 {
                return Err(TypeIdentityVisitError::ResourceLimitExceeded);
            }
            self.depth += 1;
            Ok(())
        }
        fn leave(&mut self) {
            self.depth -= 1;
        }
        fn reserve(&mut self, bytes: usize) -> Result<(), TypeIdentityVisitError> {
            self.remaining = self
                .remaining
                .checked_sub(bytes)
                .ok_or(TypeIdentityVisitError::ResourceLimitExceeded)?;
            Ok(())
        }
        fn package_owner(&mut self, digest: [u8; 32]) -> Result<(), TypeIdentityVisitError> {
            let package = semantic_vocabulary::PackageKeyIdentity::from_digest(digest)
                .ok_or(TypeIdentityVisitError::MalformedIdentity)?;
            if self.package.replace(package).is_some() {
                return Err(TypeIdentityVisitError::MalformedIdentity);
            }
            Ok(())
        }
        fn embedded_name(&mut self, _: &str) -> Result<(), TypeIdentityVisitError> {
            Err(TypeIdentityVisitError::MalformedIdentity)
        }
    }
    let text = identities.text(declaration)?;
    let mut visitor = SingleOwner {
        package: None,
        depth: 0,
        remaining: text.len(),
    };
    visit_type_identity_package_owners(text, &mut visitor).ok()?;
    visitor.package
}

// Only packages selected by native inputs can be queried. Assign their
// full digests compact slots, then count schemas per (application, package).
fn schema_package_slot(
    identities: &terminal_psi::TerminalIdentityTableBuilder,
    declaration: terminal_psi::TerminalIdentityIndex,
    packages: &[[u8; 32]],
) -> Option<u64> {
    if packages.is_empty() {
        return None;
    }
    let package = declaration_package(identities, declaration)?;
    packages
        .binary_search(&package.digest())
        .ok()
        .map(|slot| slot as u64)
}

fn count_schema_package(
    counts: &mut arena::FlatFnvMap<(u32, u64), usize>,
    application: terminal_psi::TerminalIdentityIndex,
    slot: Option<u64>,
) {
    if let Some(slot) = slot {
        let key = (application.0, slot);
        counts.insert(key, counts.get(key).copied().unwrap_or(0) + 1);
    }
}

// Qualification can move rows to a new application during attachment. Keep
// publication order in the tables and move only their scratch positions.
type ApplicationRows = arena::FlatFnvMap<u32, Vec<usize>>;

fn add_position<Key: arena::FnvKey>(
    rows: &mut arena::FlatFnvMap<Key, Vec<usize>>,
    key: Key,
    position: usize,
) {
    if let Some(positions) = rows.get_mut(key) {
        positions.push(position);
    } else {
        rows.insert(key, vec![position]);
    }
}

fn application_rows(
    applications: impl Iterator<Item = terminal_psi::TerminalIdentityIndex>,
) -> ApplicationRows {
    let mut rows = ApplicationRows::new();
    for (position, application) in applications.enumerate() {
        add_position(&mut rows, application.0, position);
    }
    rows
}

fn move_applications(
    rows: &mut ApplicationRows,
    previous: u32,
    qualified: u32,
    mut rename: impl FnMut(usize) -> bool,
) {
    let Some(positions) = rows.get_mut(previous) else {
        return;
    };
    for position in std::mem::take(positions) {
        let key = if rename(position) {
            qualified
        } else {
            previous
        };
        add_position(rows, key, position);
    }
}

// Hashes select candidates only. Qualification still compares the full name.
fn index_schema_references(
    rows: &mut arena::FlatFnvMap<u64, Vec<usize>>,
    position: usize,
    surface: &ServiceSurface,
) {
    let mut record =
        |name: &str| add_position(rows, arena::fnv1a_hash_bytes(name.as_bytes()), position);
    record(surface.identity_text(surface.trait_name));
    for receiver in &surface.receiver_applications {
        record(surface.identity_text(receiver.application));
        record(surface.identity_text(receiver.trait_name));
    }
    for method in &surface.methods {
        record(&method.requirement_owner);
        for name in &method.service_reach {
            record(name);
        }
        for invocation in &method.synchronous_invocations {
            if let semantic_vocabulary::SynchronousInvocation::Service(name) = invocation {
                record(name);
            }
        }
    }
}

pub fn attach_native_services(
    mut elaboration: Elaboration,
    lowered: &[LoweredRequirement],
    surfaces: &[NativeServiceInput<'_>],
    roots: &super::SideTableLoweredRoots,
    sources: &source_symbol_table::source_inputs::SourceMap,
) -> Result<Elaboration, &'static str> {
    if surfaces.is_empty() {
        return Ok(elaboration);
    }
    let static_conformances = &mut elaboration.static_conformances;
    let module = &mut elaboration.module;
    let mut identities = std::mem::take(&mut module.identities).into_builder();
    use semantic_vocabulary::{
        BoundaryRequirementKind, CallingDeclarationOwner, CallingSignatureId, NativeParameterId,
    };
    use terminal_psi::{
        BoundaryDeclarationRole, BoundaryMachineResult, BoundaryParameterKind,
        CallingAbiDeclaration, CallingAbiParameter, CallingAbiStorage, CallingRuntimeFormal,
        CallingSignatureDeclaration, CallingSignatureTelescope, CheckedBoundaryExecution,
        ServiceDeclaration, StructuralAccess, TerminalServiceSchema,
    };

    let mut updated_services = false;
    let mut updated_schemas = false;
    let mut updated_calling = false;
    use arena::FlatFnvMap;
    let interfaces = &module.interfaces;
    let mut boundaries: Vec<_> = interfaces
        .boundary_machines
        .iter()
        .enumerate()
        .map(|(slot, row)| (row.id, slot))
        .collect();
    boundaries.sort_unstable();
    let boundary_slot = |id| {
        let slot = boundaries.partition_point(|row| row.0 < id);
        boundaries
            .get(slot)
            .filter(|row| row.0 == id)
            .map(|row| row.1)
    };
    // Include future insertions without interning any names ahead of their
    // original publication point. Sparse service IDs never size the table.
    let mut service_ids: Vec<_> = interfaces
        .services
        .iter()
        .map(|row| row.id)
        .chain(lowered.iter().map(|row| row.service))
        .collect();
    service_ids.sort_unstable();
    service_ids.dedup();
    let mut services = vec![None; service_ids.len()];
    let mut owners = FlatFnvMap::new();
    for (position, service) in interfaces.services.iter().enumerate().rev() {
        services[service_ids
            .binary_search(&service.id)
            .expect("indexed service")] = Some(position);
        let (owner, count) = owners
            .get(service.identity.0)
            .copied()
            .unwrap_or((Some(service.id), 0usize));
        owners.insert(
            service.identity.0,
            (owner.filter(|id| *id == service.id), count + 1),
        );
    }
    let mut packages: Vec<_> = surfaces
        .iter()
        .filter_map(|input| {
            input
                .service
                .declaring_package
                .map(|package| package.digest())
        })
        .collect();
    packages.sort_unstable();
    packages.dedup();
    let mut package_counts = FlatFnvMap::new();
    let mut schema_packages = vec![None; interfaces.service_schemas.len()];
    let mut schemas = FlatFnvMap::new();
    let mut references = FlatFnvMap::new();
    for (position, schema) in interfaces.service_schemas.iter().enumerate().rev() {
        let package = schema_package_slot(&identities, schema.declaration, &packages);
        schema_packages[position] = package;
        count_schema_package(&mut package_counts, schema.application, package);
        schemas.insert((schema.declaration.0, schema.application.0), Some(position));
        index_schema_references(&mut references, position, &schema.surface);
    }
    let mut applications =
        application_rows(interfaces.service_schemas.iter().map(|row| row.application));
    let mut selections = application_rows(
        interfaces
            .provider_selections
            .iter()
            .map(|row| row.schema_application),
    );
    let mut exports = application_rows(
        interfaces
            .provider_exports
            .iter()
            .map(|row| row.schema_application),
    );
    let mut contracts = application_rows(
        interfaces
            .program_entry_contracts
            .iter()
            .map(|row| row.schema_application),
    );
    let mut conformances = FlatFnvMap::new();
    for (position, question) in static_conformances.iter().enumerate() {
        add_position(
            &mut conformances,
            arena::fnv1a_hash_bytes(question.application.as_bytes()),
            position,
        );
    }
    let mut qualified_provider_schemas = FlatFnvMap::new();
    let mut signatures = FlatFnvMap::new();
    let mut abis = FlatFnvMap::new();
    for row in &interfaces.calling_signatures {
        signatures.insert(row.boundary.get(), ());
    }
    for row in &interfaces.calling_abi_signatures {
        abis.insert(row.id.get(), ());
    }
    let requirement_key = |requirement: BoundaryRequirement| {
        (
            requirement.owner.raw(),
            (u64::from(requirement.signature.generation()) << 32)
                | u64::from(requirement.signature.arena_index()),
        )
    };
    let mut receivers = FlatFnvMap::new();
    let mut methods = FlatFnvMap::new();
    for (service_index, input) in surfaces.iter().enumerate() {
        for &requirement in &input.selected {
            let key = requirement_key(requirement);
            if let Some(receiver) = receivers.get_mut(key) {
                if *receiver != Some(service_index) {
                    *receiver = None;
                }
            } else {
                receivers.insert(key, Some(service_index));
            }
        }
        for (position, method) in input.service.methods.iter().enumerate().rev() {
            let signature = requirement_key(BoundaryRequirement {
                owner: input.service.owner,
                signature: method.signature,
            })
            .1;
            methods.insert((service_index as u64, signature), position);
        }
    }
    let mut policy_signatures = PolicySignatureBuckets::new(surfaces.len());
    for binding in lowered {
        let key = requirement_key(binding.requirement);
        let Some(&receiver) = receivers.get(key) else {
            continue;
        };
        let service_index = receiver.ok_or("native requirement has competing receivers")?;
        let input = &surfaces[service_index];
        let service = input.service;
        let &method_index = methods
            .get((service_index as u64, key.1))
            .filter(|_| binding.requirement.owner == service.owner)
            .ok_or("missing native method declaration")?;
        let surface = &service.surface;
        let method = surface
            .methods
            .get(method_index)
            .ok_or("missing native service method")?;
        let owner_name = surface.identity_text(surface.trait_name);
        let requirement_text = surface.identity_text(method.requirement_identity);
        let boundary_id = binding.boundary;
        let boundary_index =
            boundary_slot(boundary_id).ok_or("missing selected native boundary")?;
        let boundary = &module.interfaces.boundary_machines[boundary_index];
        let declaration = boundary
            .declaration
            .as_ref()
            .ok_or("missing native declaration")?;
        if boundary.kind != BoundaryRequirementKind::Trait
            || boundary.role != BoundaryDeclarationRole::Callable
            || boundary.numeric_intrinsic.is_some()
            || boundary
                .owning_service
                .is_some_and(|existing| existing != binding.service)
            || declaration.execution != CheckedBoundaryExecution::Provider
            || declaration.method_arguments.is_empty()
                != declaration.source.specialization.is_none()
        {
            return Err("invalid selected native boundary");
        }
        let owner_declaration = boundary.owner.identity();
        let parameter_order = boundary.parameter_order.clone();
        let scalar_parameters = boundary.scalar_parameters.clone();
        let structural_parameters = boundary.structural_parameters.clone();
        let result = boundary.result.clone();
        if method.parameter_count != parameter_order.len()
            || method.has_result == matches!(result, BoundaryMachineResult::Unit)
        {
            return Err("native declaration and lowered signature disagree");
        }
        let service_identity = identities.intern(owner_name);
        let service_id = binding.service;
        let (owner, count) = owners.get(service_identity.0).copied().unwrap_or((None, 0));
        if count > 0 && owner != Some(service_id) {
            return Err("different native services share a publication identity");
        }
        let service_slot = service_ids
            .binary_search(&service_id)
            .expect("indexed binding");
        if let Some(position) = services[service_slot] {
            let existing = &mut module.interfaces.services[position];
            if existing.identity != service_identity {
                let previous = existing.identity;
                existing.identity = service_identity;
                if owners.get(previous.0) != Some(&(Some(service_id), 1)) {
                    return Err("ambiguous service identity before native qualification");
                }
                owners.insert(previous.0, (None, 0));
                owners.insert(service_identity.0, (Some(service_id), count + 1));
                let previous_name = identities
                    .text(previous)
                    .ok_or("missing service identity")?;
                let old_key = arena::fnv1a_hash_bytes(previous_name.as_bytes());
                let new_key = arena::fnv1a_hash_bytes(owner_name.as_bytes());
                let mut affected = references.get(old_key).cloned().unwrap_or_default();
                if let Some(rows) = applications.get(previous.0) {
                    affected.extend_from_slice(rows);
                }
                affected.sort_unstable();
                affected.dedup();
                let mut renamed = FlatFnvMap::new();
                for position in affected {
                    let schema = &mut module.interfaces.service_schemas[position];
                    qualify_service_references(&mut schema.surface, previous_name, owner_name)?;
                    add_position(&mut references, new_key, position);
                    if schema.application == previous
                        && schema.surface.root_application_identity() == Some(owner_name)
                    {
                        if let Some(slot) = schema_packages[position] {
                            *package_counts
                                .get_mut((previous.0, slot))
                                .expect("indexed package") -= 1;
                            count_schema_package(&mut package_counts, service_identity, Some(slot));
                        }
                        schema.application = service_identity;
                        updated_schemas = true;
                        renamed.insert(schema.declaration.0, ());
                        let key = (schema.declaration.0, service_identity.0);
                        qualified_provider_schemas.insert(key, ());
                        let first = schemas
                            .get(key)
                            .copied()
                            .flatten()
                            .map_or(position, |old| old.min(position));
                        schemas.insert(key, Some(first));
                        schemas.insert((schema.declaration.0, previous.0), None);
                    }
                }
                if !renamed.is_empty() {
                    move_applications(
                        &mut applications,
                        previous.0,
                        service_identity.0,
                        |position| {
                            let schema = &module.interfaces.service_schemas[position];
                            if schema.application == previous {
                                let key = (schema.declaration.0, previous.0);
                                if schemas
                                    .get(key)
                                    .copied()
                                    .flatten()
                                    .is_none_or(|old| old > position)
                                {
                                    schemas.insert(key, Some(position));
                                }
                                false
                            } else {
                                true
                            }
                        },
                    );
                    move_applications(
                        &mut selections,
                        previous.0,
                        service_identity.0,
                        |position| {
                            let row = &mut module.interfaces.provider_selections[position];
                            if renamed.contains_key(row.schema_declaration.0) {
                                row.schema_application = service_identity;
                                true
                            } else {
                                false
                            }
                        },
                    );
                    move_applications(&mut exports, previous.0, service_identity.0, |position| {
                        let row = &mut module.interfaces.provider_exports[position];
                        if renamed.contains_key(row.schema_declaration.0) {
                            row.schema_application = service_identity;
                            true
                        } else {
                            false
                        }
                    });
                    move_applications(&mut contracts, previous.0, service_identity.0, |position| {
                        let row = &mut module.interfaces.program_entry_contracts[position];
                        if renamed.contains_key(row.schema_declaration.0) {
                            row.schema_application = service_identity;
                            true
                        } else {
                            false
                        }
                    });
                    if let Some(rows) = conformances.get_mut(old_key) {
                        for position in std::mem::take(rows) {
                            let question = &mut static_conformances[position];
                            if question.application.as_ref() == previous_name
                                && question.provider.as_ref().is_some_and(|provider| {
                                    boundary_slot(provider.boundary).is_some_and(|slot| {
                                        let boundary = &module.interfaces.boundary_machines[slot];
                                        boundary.owning_service == Some(service_id)
                                            || renamed.contains_key(boundary.owner.identity().0)
                                    })
                                })
                            {
                                question.application = Box::from(owner_name);
                                add_position(&mut conformances, new_key, position);
                            } else {
                                add_position(&mut conformances, old_key, position);
                            }
                        }
                    }
                }
            }
        } else {
            services[service_slot] = Some(module.interfaces.services.len());
            owners.insert(service_identity.0, (Some(service_id), count + 1));
            module.interfaces.services.push(ServiceDeclaration {
                id: service_id,
                identity: service_identity,
                parents: Vec::new(),
            });
            updated_services = true;
        }
        module.interfaces.boundary_machines[boundary_index].owning_service = Some(service_id);
        let declaration = module.interfaces.boundary_machines[boundary_index]
            .declaration
            .as_mut()
            .ok_or("missing native declaration")?;
        declaration.service_declaration = service.commitment();
        if declaration.source.specialization.is_none()
            && let Some(operands) = roots.specialized_boundary_operands(boundary_id)
            && !operands.is_empty()
        {
            use application_identity::{
                conformance_identity::{
                    MachineOperandSelectionIdentity, requirement_application_commitment,
                },
                type_identity::{
                    encoding::{
                        CoordinateTag as Tag, atom, byte_atom, callable_declaration_path, compound,
                    },
                    package_declaration_identity,
                    vocabulary::{Label, NameForm, OwnerForm},
                },
            };
            let source_file = roots
                .boundary_source(boundary_id)
                .and_then(|source_id| sources.get(source_id));
            let owner_atom = if let Some(package) = surface
                .trait_package_identity
                .or_else(|| source_file.and_then(|file| file.package_identity))
            {
                Some((
                    Some(package),
                    byte_atom(OwnerForm::Package, &package.digest()),
                ))
            } else if source_file.is_some_and(|file| file.origin.is_toolchain()) {
                Some((None, atom(OwnerForm::Toolchain, "")))
            } else {
                None
            };
            if let Some((package, owner_atom)) = owner_atom {
                let raw_path = &service.methods[method_index].path;
                let method_nominal_text =
                    compound(NameForm::Nominal, [owner_atom, atom(Label::Path, raw_path)]);
                let declared_path = callable_declaration_path(raw_path, requirement_text);
                let template_semantic_text = match package {
                    Some(package) => package_declaration_identity(package, &declared_path),
                    None => format!("toolchain::{declared_path}"),
                };
                let mut commitment_arguments = Vec::with_capacity(operands.len());
                let mut method_arguments = Vec::with_capacity(operands.len());
                let mut parameter_entries = Vec::with_capacity(operands.len());
                let mut raw_operand_texts = Vec::with_capacity(operands.len());
                for (kind, operand_text) in operands {
                    let operand_id = identities.intern(operand_text);
                    let operand_owned = operand_text.as_ref().to_owned();
                    match kind {
                        semantic_vocabulary::CallingOperandKind::Const => {
                            commitment_arguments.push(MachineOperandSelectionIdentity::Const(
                                std::sync::Arc::clone(operand_text),
                            ));
                            method_arguments
                                .push(terminal_psi::ClosedReachArgument::Const(operand_id));
                            parameter_entries.push(compound(
                                Tag::Parameter,
                                [atom(Label::Kind, "const"), operand_owned.clone()],
                            ));
                        }
                        semantic_vocabulary::CallingOperandKind::Type => {
                            commitment_arguments.push(MachineOperandSelectionIdentity::Type(
                                std::sync::Arc::clone(operand_text),
                            ));
                            method_arguments
                                .push(terminal_psi::ClosedReachArgument::Type(operand_id));
                            parameter_entries.push(compound(
                                Tag::Parameter,
                                [atom(Label::Kind, "type"), operand_owned.clone()],
                            ));
                        }
                        _ => return Err("unsupported specialized native boundary operand"),
                    }
                    raw_operand_texts.push(operand_owned);
                }
                let commitment =
                    requirement_application_commitment(requirement_text, &commitment_arguments)
                        .map_err(|_| "invalid native specialization commitment")?;
                let closed_semantic = compound(
                    Tag::ClosedRequirement,
                    [
                        atom(Tag::Template, &template_semantic_text),
                        atom(Tag::TraitApplication, owner_name),
                        compound(Tag::LocalArguments, parameter_entries),
                    ],
                );
                let closed_parameters = compound(
                    Tag::ClosedRequirement,
                    [
                        atom(Tag::Template, requirement_text),
                        atom(Tag::TraitApplication, owner_name),
                        compound(Tag::LocalArguments, raw_operand_texts),
                        atom(Tag::Parameters, ""),
                    ],
                );
                let closed_callable = compound(
                    Tag::NamedCallable,
                    [
                        atom(Tag::Path, &method_nominal_text),
                        atom(Tag::Parameters, &closed_parameters),
                        atom(Tag::ResultDispatch, ""),
                    ],
                );
                let closed_callable_id = identities.intern(&closed_callable);
                let method_nominal_id = terminal_psi::NominalDeclarationIdentity::new(
                    identities.intern(&method_nominal_text),
                );
                declaration.method_arguments = method_arguments;
                declaration.source.callable = closed_callable_id;
                declaration.source.semantic_declaration = identities.intern(&closed_semantic);
                declaration.source.specialization =
                    Some(terminal_psi::CheckedMachineSpecialization {
                        capture: None,
                        template: method_nominal_id.clone(),
                        template_entry: method_nominal_id,
                        template_callable: identities.intern(requirement_text),
                        template_semantic_declaration: identities.intern(&template_semantic_text),
                        commitment,
                    });
                let previous_identity =
                    module.interfaces.boundary_machines[boundary_index].identity;
                module.interfaces.boundary_machines[boundary_index].identity = closed_callable_id;
                rewrite_boundary_requirement_identity(
                    module,
                    previous_identity,
                    closed_callable_id,
                );
            }
        } else if declaration.source.specialization.is_none() {
            let canonical_callable = match roots
                .application_ordinal(binding.requirement, boundary_id)
            {
                Some(ordinal) => std::borrow::Cow::Owned(format!("{requirement_text}#{ordinal}")),
                None => std::borrow::Cow::Borrowed(requirement_text),
            };
            if identities.text(declaration.source.callable) != Some(canonical_callable.as_ref()) {
                let canonical_callable_id = identities.intern(canonical_callable.as_ref());
                declaration.source.callable = canonical_callable_id;
                let previous_identity =
                    module.interfaces.boundary_machines[boundary_index].identity;
                module.interfaces.boundary_machines[boundary_index].identity =
                    canonical_callable_id;
                rewrite_boundary_requirement_identity(
                    module,
                    previous_identity,
                    canonical_callable_id,
                );
            }
        }
        let declaration = module.interfaces.boundary_machines[boundary_index]
            .declaration
            .as_ref()
            .ok_or("missing native declaration")?;
        let schema_key = (owner_declaration.0, service_identity.0);
        if let Some(position) = schemas.get(schema_key).copied().flatten() {
            let existing = &module.interfaces.service_schemas[position];
            let qualified_same_trait =
                qualified_provider_schemas.contains_key(schema_key)
                    && existing.surface.methods.len() == surface.methods.len()
                    && existing.surface.methods.iter().zip(&surface.methods).all(
                        |(left, right)| {
                            left.name == right.name
                                && left.requirement_owner_package_identity
                                    == right.requirement_owner_package_identity
                                && left.parameter_count == right.parameter_count
                                && left.has_result == right.has_result
                                && left.declared_type_signature == right.declared_type_signature
                        },
                    );
            if !Arc::ptr_eq(&existing.surface, surface) && !qualified_same_trait {
                return Err("competing native service declarations");
            }
        } else {
            let package = schema_package_slot(&identities, owner_declaration, &packages);
            schema_packages.push(package);
            count_schema_package(&mut package_counts, service_identity, package);
            let position = module.interfaces.service_schemas.len();
            schemas.insert((owner_declaration.0, service_identity.0), Some(position));
            add_position(&mut applications, service_identity.0, position);
            index_schema_references(&mut references, position, surface);
            module
                .interfaces
                .service_schemas
                .push(TerminalServiceSchema {
                    declaration: owner_declaration,
                    application: service_identity,
                    surface: Arc::clone(surface),
                });
            updated_schemas = true;
        }
        if let Some(pkg) = service.declaring_package
            && package_counts
                .get((
                    service_identity.0,
                    packages
                        .binary_search(&pkg.digest())
                        .expect("indexed package") as u64,
                ))
                .copied()
                .unwrap_or(0)
                == 0
        {
            use application_identity::type_identity::encoding::{
                CoordinateTag, atom, byte_atom, compound,
            };
            use application_identity::type_identity::vocabulary::{NameForm, OwnerForm};
            let canonical_declaration = identities.intern(&compound(
                NameForm::Nominal,
                [
                    byte_atom(OwnerForm::Package, &pkg.digest()),
                    atom(CoordinateTag::Path, owner_name),
                ],
            ));
            if canonical_declaration != owner_declaration
                && schemas
                    .get((canonical_declaration.0, service_identity.0))
                    .copied()
                    .flatten()
                    .is_none()
            {
                let package = schema_package_slot(&identities, canonical_declaration, &packages);
                schema_packages.push(package);
                count_schema_package(&mut package_counts, service_identity, package);
                let position = module.interfaces.service_schemas.len();
                schemas.insert(
                    (canonical_declaration.0, service_identity.0),
                    Some(position),
                );
                add_position(&mut applications, service_identity.0, position);
                index_schema_references(&mut references, position, surface);
                module
                    .interfaces
                    .service_schemas
                    .push(TerminalServiceSchema {
                        declaration: canonical_declaration,
                        application: service_identity,
                        surface: Arc::clone(surface),
                    });
                updated_schemas = true;
            }
        }
        let (abi_requirement_text, abi_static_operands): (
            String,
            Vec<(
                u32,
                semantic_vocabulary::CallingOperandKind,
                terminal_psi::TerminalIdentityIndex,
                String,
            )>,
        ) = {
            let decl = &declaration;
            let req = decl
                .source
                .specialization
                .as_ref()
                .and_then(|app| identities.text(app.template_callable))
                .or_else(|| identities.text(decl.source.callable))
                .unwrap_or(requirement_text)
                .to_owned();
            let mut ops = Vec::with_capacity(decl.method_arguments.len());
            for (ordinal, argument) in decl.method_arguments.iter().enumerate() {
                let (kind, identity_index) = match argument {
                    terminal_psi::ClosedReachArgument::Type(index) => {
                        (semantic_vocabulary::CallingOperandKind::Type, *index)
                    }
                    terminal_psi::ClosedReachArgument::Const(index) => {
                        (semantic_vocabulary::CallingOperandKind::Const, *index)
                    }
                    terminal_psi::ClosedReachArgument::Conformance { identity, .. } => (
                        semantic_vocabulary::CallingOperandKind::Implementation,
                        *identity,
                    ),
                    terminal_psi::ClosedReachArgument::Machine { identity, .. } => {
                        (semantic_vocabulary::CallingOperandKind::Machine, *identity)
                    }
                    terminal_psi::ClosedReachArgument::Proposition(_) => continue,
                };
                if let Some(text) = identities.text(identity_index) {
                    ops.push((ordinal as u32, kind, identity_index, text.to_owned()));
                }
            }
            (req, ops)
        };
        let abi_id = CallingSignatureId::for_application(
            &abi_requirement_text,
            owner_name,
            abi_static_operands
                .iter()
                .map(|(ordinal, kind, _, text)| (*ordinal, *kind, text.as_str())),
        );
        if input.policy.is_some() {
            policy_signatures.push(service_index, abi_id);
        }
        let registrar_callbacks = roots.native_callbacks_for_registrar(boundary_id);
        for callback in &registrar_callbacks {
            if signatures
                .insert(callback.inbound_boundary.get(), ())
                .is_some()
            {
                continue;
            }
            let position = boundary_slot(callback.inbound_boundary)
                .ok_or("default calling convention lost its boundary")?;
            let snapshot = module.interfaces.boundary_machines[position].clone();
            append_default_calling_abi(
                module,
                &mut identities,
                &snapshot,
                &callback.inbound_owner_name,
                |_, id| abis.insert(id.get(), ()).is_none(),
            )?;
        }
        if abis.insert(abi_id.get(), ()).is_none() {
            let mut abi_binders = Vec::with_capacity(registrar_callbacks.len());
            let mut abi_direct_callbacks = Vec::with_capacity(registrar_callbacks.len());
            let mut occupied_callback_ordinals = Vec::with_capacity(registrar_callbacks.len());
            for callback in &registrar_callbacks {
                let inbound_row = boundary_slot(callback.inbound_boundary)
                    .map(|position| &module.interfaces.boundary_machines[position])
                    .ok_or("native callback lost its inbound boundary")?;
                let inbound_req_text = identities
                    .text(inbound_row.identity)
                    .filter(|text| !text.is_empty())
                    .ok_or("native callback lost its requirement identity")?
                    .to_owned();
                let inbound_req_id =
                    semantic_vocabulary::callback_requirement_id(&inbound_req_text);
                let inbound_req_index = identities.intern(&inbound_req_text);
                if !abi_binders
                    .iter()
                    .any(|existing: &terminal_psi::CallingCallbackBinder| {
                        existing.binder == callback.binder_id
                    })
                {
                    abi_binders.push(terminal_psi::CallingCallbackBinder {
                        binder: callback.binder_id,
                        requirement: inbound_req_id,
                        requirement_identity: inbound_req_index,
                        static_machine_ordinal: callback.static_machine_ordinal,
                        invokes_synchronously: false,
                    });
                }
                abi_direct_callbacks.push(terminal_psi::CallingDirectCallback {
                    identity: NativeParameterId::new((callback.native_ordinal as u64) + 1)
                        .expect("nonzero native callback parameter id"),
                    native_ordinal: callback.native_ordinal,
                    binder: callback.binder_id,
                    requirement: inbound_req_id,
                });
                occupied_callback_ordinals.push(callback.native_ordinal);
            }
            abi_binders.sort_unstable_by_key(|row| row.static_machine_ordinal);
            abi_direct_callbacks.sort_unstable_by_key(|row| row.native_ordinal);
            occupied_callback_ordinals.sort_unstable();

            let mut scalar_iter = scalar_parameters.iter().copied();
            let mut structural_iter = structural_parameters.iter();
            let mut abi_parameters = Vec::with_capacity(parameter_order.len());
            let mut abi_formals = Vec::with_capacity(parameter_order.len());
            let mut next_native_ordinal = 0u32;

            for kind in &parameter_order {
                while occupied_callback_ordinals.contains(&next_native_ordinal) {
                    next_native_ordinal = next_native_ordinal
                        .checked_add(1)
                        .ok_or("native parameter ordinal overflow")?;
                }
                match kind {
                    BoundaryParameterKind::Scalar => {
                        let Some(scalar) = scalar_iter.next() else {
                            return Err("native requirement lost ABI storage");
                        };
                        let structural_type = ensure_boundary_scalar_storage(
                            module,
                            &mut identities,
                            scalar,
                            "missing native scalar type",
                        )?;
                        abi_parameters.push(CallingAbiParameter {
                            structural_type,
                            callback_backing: Some(structural_type),
                            access: StructuralAccess::Owned,
                        });
                    }
                    BoundaryParameterKind::Structural => {
                        let Some(parameter) = structural_iter.next() else {
                            return Err("native requirement lost ABI storage");
                        };
                        abi_parameters.push(CallingAbiParameter {
                            structural_type: parameter.structural_type,
                            callback_backing: Some(parameter.structural_type),
                            access: parameter.access,
                        });
                    }
                }
                abi_formals.push(CallingRuntimeFormal {
                    identity: NativeParameterId::new((next_native_ordinal as u64) + 1)
                        .expect("nonzero native parameter id"),
                    native_ordinal: next_native_ordinal,
                });
                next_native_ordinal = next_native_ordinal
                    .checked_add(1)
                    .ok_or("native parameter ordinal overflow")?;
            }
            if scalar_iter.next().is_some() || structural_iter.next().is_some() {
                return Err("unclaimed native parameter storage");
            }
            let abi_result = match result {
                BoundaryMachineResult::Unit => None,
                BoundaryMachineResult::Scalar(qualified) => Some(ensure_boundary_scalar_storage(
                    module,
                    &mut identities,
                    qualified.scalar_type,
                    "missing native scalar result",
                )?),
                BoundaryMachineResult::Structural(structural) => Some(structural.structural_type),
            };
            let requirement_identity = identities.intern(&abi_requirement_text);
            let mut abi_operands: Vec<terminal_psi::CallingStaticOperand> = abi_static_operands
                .iter()
                .filter(|&&(ordinal, _, _, _)| {
                    !registrar_callbacks
                        .iter()
                        .any(|cb| cb.generic_formal_ordinal == ordinal)
                })
                .map(
                    |&(ordinal, kind, identity, _)| terminal_psi::CallingStaticOperand {
                        ordinal,
                        kind,
                        identity,
                    },
                )
                .collect();
            let mut abi_generic_formals: Vec<semantic_vocabulary::CallingGenericFormal> =
                abi_static_operands
                    .iter()
                    .filter(|&&(ordinal, _, _, _)| {
                        !registrar_callbacks
                            .iter()
                            .any(|cb| cb.generic_formal_ordinal == ordinal)
                    })
                    .map(
                        |&(ordinal, kind, _, _)| semantic_vocabulary::CallingGenericFormal {
                            ordinal,
                            kind,
                            callback: None,
                        },
                    )
                    .collect();
            for callback in &registrar_callbacks {
                if !abi_generic_formals
                    .iter()
                    .any(|formal| formal.callback == Some(callback.binder_id))
                {
                    abi_generic_formals.push(semantic_vocabulary::CallingGenericFormal {
                        ordinal: callback.generic_formal_ordinal,
                        kind: semantic_vocabulary::CallingOperandKind::Machine,
                        callback: Some(callback.binder_id),
                    });
                }
            }
            abi_operands.sort_unstable_by_key(|row| row.ordinal);
            abi_generic_formals.sort_unstable_by_key(|row| row.ordinal);
            module
                .interfaces
                .calling_abi_signatures
                .push(CallingAbiDeclaration {
                    id: abi_id,
                    requirement_identity,
                    declaring_application: service_identity,
                    operands: abi_operands,
                    formals: abi_generic_formals,
                    default_eligible: input.policy.is_none(),
                    physical_owner: Ok(CallingDeclarationOwner::TopLevelRequirement),
                    storage: Ok(CallingAbiStorage {
                        parameters: abi_parameters,
                        result: abi_result,
                        telescope: CallingSignatureTelescope {
                            parameters: abi_formals,
                            binders: abi_binders,
                            direct_callbacks: abi_direct_callbacks,
                        },
                    }),
                });
        }
        if signatures.insert(boundary_id.get(), ()).is_some() {
            return Err("duplicate native calling signature");
        }
        module
            .interfaces
            .calling_signatures
            .push(CallingSignatureDeclaration {
                boundary: boundary_id,
                application: Ok(abi_id),
            });
        updated_calling = true;
    }

    let mut attached = FlatFnvMap::new();
    for schema in &module.interfaces.service_schemas {
        attached.insert(Arc::as_ptr(&schema.surface) as usize, ());
    }
    for input in surfaces {
        let surface = &input.service.surface;
        if attached.contains_key(Arc::as_ptr(surface) as usize) {
            continue;
        }
        let owner_name = surface.identity_text(surface.trait_name);
        let service_identity = identities.intern(owner_name);
        let declaration = if let Some(pkg) = input.service.declaring_package {
            use application_identity::type_identity::encoding::{
                CoordinateTag, atom, byte_atom, compound,
            };
            use application_identity::type_identity::vocabulary::{NameForm, OwnerForm};
            identities.intern(&compound(
                NameForm::Nominal,
                [
                    byte_atom(OwnerForm::Package, &pkg.digest()),
                    atom(CoordinateTag::Path, owner_name),
                ],
            ))
        } else {
            service_identity
        };
        let key = (declaration.0, service_identity.0);
        if schemas.get(key).copied().flatten().is_none() {
            schemas.insert(key, Some(module.interfaces.service_schemas.len()));
            attached.insert(Arc::as_ptr(surface) as usize, ());
            module
                .interfaces
                .service_schemas
                .push(TerminalServiceSchema {
                    declaration,
                    application: service_identity,
                    surface: Arc::clone(surface),
                });
            updated_schemas = true;
        }
    }

    if !roots.native_callbacks().is_empty() {
        let mut next_application_index = module
            .interfaces
            .callback_applications
            .iter()
            .chain(
                module
                    .interfaces
                    .installed_interrupt_registrations
                    .iter()
                    .flat_map(|registration| &registration.callbacks),
            )
            .map(|row| row.application_index)
            .max()
            .map_or(0, |max| max.saturating_add(1));
        let mut new_callback_applications = Vec::new();
        for machine in &module.machines {
            for operation in machine.operations() {
                let terminal_psi::OperationKind::BoundaryCall { boundary, .. } = operation.kind
                else {
                    continue;
                };
                if !signatures.contains_key(boundary.get()) {
                    continue;
                }
                let callbacks = roots.native_callbacks_for_registrar(boundary);
                if callbacks.is_empty() {
                    continue;
                }
                for callback in callbacks {
                    let inbound_boundary = boundary_slot(callback.inbound_boundary)
                        .map(|position| &module.interfaces.boundary_machines[position])
                        .ok_or("native callback lost its inbound boundary")?;
                    let inbound_callable = inbound_boundary
                        .declaration
                        .as_ref()
                        .ok_or("native callback lost its boundary callable")?;
                    let requirement = identities
                        .text(inbound_boundary.identity)
                        .filter(|text| !text.is_empty())
                        .ok_or("native callback lost its requirement identity")?
                        .into();
                    let body = module
                        .machine(callback.body_machine)
                        .and_then(|row| row.declaration.as_ref())
                        .ok_or("native callback lost its checked body declaration")?
                        .clone();
                    let application_index = next_application_index;
                    next_application_index = next_application_index
                        .checked_add(1)
                        .ok_or("too many callback applications")?;
                    new_callback_applications.push(terminal_psi::TerminalCallbackApplication {
                        application_index,
                        registrar_machine: machine.id,
                        registrar: operation.id,
                        static_machine_ordinal: callback.static_machine_ordinal,
                        requirement,
                        calling_owner_application: Arc::clone(&callback.inbound_owner_name),
                        boundary: Some(callback.inbound_boundary),
                        published_contract: inbound_callable.source.contract,
                        entry_admitted: true,
                        body,
                    });
                }
            }
        }
        module
            .interfaces
            .callback_applications
            .extend(new_callback_applications);
    }

    let mut pending_policy_requests = Vec::new();
    for (service_index, service) in surfaces.iter().enumerate() {
        let Some(symbol) = service.policy else {
            continue;
        };
        let signatures = policy_signatures.collect_sorted_dedup(service_index);
        let machine = roots
            .machine_for_symbol(symbol.policy_member_symbol.raw())
            .ok_or("native Calling lost its lowered plan machine")?;
        let owner = service.service.name();
        let declaring_application = identities.intern(owner);
        pending_policy_requests.push((
            symbol.origin(sources),
            owner,
            declaring_application,
            terminal_psi::TargetMachineCallable::Machine(machine),
            signatures,
        ));
    }
    if updated_services {
        module
            .interfaces
            .services
            .sort_unstable_by_key(|row| row.id);
    }
    if updated_schemas {
        module
            .interfaces
            .service_schemas
            .sort_unstable_by_key(|row| (row.declaration, row.application));
    }
    if updated_calling {
        module
            .interfaces
            .calling_abi_signatures
            .sort_unstable_by_key(|row| row.id);
        module
            .interfaces
            .calling_signatures
            .sort_unstable_by_key(|row| row.boundary);
    }
    module.identities = identities.build();
    // Populate the proof scope only after boundary specializations and
    // canonical callable identities have been finalized in `module`.
    if !pending_policy_requests.is_empty() {
        super::populate_side_table_proof_scope(
            &mut elaboration,
            semantic_vocabulary::compiler_evaluation::DeclarationCustody::UnownedUser,
            Some((roots, sources)),
        );
        let module = &mut elaboration.module;
        for (origin, owner, declaring_application, policy, signatures) in pending_policy_requests {
            let policy_declaration = module
                .scalars
                .scalar_applications
                .proof_scope
                .callable_declaration(policy)
                .ok_or("native Calling lost its plan proof declaration")?;
            elaboration.calling_policy_requests.push(
                terminal_check_tables::program::LoweredCallingPolicyRequest {
                    origin,
                    request: terminal_psi::CallingPolicyRequest {
                        declaration: Ok(declaring_application),
                        display_name: owner.into(),
                        instances: Ok(vec![terminal_psi::CallingPolicyInstance {
                            declaring_application,
                            policy_declaration: Ok(policy_declaration),
                            policy: Ok(policy),
                            signatures: Ok(signatures),
                        }]),
                    },
                },
            );
        }
    }
    Ok(elaboration)
}

pub(super) fn ensure_default_calling_abi(
    module: &mut terminal_psi::TerminalModule,
    identities: &mut terminal_psi::TerminalIdentityTableBuilder,
    boundary: semantic_vocabulary::BoundaryMachineId,
    owner_name: &str,
    updated_calling: &mut bool,
) -> Result<(), &'static str> {
    if module
        .interfaces
        .calling_signatures
        .iter()
        .any(|row| row.boundary == boundary)
    {
        return Ok(());
    }
    let boundary_row =
        terminal_psi::find_boundary_machine(&module.interfaces.boundary_machines, boundary)
            .ok_or("default calling convention lost its boundary")?;
    let snapshot = boundary_row.clone();
    append_default_calling_abi(module, identities, &snapshot, owner_name, |module, id| {
        !module
            .interfaces
            .calling_abi_signatures
            .iter()
            .any(|row| row.id == id)
    })?;
    *updated_calling = true;
    Ok(())
}

fn append_default_calling_abi(
    module: &mut terminal_psi::TerminalModule,
    identities: &mut terminal_psi::TerminalIdentityTableBuilder,
    boundary_snapshot: &terminal_psi::BoundaryMachineDeclaration,
    owner_name: &str,
    needs_abi: impl FnOnce(
        &terminal_psi::TerminalModule,
        semantic_vocabulary::CallingSignatureId,
    ) -> bool,
) -> Result<(), &'static str> {
    let boundary = boundary_snapshot.id;
    let requirement_text = identities
        .text(boundary_snapshot.identity)
        .filter(|text| !text.is_empty())
        .ok_or("default calling convention lost its requirement identity")?
        .to_owned();
    let declaring_owner = owner_name;
    let abi_id = semantic_vocabulary::CallingSignatureId::for_application(
        &requirement_text,
        declaring_owner,
        std::iter::empty::<(u32, semantic_vocabulary::CallingOperandKind, &str)>(),
    );
    if needs_abi(module, abi_id) {
        let storage =
            build_calling_abi_storage_from_boundary(module, identities, boundary_snapshot)?;
        let requirement_identity = identities.intern(&requirement_text);
        let declaring_application = identities.intern(declaring_owner);
        module
            .interfaces
            .calling_abi_signatures
            .push(terminal_psi::CallingAbiDeclaration {
                id: abi_id,
                requirement_identity,
                declaring_application,
                operands: Vec::new(),
                formals: Vec::new(),
                default_eligible: true,
                physical_owner: Ok(
                    semantic_vocabulary::CallingDeclarationOwner::TopLevelRequirement,
                ),
                storage: Ok(storage),
            });
    }
    module
        .interfaces
        .calling_signatures
        .push(terminal_psi::CallingSignatureDeclaration {
            boundary,
            application: Ok(abi_id),
        });
    Ok(())
}

// Intrusive per-service linked lists over a single flat `nodes` arena so we
// avoid a `Vec<Vec<_>>` allocation per service when collecting policy signatures.
struct PolicySignatureBuckets {
    heads: Vec<u32>, // One head index per service; `NONE` marks an empty bucket.
    nodes: Vec<(semantic_vocabulary::CallingSignatureId, u32)>, // `(signature, next_node_index)`.
}

impl PolicySignatureBuckets {
    const NONE: u32 = u32::MAX;

    fn new(service_count: usize) -> Self {
        Self {
            heads: vec![Self::NONE; service_count],
            nodes: Vec::new(),
        }
    }

    fn push(&mut self, service_index: usize, signature: semantic_vocabulary::CallingSignatureId) {
        let prev = self.heads[service_index];
        let node_index = self.nodes.len() as u32;
        self.nodes.push((signature, prev));
        self.heads[service_index] = node_index;
    }

    fn collect_sorted_dedup(
        &self,
        service_index: usize,
    ) -> Vec<semantic_vocabulary::CallingSignatureId> {
        let mut cursor = self.heads[service_index];
        if cursor == Self::NONE {
            return Vec::new();
        }
        let mut output_calling_signature_ids = Vec::new();
        while cursor != Self::NONE {
            let (signature, next) = self.nodes[cursor as usize];
            output_calling_signature_ids.push(signature);
            cursor = next;
        }
        output_calling_signature_ids.sort_unstable();
        output_calling_signature_ids.dedup();
        output_calling_signature_ids
    }
}

// Provider surfaces freeze names from the checked ServiceId ceilings before
// native attachment qualifies the same service. Preserve that exact mapping
// for both forms of authority without inferring ownership from a suffix.
fn qualify_service_references(
    surface: &mut Arc<ServiceSurface>,
    previous: &str,
    qualified: &str,
) -> Result<(), &'static str> {
    use semantic_vocabulary::SynchronousInvocation::Service;
    let references_method = |method: &ServiceMethod| {
        &*method.requirement_owner == previous
            || method.service_reach.iter().any(|name| &**name == previous)
            || method
                .synchronous_invocations
                .iter()
                .any(|entry| matches!(entry, Service(name) if &**name == previous))
    };
    let references_owner = surface.identity_text(surface.trait_name) == previous;
    let references_receiver = surface.receiver_applications.iter().any(|application| {
        surface.identity_text(application.application) == previous
            || surface.identity_text(application.trait_name) == previous
    });
    if !references_owner && !references_receiver && !surface.methods.iter().any(references_method) {
        return Ok(());
    }
    let surface = Arc::make_mut(surface);
    if references_owner || references_receiver {
        let qualified_id = surface.identities.intern(qualified);
        if references_owner {
            surface.trait_name = qualified_id;
        }
        for application in &mut surface.receiver_applications {
            if surface.identities.text(application.application) == previous {
                application.application = qualified_id;
            }
            if surface.identities.text(application.trait_name) == previous {
                application.trait_name = qualified_id;
            }
        }
        if surface
            .receiver_applications
            .iter()
            .enumerate()
            .any(|(left_index, left)| {
                surface.receiver_applications[left_index + 1..]
                    .iter()
                    .any(|right| {
                        left.trait_package_identity == right.trait_package_identity
                            && left.trait_name == right.trait_name
                            && left.application == right.application
                            && left.argument_identities == right.argument_identities
                            && left.lifetime_argument_identities
                                == right.lifetime_argument_identities
                            && left.requirement_identities == right.requirement_identities
                    })
            })
        {
            return Err("native service qualification collides with an existing receiver");
        }
    }
    for method in surface
        .methods
        .iter_mut()
        .filter(|method| references_method(method))
    {
        if &*method.requirement_owner == previous {
            method.requirement_owner = Box::from(qualified);
        }
        for name in &mut method.service_reach {
            if &**name == previous {
                *name = Box::from(qualified);
            }
        }
        for entry in &mut method.synchronous_invocations {
            if let Service(name) = entry
                && &**name == previous
            {
                *name = Box::from(qualified);
            }
        }
        method.service_reach.sort_unstable();
        method.synchronous_invocations.sort_unstable();
        if method
            .service_reach
            .windows(2)
            .any(|pair| pair[0] == pair[1])
            || method
                .synchronous_invocations
                .windows(2)
                .any(|pair| pair[0] == pair[1])
        {
            return Err("native service qualification collides with an existing authority");
        }
    }
    Ok(())
}

fn rewrite_boundary_requirement_identity(
    module: &mut terminal_psi::TerminalModule,
    previous_identity: terminal_psi::TerminalIdentityIndex,
    updated_identity: terminal_psi::TerminalIdentityIndex,
) {
    if previous_identity == updated_identity {
        return;
    }
    let rewrite_routes = |routes: &mut [terminal_psi::StructuralEstablishmentRoute]| {
        for route in routes.iter_mut() {
            if let terminal_psi::StructuralEstablishmentRoute::BoundaryRequirement {
                requirement_identity,
                ..
            } = route
                && *requirement_identity == previous_identity
            {
                *requirement_identity = updated_identity;
            }
        }
    };
    for domain in &mut module.types.structural_domains {
        if let Some(routes) = domain.establishment_routes.as_mut() {
            rewrite_routes(routes);
        }
    }
    for domain in &mut module.types.scalar_qualifications.domains {
        if let Some(routes) = domain.establishment_routes.as_mut() {
            rewrite_routes(routes);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::PolicySignatureBuckets;
    use semantic_vocabulary::{CallingOperandKind, CallingSignatureId};

    fn attach_fixture(
        workers: usize,
        missing: bool,
    ) -> Result<terminal_psi::TerminalModule, &'static str> {
        use super::{
            BoundaryRequirement, BoundaryServiceFact, LoweredRequirement, NativeServiceInput,
            SymbolId, SyntaxTrees,
        };
        use crate::side_table_lowering::{
            SideTableLoweringRequest, populate_side_table_proof_scope, test_inputs::*,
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
                let service = BoundaryServiceFact::new(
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
                    requirement,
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
                elaboration = super::attach_native_services(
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
        use super::{Arc, ServiceMethod, ServiceSurface, qualify_service_references};
        use semantic_vocabulary::SynchronousInvocation::{Parameter, Service};

        let mut base = ServiceSurface::default();
        let bytes = base.identities.intern("Bytes");
        base.trait_name = bytes;
        base.receiver_applications
            .push(super::ServiceReceiverApplication {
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
