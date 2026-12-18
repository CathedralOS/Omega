//! Build capture and Product lowering commit independently to the same
//! declaration. A selected method retains the other methods of its receiver.
use super::{Elaboration, SyntaxTrees, ensure_side_table_structural_scalar};
use service_surface::{ServiceMethod, ServiceReceiverApplication, ServiceSurface};
use syntax_trees::types::{TypeReferenceHandle, TypeReferenceNode};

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
        TypeReferenceNode::Unit => "unit".to_owned(),
        _ => return Err("native requirement has an unsupported declared type"),
    })
}

use std::sync::Arc;
use symbol_resolved_trees::side_table::SymbolId;
use syntax_trees::item::StateSignatureHandle;

/// Local to one frozen syntax arena. Labels are only for publication.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BoundaryRequirement {
    pub owner: SymbolId,
    pub signature: StateSignatureHandle,
}

#[derive(Clone, Copy, Debug)]
pub struct LoweredRequirement {
    pub requirement: BoundaryRequirement,
    pub boundary: semantic_vocabulary::BoundaryMachineId,
    pub service: semantic_vocabulary::ServiceId,
}

#[derive(Clone)]
pub struct DeclaredBoundaryMethod {
    pub requirement: BoundaryRequirement,
    pub method_name: String,
    pub requirement_name: String,
    pub parameter_types: Vec<String>,
    pub result_type: Option<String>,
}

impl DeclaredBoundaryMethod {
    pub fn for_trait(
        syntax: &SyntaxTrees,
        owner: SymbolId,
        definition: &syntax_trees::item::TraitDefinition,
    ) -> Result<Vec<Self>, &'static str> {
        let owner_name = definition.name.as_str(syntax);
        syntax
            .items
            .state_signatures(definition.machines)
            .iter()
            .map(|&signature| {
                let requirement = BoundaryRequirement { owner, signature };
                let declaration = syntax.items.state_signature(signature);
                let method_name = declaration.name.as_str(syntax);
                let parameter_types = syntax
                    .items
                    .state_parameters(declaration.parameters)
                    .iter()
                    .map(|&handle| syntax.items.state_parameter(handle))
                    .filter(|parameter| {
                        parameter.relevance != language_core::BindingRelevance::Erased
                    })
                    .map(|parameter| declared_type(syntax, parameter.type_reference))
                    .collect::<Result<Vec<_>, _>>()?;
                let result_type = declaration
                    .return_type
                    .is_valid()
                    .then(|| declared_type(syntax, declaration.return_type))
                    .transpose()?;
                Ok(Self {
                    requirement,
                    method_name: method_name.to_owned(),
                    requirement_name: format!("{owner_name}::{method_name}"),
                    parameter_types,
                    result_type,
                })
            })
            .collect()
    }
}

/// The receiver, complete method roster and commitment share one construction.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BoundaryServiceFact {
    pub owner: SymbolId,
    signatures: Vec<StateSignatureHandle>,
    surface: Arc<ServiceSurface>,
    commitment: [u8; 32],
}

impl BoundaryServiceFact {
    pub fn new(
        syntax: &SyntaxTrees,
        owner: SymbolId,
        definition: &syntax_trees::item::TraitDefinition,
    ) -> Result<Self, &'static str> {
        let surface = service_surface_for_declaration(syntax, owner, definition)?;
        let commitment = surface.declaration_commitment();
        if commitment == [0; 32] {
            return Err("empty native service commitment");
        }
        Ok(Self {
            owner,
            signatures: syntax.items.state_signatures(definition.machines).to_vec(),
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

    pub fn method(&self, requirement: BoundaryRequirement) -> Option<&ServiceMethod> {
        if requirement.owner != self.owner {
            return None;
        }
        let index = self
            .signatures
            .iter()
            .position(|&signature| signature == requirement.signature)?;
        self.surface.methods.get(index)
    }

    pub fn identity(&self, requirement: BoundaryRequirement) -> Option<&str> {
        let method = self.method(requirement)?;
        Some(self.surface.identity_text(method.requirement_identity))
    }
}

fn service_surface_for_declaration(
    syntax: &SyntaxTrees,
    symbol: SymbolId,
    definition: &syntax_trees::item::TraitDefinition,
) -> Result<ServiceSurface, &'static str> {
    if !definition.is_boundary {
        return Err("native service must be a boundary trait");
    }
    let owner = definition.name.as_str(syntax);
    let mut surface = ServiceSurface::default();
    let trait_name = surface.identities.intern(owner);
    surface.trait_name = trait_name;
    for method in DeclaredBoundaryMethod::for_trait(syntax, symbol, definition)? {
        let signature = syntax.items.state_signature(method.requirement.signature);
        let name = method.method_name;
        let requirement_identity = surface.identities.intern(&method.requirement_name);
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
                service_reach.push(path);
            }
        }
        service_reach.sort_unstable();
        service_reach.dedup();
        surface.methods.push(ServiceMethod {
            name,
            requirement_owner: owner.to_owned(),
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
            service_reach,
            may_suspend: signature.suspends,
            may_block: signature.blocks,
            admitted_same_stack_bytes: signature.admitted_same_stack_bytes,
            terminates_guarantee: signature.terminates_guarantee,
            ..Default::default()
        });
    }
    complete_receiver(surface)
}

pub(super) fn complete_receiver(
    mut surface: ServiceSurface,
) -> Result<ServiceSurface, &'static str> {
    let trait_name = surface.trait_name;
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
    surface.validate_receiver_applications()?;
    Ok(surface)
}

pub struct NativeServiceInput<'source> {
    pub service: &'source BoundaryServiceFact,
    pub selected: Vec<BoundaryRequirement>,
    pub policy: Option<SymbolId>,
    pub custody: semantic_vocabulary::compiler_evaluation::DeclarationCustody,
}

/// Resolve the policy through the argument's declaration, including imported aliases.
/// A declared policy that cannot supply its plan must never regain the default ABI.
pub fn native_calling_policy(
    syntax: &SyntaxTrees,
    dense_index: &syntax_trees::DenseSyntaxIndex,
    resolved: &symbol_resolved_trees::side_table::ResolvedSideTable,
    definition: &syntax_trees::item::TraitDefinition,
) -> Result<Option<symbol_resolved_trees::side_table::SymbolId>, &'static str> {
    use syntax_trees::item::{ConformanceMember, Item};
    let trait_declaration = |symbol: SymbolId| {
        syntax.root_item_handles().iter().find_map(|&handle| {
            let Item::Trait(declaration) = syntax.root_item(handle) else {
                return None;
            };
            (resolved.item_symbol(dense_index, handle) == Some(symbol)).then_some(declaration)
        })
    };
    let mut selected = None;
    for &parent in syntax
        .type_references
        .type_reference_handles(definition.parents)
    {
        let TypeReferenceNode::Generic { arguments, .. } =
            syntax.type_references.type_reference(parent)
        else {
            continue;
        };
        let declaration = resolved
            .type_symbol(dense_index, parent)
            .and_then(trait_declaration)
            .ok_or("native service lost its resolved parent")?;
        if declaration.name.as_str(syntax) != "Calling" {
            continue;
        }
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
        if !resolved
            .conformance_trait(owner)
            .and_then(trait_declaration)
            .is_some_and(|policy| {
                policy.name.as_str(syntax) == "CallingPolicy"
                    && policy.name.source_span().source_id
                        == declaration.name.source_span().source_id
            })
        {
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
        selected = Some(
            resolved
                .conformance_member_symbol(owner.raw(), 0)
                .ok_or("native Calling lost its plan declaration")?,
        );
    }
    Ok(selected)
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
    if surfaces.iter().any(|service| service.policy.is_some()) {
        super::populate_side_table_proof_scope(
            &mut elaboration,
            semantic_vocabulary::compiler_evaluation::DeclarationCustody::UnownedUser,
            Some((roots, sources)),
        );
    }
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

    let mut policy_signatures = PolicySignatureBuckets::new(surfaces.len());
    for binding in lowered {
        let mut matching = surfaces
            .iter()
            .enumerate()
            .filter(|(_, input)| input.selected.contains(&binding.requirement));
        let Some((service_index, input)) = matching.next() else {
            continue;
        };
        if matching.next().is_some() {
            return Err("native requirement has competing receivers");
        }
        let service = input.service;
        let method = service
            .method(binding.requirement)
            .ok_or("missing native service method")?;
        let surface = &service.surface;
        let owner_name = surface.identity_text(surface.trait_name);
        let requirement_text = surface.identity_text(method.requirement_identity);
        let boundary_id = binding.boundary;
        let boundary_index = module
            .interfaces
            .boundary_machines
            .iter()
            .position(|row| row.id == boundary_id)
            .ok_or("missing selected native boundary")?;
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
            || !declaration.method_arguments.is_empty()
            || declaration.source.specialization.is_some()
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
        if module
            .interfaces
            .services
            .iter()
            .any(|row| row.id != service_id && row.identity == service_identity)
        {
            return Err("different native services share a publication identity");
        }
        if let Some(existing) = module
            .interfaces
            .services
            .iter_mut()
            .find(|row| row.id == service_id)
        {
            existing.identity = service_identity;
        } else {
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
        if let Some(existing) = module.interfaces.service_schemas.iter().find(|schema| {
            schema.declaration == owner_declaration && schema.application == service_identity
        }) {
            if !Arc::ptr_eq(&existing.surface, surface) {
                return Err("competing native service declarations");
            }
        } else {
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
        let abi_id = CallingSignatureId::for_application(
            requirement_text,
            owner_name,
            std::iter::empty::<(u32, semantic_vocabulary::CallingOperandKind, &str)>(),
        );
        if input.policy.is_some() {
            policy_signatures.push(service_index, abi_id);
        }
        if !module
            .interfaces
            .calling_abi_signatures
            .iter()
            .any(|row| row.id == abi_id)
        {
            let mut scalar_iter = scalar_parameters.iter().copied();
            let mut structural_iter = structural_parameters.iter();
            let mut abi_parameters = Vec::with_capacity(parameter_order.len());
            let mut abi_formals = Vec::with_capacity(parameter_order.len());

            for (parameter_index, kind) in parameter_order.iter().enumerate() {
                match kind {
                    BoundaryParameterKind::Scalar => {
                        let Some(scalar) = scalar_iter.next() else {
                            return Err("native requirement lost ABI storage");
                        };
                        let scalar_name =
                            terminal_semantics::calls::owned_activation::scalar_identity(scalar)
                                .ok_or("missing native scalar type")?;
                        let structural_type = ensure_side_table_structural_scalar(
                            module,
                            &mut identities,
                            scalar,
                            &scalar_name,
                        );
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
                BoundaryMachineResult::Scalar(qualified) => {
                    let scalar_name = terminal_semantics::calls::owned_activation::scalar_identity(
                        qualified.scalar_type,
                    )
                    .ok_or("missing native scalar result")?;
                    Some(ensure_side_table_structural_scalar(
                        module,
                        &mut identities,
                        qualified.scalar_type,
                        &scalar_name,
                    ))
                }
                BoundaryMachineResult::Structural(structural) => Some(structural.structural_type),
            };
            let requirement_identity = identities.intern(requirement_text);
            module
                .interfaces
                .calling_abi_signatures
                .push(CallingAbiDeclaration {
                    id: abi_id,
                    requirement_identity,
                    declaring_application: service_identity,
                    operands: Vec::new(),
                    formals: Vec::new(),
                    default_eligible: input.policy.is_none(),
                    physical_owner: Ok(CallingDeclarationOwner::TopLevelRequirement),
                    storage: Ok(CallingAbiStorage {
                        parameters: abi_parameters,
                        result: abi_result,
                        telescope: CallingSignatureTelescope {
                            parameters: abi_formals,
                            binders: Vec::new(),
                            direct_callbacks: Vec::new(),
                        },
                    }),
                });
        }
        if module
            .interfaces
            .calling_signatures
            .iter()
            .any(|row| row.boundary == boundary_id)
        {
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

    for (service_index, service) in surfaces.iter().enumerate() {
        let Some(symbol) = service.policy else {
            continue;
        };
        let signatures = policy_signatures.collect_sorted_dedup(service_index);
        if signatures.is_empty() {
            continue;
        }
        let machine = roots
            .machine_for_symbol(symbol.raw())
            .ok_or("native Calling lost its lowered plan machine")?;
        let policy = terminal_psi::TargetMachineCallable::Machine(machine);
        let policy_declaration = module
            .scalars
            .scalar_applications
            .proof_scope
            .callable_declaration(policy)
            .ok_or("native Calling lost its plan proof declaration")?;
        let owner = service.service.name();
        let declaring_application = identities.intern(owner);
        module
            .interfaces
            .calling_policy_requests
            .push(terminal_psi::CallingPolicyRequest {
                declaration: Ok(declaring_application),
                display_name: owner.to_owned(),
                instances: Ok(vec![terminal_psi::CallingPolicyInstance {
                    declaring_application,
                    policy_declaration: Ok(policy_declaration),
                    policy: Ok(policy),
                    signatures: Ok(signatures),
                }]),
            });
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
    Ok(elaboration)
}

struct PolicySignatureBuckets {
    heads: Vec<u32>,
    nodes: Vec<(semantic_vocabulary::CallingSignatureId, u32)>,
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
        let mut out = Vec::new();
        while cursor != Self::NONE {
            let (signature, next) = self.nodes[cursor as usize];
            out.push(signature);
            cursor = next;
        }
        out.sort_unstable();
        out.dedup();
        out
    }
}

#[cfg(test)]
mod tests {
    use super::PolicySignatureBuckets;
    use semantic_vocabulary::{CallingOperandKind, CallingSignatureId};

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
