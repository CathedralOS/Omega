//! Regions inside a supplied type are bound by the use of a specialization.
//! The shared body needs one formal per position, including two positions
//! whose actual regions happen to coincide at the first call.
use super::CallableApplication;
use crate::source_state::TypedTrees;
use crate::source_state::name::Identifier;
use crate::source_state::static_applications::{
    StaticMachineApplicationHandle, StaticMachineBindingValue,
};
use crate::source_state::type_identity::{
    LifetimeParameterIdentity, declaration_lifetime_parameters, lifetime_parameter_identity,
    lifetime_parameter_name,
};
use crate::source_state::types::{TypeConstraintNode, TypeReferenceHandle, TypeReferenceNode};
use symbols::SymbolHandle;

pub(super) struct RegionUse {
    pub(super) reference: TypeReferenceHandle,
    pub(super) slot: usize,
    pub(super) name: Identifier,
    pub(super) region: LifetimeParameterIdentity,
    elided: bool,
}

impl RegionUse {
    /// An inferred field type keeps the declaration's lifetime name even when
    /// the record omitted that lifetime. Its value supplies the call's region.
    fn supplied_type_region(&self) -> Option<LifetimeParameterIdentity> {
        (!self.elided).then_some(self.region)
    }
}

pub(super) fn operand_regions(
    program: &TypedTrees,
    reference: TypeReferenceHandle,
    supplier: SymbolHandle,
) -> Result<Vec<RegionUse>, &'static str> {
    let mut uses = Vec::new();
    append_operand_regions(program, reference, supplier, &mut uses)?;
    Ok(uses)
}

fn append_operand_regions(
    program: &TypedTrees,
    reference: TypeReferenceHandle,
    supplier: SymbolHandle,
    uses: &mut Vec<RegionUse>,
) -> Result<(), &'static str> {
    let table = &program.type_reference_table;
    if !table.contains_type_reference(reference) {
        return Err("specialized type operand contains an invalid type tree");
    }
    if !matches!(
        table.type_reference(reference),
        TypeReferenceNode::Reference { .. }
            | TypeReferenceNode::Generic { .. }
            | TypeReferenceNode::Slice { .. }
            | TypeReferenceNode::FixedArray { .. }
            | TypeReferenceNode::Constrained { .. }
    ) {
        return Ok(());
    }
    let mut stack = vec![(reference, 0usize)];
    while let Some((reference, depth)) = stack.pop() {
        if depth >= 256 || !table.contains_type_reference(reference) {
            return Err("specialized type operand contains an invalid type tree");
        }
        let next_depth = depth + 1;
        let names = match table.type_reference(reference) {
            TypeReferenceNode::Reference {
                lifetime, referee, ..
            } => {
                stack.push((*referee, next_depth));
                lifetime.as_slice()
            }
            TypeReferenceNode::Generic {
                lifetime_arguments,
                arguments,
                ..
            } => {
                for &child in table.type_reference_handles(*arguments).iter().rev() {
                    stack.push((child, next_depth));
                }
                lifetime_arguments.as_slice()
            }
            TypeReferenceNode::Slice { element_type }
            | TypeReferenceNode::FixedArray { element_type, .. } => {
                stack.push((*element_type, next_depth));
                &[][..]
            }
            TypeReferenceNode::Constrained {
                base_type,
                constraints,
            } => {
                for constraint in table.constraints(*constraints).iter().rev() {
                    if let TypeConstraintNode::Domain(domain) = constraint {
                        for &argument in domain.arguments.iter().rev() {
                            stack.push((argument, next_depth));
                        }
                    }
                }
                stack.push((*base_type, next_depth));
                &[][..]
            }
            _ => continue,
        };
        if names.is_empty() {
            continue;
        }
        let owner = table.operand_lifetime_owner(reference);
        let owner = if owner.is_valid() { owner } else { supplier };
        let supplied_lifetimes = table.operand_lifetimes(reference);
        for (slot, name) in names.iter().enumerate() {
            let supplied = supplied_lifetimes.get(slot).copied();
            let region = match supplied {
                Some(region) if region.declaration.is_valid() => region,
                Some(_) => match lifetime_parameter_identity(program, owner, name.as_str()) {
                    Some(region) => region,
                    None => continue, // Unmaterialized elision uses the ordinary signature rule.
                },
                None => lifetime_parameter_identity(program, owner, name.as_str()).ok_or(
                    "specialized type argument has no declaration for its supplied lifetime",
                )?,
            };
            if lifetime_parameter_name(program, region) != Some(name) {
                return Err(
                    "specialized type argument's lifetime differs from its declaration ordinal",
                );
            }
            uses.push(RegionUse {
                reference,
                slot,
                name: name.clone(),
                region,
                elided: supplied.is_some_and(|id| !id.declaration.is_valid()),
            });
        }
    }
    Ok(())
}

struct SpecializationRegionOperand {
    parameter: SymbolHandle,
    reference: TypeReferenceHandle,
    is_conformance: bool,
}

fn is_applied_conformance_reference(program: &TypedTrees, reference: TypeReferenceHandle) -> bool {
    program
        .type_reference_table
        .contains_type_reference(reference)
        && matches!(
            program.type_reference_table.type_reference(reference),
            TypeReferenceNode::Generic { base_symbol, .. }
                if program.conformance_by_symbol(*base_symbol).is_some()
        )
}

fn static_binding_regions(
    program: &TypedTrees,
    bindings: &[crate::source_state::static_applications::StaticMachineBinding],
    lexical_owner: SymbolHandle,
) -> Result<Vec<Option<LifetimeParameterIdentity>>, &'static str> {
    let mut regions = Vec::new();
    let mut scratch = Vec::new();
    for binding in bindings {
        match &binding.value {
            StaticMachineBindingValue::Type(reference) => {
                scratch.clear();
                append_operand_regions(program, *reference, lexical_owner, &mut scratch)?;
                regions.extend(scratch.iter().map(RegionUse::supplied_type_region));
            }
            StaticMachineBindingValue::Const(reference)
                if is_applied_conformance_reference(program, *reference) =>
            {
                scratch.clear();
                append_operand_regions(program, *reference, lexical_owner, &mut scratch)?;
                regions.extend(scratch.iter().map(|site| Some(site.region)));
            }
            StaticMachineBindingValue::Machine(selection)
                if selection.is_lifetime_only_application()
                    && selection.type_reference.is_valid() =>
            {
                scratch.clear();
                append_operand_regions(
                    program,
                    selection.type_reference,
                    lexical_owner,
                    &mut scratch,
                )?;
                regions.extend(scratch.iter().map(|site| Some(site.region)));
            }
            _ => {}
        }
    }
    Ok(regions)
}

struct RegionUnionFind {
    parent: Vec<usize>,
    pinned: Vec<Option<LifetimeParameterIdentity>>,
}

impl RegionUnionFind {
    fn new(size: usize) -> Self {
        Self {
            parent: (0..size).collect(),
            pinned: vec![None; size],
        }
    }

    fn find(&mut self, mut x: usize) -> usize {
        while self.parent[x] != x {
            let next = self.parent[x];
            self.parent[x] = self.parent[next];
            x = next;
        }
        x
    }

    fn union(&mut self, a: usize, b: usize) -> Result<(), &'static str> {
        let ra = self.find(a);
        let rb = self.find(b);
        if ra == rb {
            return Ok(());
        }
        if let (Some(pa), Some(pb)) = (self.pinned[ra], self.pinned[rb])
            && pa != pb
        {
            return Err("specialization operand regions equate distinct declared lifetimes");
        }
        self.pinned[ra] = self.pinned[ra].or(self.pinned[rb]);
        self.parent[rb] = ra;
        Ok(())
    }

    fn pin(&mut self, a: usize, formal: LifetimeParameterIdentity) -> Result<(), &'static str> {
        let ra = self.find(a);
        if let Some(existing) = self.pinned[ra]
            && existing != formal
        {
            return Err("specialization operand region is bound to distinct declared lifetimes");
        }
        self.pinned[ra] = Some(formal);
        Ok(())
    }
}

impl TypedTrees {
    /// Whether `reference` applies a generic named conformance (`Impl<...>`).
    pub fn is_applied_conformance_reference(&self, reference: TypeReferenceHandle) -> bool {
        is_applied_conformance_reference(self, reference)
    }

    /// Replace each supplied lifetime occurrence by a fresh formal of this
    /// shared executable. Applying the ordinary type copier preserves the
    /// remaining type structure, constraints, origins, and obligations.
    pub fn generalize_static_type_regions(
        &mut self,
        reference: TypeReferenceHandle,
        supplier: SymbolHandle,
        instance: SymbolHandle,
        formals: &mut Vec<Identifier>,
    ) -> Result<TypeReferenceHandle, &'static str> {
        let mut sites = operand_regions(self, reference, supplier)?;
        if sites.is_empty() {
            return Ok(reference);
        }
        for site in &mut sites {
            let ordinal = formals.len();
            site.region = LifetimeParameterIdentity {
                declaration: instance,
                ordinal,
            };
            site.name = Identifier::generated(format!("@type-argument-region-{ordinal}"));
            formals.push(site.name.clone());
        }
        let mut application = CallableApplication {
            specialized_regions: sites.into(),
            region_scope: supplier,
            ..Default::default()
        };
        let generalized = application.type_reference(self, reference)?;
        if !application.specialized_regions.is_empty() {
            return Err("specialization did not bind every supplied type region");
        }
        Ok(generalized)
    }

    /// Generalize all supplied regions across a specialization's `Type` and
    /// applied-conformance `Const` operands together. Regions equated by an
    /// applied conformance's declared trait schema share one formal, and
    /// regions matched to `template_symbol`'s own declared lifetime formals
    /// keep those declared formals directly.
    pub fn generalize_specialization_operands(
        &mut self,
        template_symbol: SymbolHandle,
        supplier: SymbolHandle,
        instance: SymbolHandle,
        formals: &mut Vec<Identifier>,
        operands: &[(SymbolHandle, TypeReferenceHandle, bool)],
    ) -> Result<(Vec<TypeReferenceHandle>, Vec<LifetimeParameterIdentity>), &'static str> {
        use crate::source_state::data::TypeParameterKind;
        use crate::source_state::trait_definition::AppliedTraitScope;
        use crate::source_state::type_identity::{
            AppliedTypeIdentityScope, applied_lifetime_parameter_identity_with_supplier,
            apply_resolved_lifetime_parameter_identity,
        };

        if operands.is_empty() {
            return Ok((Vec::new(), Vec::new()));
        }
        let operands = operands
            .iter()
            .map(
                |&(parameter, reference, is_conformance)| SpecializationRegionOperand {
                    parameter,
                    reference,
                    is_conformance,
                },
            )
            .collect::<Vec<_>>();
        let mut operand_sites = Vec::with_capacity(operands.len());
        let mut slot_offsets = Vec::with_capacity(operands.len());
        let mut total_slots = 0usize;
        for operand in &operands {
            slot_offsets.push(total_slots);
            let sites = operand_regions(self, operand.reference, supplier)?;
            total_slots += sites.len();
            operand_sites.push(sites);
        }
        if total_slots == 0 {
            return Ok((
                operands.iter().map(|operand| operand.reference).collect(),
                Vec::new(),
            ));
        }

        let mut operand_region_formals = Vec::with_capacity(total_slots);
        if !operands.iter().any(|operand| operand.is_conformance) {
            for sites in &mut operand_sites {
                for site in sites.iter_mut() {
                    let ordinal = formals.len();
                    let region = LifetimeParameterIdentity {
                        declaration: instance,
                        ordinal,
                    };
                    let name = Identifier::generated(format!("@type-argument-region-{ordinal}"));
                    formals.push(name.clone());
                    site.name = name;
                    site.region = region;
                    operand_region_formals.push(region);
                }
            }
        } else {
            let mut uf = RegionUnionFind::new(total_slots);
            let template_decl = self.lifetime_declaration_owner(template_symbol);

            let find_slot =
                |op_idx: usize, reference: TypeReferenceHandle, slot: usize| -> Option<usize> {
                    operand_sites[op_idx]
                        .iter()
                        .position(|site| site.reference == reference && site.slot == slot)
                        .map(|pos| slot_offsets[op_idx] + pos)
                };

            fn resolve_scoped_lifetime(
                program: &TypedTrees,
                reference: TypeReferenceHandle,
                slot: usize,
                name: &str,
                fallback_owner: SymbolHandle,
                scopes: &[AppliedTypeIdentityScope<'_>],
            ) -> Option<LifetimeParameterIdentity> {
                let table = &program.type_reference_table;
                if let Some(region) = table
                    .operand_lifetimes(reference)
                    .get(slot)
                    .copied()
                    .filter(|region| region.declaration.is_valid())
                {
                    return apply_resolved_lifetime_parameter_identity(program, region, scopes)
                        .map(|(resolved, _)| resolved);
                }
                let operand_owner = table.operand_lifetime_owner(reference);
                let owner = if operand_owner.is_valid() {
                    operand_owner
                } else {
                    fallback_owner
                };
                applied_lifetime_parameter_identity_with_supplier(program, owner, name, scopes)
                    .map(|(resolved, _)| resolved)
            }

            #[derive(Clone, Copy)]
            enum ReqSide<'a> {
                Template {
                    owner: SymbolHandle,
                    scopes: &'a [AppliedTypeIdentityScope<'a>],
                },
                TypeOperand {
                    op_idx: usize,
                },
            }

            #[derive(Clone, Copy)]
            enum ActSide<'a> {
                ConformanceDecl {
                    owner: SymbolHandle,
                    scopes: &'a [AppliedTypeIdentityScope<'a>],
                },
                ConformanceArg {
                    op_idx: usize,
                },
            }

            #[allow(clippy::too_many_arguments)]
            fn equate_type_pair(
                program: &TypedTrees,
                template_decl: SymbolHandle,
                conformance_symbol: SymbolHandle,
                conformance_lt_count: usize,
                conformance_op_idx: usize,
                conformance_type_params: &[SymbolHandle],
                conformance_type_args: &[TypeReferenceHandle],
                operands: &[SpecializationRegionOperand],
                find_slot: &impl Fn(usize, TypeReferenceHandle, usize) -> Option<usize>,
                uf: &mut RegionUnionFind,
                req_ref: TypeReferenceHandle,
                req_side: ReqSide<'_>,
                act_ref: TypeReferenceHandle,
                act_side: ActSide<'_>,
                depth: usize,
            ) -> Result<(), &'static str> {
                if depth >= 64
                    || !program
                        .type_reference_table
                        .contains_type_reference(req_ref)
                    || !program
                        .type_reference_table
                        .contains_type_reference(act_ref)
                {
                    return Ok(());
                }
                let req_node = program.type_reference_table.type_reference(req_ref);
                let act_node = program.type_reference_table.type_reference(act_ref);
                if let TypeReferenceNode::Constrained { base_type, .. } = req_node {
                    return equate_type_pair(
                        program,
                        template_decl,
                        conformance_symbol,
                        conformance_lt_count,
                        conformance_op_idx,
                        conformance_type_params,
                        conformance_type_args,
                        operands,
                        find_slot,
                        uf,
                        *base_type,
                        req_side,
                        act_ref,
                        act_side,
                        depth + 1,
                    );
                }
                if let TypeReferenceNode::Constrained { base_type, .. } = act_node {
                    return equate_type_pair(
                        program,
                        template_decl,
                        conformance_symbol,
                        conformance_lt_count,
                        conformance_op_idx,
                        conformance_type_params,
                        conformance_type_args,
                        operands,
                        find_slot,
                        uf,
                        req_ref,
                        req_side,
                        *base_type,
                        act_side,
                        depth + 1,
                    );
                }
                if let ReqSide::Template { .. } = req_side
                    && let TypeReferenceNode::Named { symbol, .. } = req_node
                    && let Some(type_op_idx) = operands
                        .iter()
                        .position(|op| !op.is_conformance && op.parameter == *symbol)
                {
                    return equate_type_pair(
                        program,
                        template_decl,
                        conformance_symbol,
                        conformance_lt_count,
                        conformance_op_idx,
                        conformance_type_params,
                        conformance_type_args,
                        operands,
                        find_slot,
                        uf,
                        operands[type_op_idx].reference,
                        ReqSide::TypeOperand {
                            op_idx: type_op_idx,
                        },
                        act_ref,
                        act_side,
                        depth + 1,
                    );
                }
                if let ActSide::ConformanceDecl { .. } = act_side
                    && let TypeReferenceNode::Named { symbol, .. } = act_node
                    && let Some(param_idx) = conformance_type_params
                        .iter()
                        .position(|param| *param == *symbol)
                    && let Some(&arg_ref) = conformance_type_args.get(param_idx)
                {
                    return equate_type_pair(
                        program,
                        template_decl,
                        conformance_symbol,
                        conformance_lt_count,
                        conformance_op_idx,
                        conformance_type_params,
                        conformance_type_args,
                        operands,
                        find_slot,
                        uf,
                        req_ref,
                        req_side,
                        arg_ref,
                        ActSide::ConformanceArg {
                            op_idx: conformance_op_idx,
                        },
                        depth + 1,
                    );
                }

                let mut match_lifetime = |req_slot: usize,
                                          req_name: &str,
                                          act_slot: usize,
                                          act_name: &str|
                 -> Result<(), &'static str> {
                    let act_slot_id = match act_side {
                        ActSide::ConformanceDecl { owner, scopes } => {
                            let Some(region) = resolve_scoped_lifetime(
                                program, act_ref, act_slot, act_name, owner, scopes,
                            ) else {
                                return Ok(());
                            };
                            if region.declaration == conformance_symbol
                                && region.ordinal < conformance_lt_count
                            {
                                find_slot(
                                    conformance_op_idx,
                                    operands[conformance_op_idx].reference,
                                    region.ordinal,
                                )
                            } else {
                                None
                            }
                        }
                        ActSide::ConformanceArg { op_idx } => find_slot(op_idx, act_ref, act_slot),
                    };
                    let Some(act_slot_id) = act_slot_id else {
                        return Ok(());
                    };
                    match req_side {
                        ReqSide::Template { owner, scopes } => {
                            if let Some(region) = resolve_scoped_lifetime(
                                program, req_ref, req_slot, req_name, owner, scopes,
                            ) && region.declaration == template_decl
                            {
                                uf.pin(act_slot_id, region)?;
                            }
                        }
                        ReqSide::TypeOperand { op_idx } => {
                            if let Some(type_slot_id) = find_slot(op_idx, req_ref, req_slot) {
                                uf.union(type_slot_id, act_slot_id)?;
                            }
                        }
                    }
                    Ok(())
                };

                match (req_node, act_node) {
                    (
                        TypeReferenceNode::Reference {
                            lifetime: req_lt,
                            referee: req_inner,
                            ..
                        },
                        TypeReferenceNode::Reference {
                            lifetime: act_lt,
                            referee: act_inner,
                            ..
                        },
                    ) => {
                        if let (Some(req_name), Some(act_name)) = (req_lt, act_lt) {
                            match_lifetime(0, req_name.as_str(), 0, act_name.as_str())?;
                        }
                        equate_type_pair(
                            program,
                            template_decl,
                            conformance_symbol,
                            conformance_lt_count,
                            conformance_op_idx,
                            conformance_type_params,
                            conformance_type_args,
                            operands,
                            find_slot,
                            uf,
                            *req_inner,
                            req_side,
                            *act_inner,
                            act_side,
                            depth + 1,
                        )
                    }
                    (
                        TypeReferenceNode::Generic {
                            base_symbol: req_base,
                            lifetime_arguments: req_lts,
                            arguments: req_args,
                            ..
                        },
                        TypeReferenceNode::Generic {
                            base_symbol: act_base,
                            lifetime_arguments: act_lts,
                            arguments: act_args,
                            ..
                        },
                    ) if req_base == act_base && req_lts.len() == act_lts.len() => {
                        for (slot, (req_name, act_name)) in
                            req_lts.iter().zip(act_lts.iter()).enumerate()
                        {
                            match_lifetime(slot, req_name.as_str(), slot, act_name.as_str())?;
                        }
                        let req_children = program
                            .type_reference_table
                            .type_reference_handles(*req_args);
                        let act_children = program
                            .type_reference_table
                            .type_reference_handles(*act_args);
                        if req_children.len() == act_children.len() {
                            for (&req_child, &act_child) in
                                req_children.iter().zip(act_children.iter())
                            {
                                equate_type_pair(
                                    program,
                                    template_decl,
                                    conformance_symbol,
                                    conformance_lt_count,
                                    conformance_op_idx,
                                    conformance_type_params,
                                    conformance_type_args,
                                    operands,
                                    find_slot,
                                    uf,
                                    req_child,
                                    req_side,
                                    act_child,
                                    act_side,
                                    depth + 1,
                                )?;
                            }
                        }
                        Ok(())
                    }
                    (
                        TypeReferenceNode::Slice {
                            element_type: req_el,
                        },
                        TypeReferenceNode::Slice {
                            element_type: act_el,
                        },
                    )
                    | (
                        TypeReferenceNode::FixedArray {
                            element_type: req_el,
                            ..
                        },
                        TypeReferenceNode::FixedArray {
                            element_type: act_el,
                            ..
                        },
                    ) => equate_type_pair(
                        program,
                        template_decl,
                        conformance_symbol,
                        conformance_lt_count,
                        conformance_op_idx,
                        conformance_type_params,
                        conformance_type_args,
                        operands,
                        find_slot,
                        uf,
                        *req_el,
                        req_side,
                        *act_el,
                        act_side,
                        depth + 1,
                    ),
                    _ => Ok(()),
                }
            }

            for (op_idx, operand) in operands.iter().enumerate() {
                if !operand.is_conformance {
                    continue;
                }
                let TypeReferenceNode::Generic {
                    base_symbol,
                    arguments,
                    ..
                } = *self.type_reference_table.type_reference(operand.reference)
                else {
                    continue;
                };
                let Some(declaration) = self.data_type_parameter_by_symbol(operand.parameter)
                else {
                    continue;
                };
                let (
                    raw_required,
                    decl_actual,
                    conformance_symbol,
                    conformance_lt_count,
                    conformance_type_params,
                ) = match &declaration.kind {
                    TypeParameterKind::Const {
                        type_reference: param_type,
                    } => {
                        let Some(conformance) = self.conformance_by_symbol(base_symbol) else {
                            continue;
                        };
                        let Some(raw_required) =
                            self.static_record_schema(*param_type, template_symbol)
                        else {
                            continue;
                        };
                        let Some(decl_actual) =
                            AppliedTraitScope::from_conformance(self, conformance)
                        else {
                            continue;
                        };
                        let type_params = self
                            .conformance_type_parameters(conformance)
                            .iter()
                            .map(|parameter| parameter.symbol)
                            .collect::<Vec<_>>();
                        (
                            raw_required,
                            decl_actual,
                            conformance.symbol,
                            conformance.lifetime_parameters.len(),
                            type_params,
                        )
                    }
                    TypeParameterKind::Machine {
                        contract:
                            crate::source_state::data::MachineParameterContract::Nominal {
                                receiving_trait,
                                receiving_arguments,
                                requirement,
                                ..
                            },
                    } => {
                        let Some(trait_def) = self.trait_definition_by_symbol(*receiving_trait)
                        else {
                            continue;
                        };
                        let Some(raw_required) = AppliedTraitScope::new(
                            self,
                            trait_def,
                            crate::source_state::trait_definition::TraitApplicationArguments {
                                lexical_owner: template_symbol,
                                enclosing_data_applications: &[],
                                arguments: receiving_arguments,
                                lifetimes: &[],
                            },
                        ) else {
                            continue;
                        };
                        let Some(machine) = self.machine_by_own_or_state_symbol(base_symbol) else {
                            continue;
                        };
                        let Some((decl_actual, lt_owner, lt_count)) = self
                            .owned_conformance_realization(machine.symbol)
                            .filter(|(_, row)| row.requirement == *requirement)
                            .and_then(|(conformance, _)| {
                                AppliedTraitScope::from_conformance(self, conformance).map(
                                    |scope| {
                                        (
                                            scope,
                                            conformance.symbol,
                                            conformance.lifetime_parameters.len(),
                                        )
                                    },
                                )
                            })
                            .or_else(|| {
                                let owner = self.lifetime_declaration_owner(machine.symbol);
                                self.machine_trait_conformances(machine)
                                    .iter()
                                    .find(|row| row.requirement_symbol == *requirement)
                                    .and_then(|row| {
                                        AppliedTraitScope::from_machine_conformance(
                                            self, machine, row,
                                        )
                                        .map(|scope| {
                                            (scope, owner, machine.lifetime_parameters.len())
                                        })
                                    })
                            })
                        else {
                            continue;
                        };
                        (raw_required, decl_actual, lt_owner, lt_count, Vec::new())
                    }
                    _ => continue,
                };
                let proj_actual =
                    if decl_actual.declaration.symbol == raw_required.declaration.symbol {
                        decl_actual
                    } else if let Some(inherited) =
                        decl_actual.declaring_scope(self, raw_required.declaration.symbol)
                    {
                        inherited
                    } else {
                        continue;
                    };
                let conformance_type_args =
                    self.type_reference_table.type_reference_handles(arguments);

                let outcome: Result<(), &'static str> =
                    raw_required.with_identity_scopes(self, |req_scopes| {
                        proj_actual.with_identity_scopes(self, |act_scopes| {
                            for parameter in &raw_required.declaration.lifetime_parameters {
                                let Some((req_region, _)) =
                                    applied_lifetime_parameter_identity_with_supplier(
                                        self,
                                        raw_required.declaration.symbol,
                                        parameter.as_str(),
                                        req_scopes,
                                    )
                                else {
                                    continue;
                                };
                                let Some((act_region, _)) =
                                    applied_lifetime_parameter_identity_with_supplier(
                                        self,
                                        proj_actual.declaration.symbol,
                                        parameter.as_str(),
                                        act_scopes,
                                    )
                                else {
                                    continue;
                                };
                                if req_region.declaration == template_decl
                                    && act_region.declaration == conformance_symbol
                                    && act_region.ordinal < conformance_lt_count
                                    && let Some(act_slot_id) =
                                        find_slot(op_idx, operand.reference, act_region.ordinal)
                                {
                                    uf.pin(act_slot_id, req_region)?;
                                }
                            }
                            for parameter in self.trait_type_parameters(raw_required.declaration) {
                                let Some((req_ref, req_outer)) = raw_required
                                    .supplied_parameter_application(self, parameter.symbol)
                                else {
                                    continue;
                                };
                                if self.trait_argument_uses_index_value(&parameter.kind, req_ref) {
                                    continue;
                                }
                                let Some((act_ref, act_outer)) = proj_actual
                                    .supplied_parameter_application(self, parameter.symbol)
                                else {
                                    continue;
                                };
                                equate_type_pair(
                                    self,
                                    template_decl,
                                    conformance_symbol,
                                    conformance_lt_count,
                                    op_idx,
                                    &conformance_type_params,
                                    conformance_type_args,
                                    &operands,
                                    &find_slot,
                                    &mut uf,
                                    req_ref,
                                    ReqSide::Template {
                                        owner: raw_required.argument_owner,
                                        scopes: &req_scopes[..req_outer],
                                    },
                                    act_ref,
                                    ActSide::ConformanceDecl {
                                        owner: proj_actual.argument_owner,
                                        scopes: &act_scopes[..act_outer],
                                    },
                                    0,
                                )?;
                            }
                            Ok(())
                        })
                    });
                outcome?;
            }

            let mut class_formal: Vec<Option<(Identifier, LifetimeParameterIdentity)>> =
                vec![None; total_slots];
            let mut flat_slot = 0usize;
            for sites in &mut operand_sites {
                for site in sites.iter_mut() {
                    let root = uf.find(flat_slot);
                    if class_formal[root].is_none() {
                        let assigned = if let Some(declared) = uf.pinned[root] {
                            let name = lifetime_parameter_name(self, declared)
                                .ok_or("declared lifetime formal lost its name")?
                                .clone();
                            (name, declared)
                        } else {
                            let ordinal = formals.len();
                            let region = LifetimeParameterIdentity {
                                declaration: instance,
                                ordinal,
                            };
                            let name =
                                Identifier::generated(format!("@type-argument-region-{ordinal}"));
                            formals.push(name.clone());
                            (name, region)
                        };
                        class_formal[root] = Some(assigned);
                    }
                    let (name, region) = class_formal[root]
                        .as_ref()
                        .expect("root class formal initialized above");
                    site.name = name.clone();
                    site.region = *region;
                    operand_region_formals.push(*region);
                    flat_slot += 1;
                }
            }
        }

        let mut references = Vec::with_capacity(operands.len());
        for (operand, sites) in operands.iter().zip(operand_sites) {
            if sites.is_empty() {
                references.push(operand.reference);
                continue;
            }
            let mut application = CallableApplication {
                specialized_regions: sites.into(),
                region_scope: supplier,
                ..Default::default()
            };
            let generalized = application.type_reference(self, operand.reference)?;
            if !application.specialized_regions.is_empty() {
                return Err("specialization did not bind every supplied type region");
            }
            references.push(generalized);
        }

        Ok((references, operand_region_formals))
    }

    fn executable_lifetime_counts(&self, owner: SymbolHandle) -> (SymbolHandle, usize, usize) {
        let declaration = self.lifetime_declaration_owner(owner);
        let declared = declaration_lifetime_parameters(self, declaration).map_or(0, <[_]>::len);
        let count = self
            .machine_by_symbol(owner)
            .map(|machine| machine.lifetime_parameters.len())
            .or_else(|| {
                self.closed_requirement_application(owner)
                    .map(|closed| closed.signature.lifetime_parameters.len())
            })
            .map_or(declared, |len| len.max(declared));
        (declaration, declared, count)
    }

    /// Regions of the original declaration keep its identity. Extra formals
    /// for static type operands belong to the generated executable.
    pub fn executable_lifetime_parameters(
        &self,
        owner: SymbolHandle,
    ) -> Vec<LifetimeParameterIdentity> {
        let (declaration, declared, count) = self.executable_lifetime_counts(owner);
        (0..count)
            .map(|ordinal| LifetimeParameterIdentity {
                declaration: if ordinal < declared {
                    declaration
                } else {
                    owner
                },
                ordinal,
            })
            .collect()
    }

    /// The same region positions that were generalized when creating the
    /// executable or closed requirement are now bound using this call's own
    /// retained type and applied-conformance operands. An elided field lifetime
    /// leaves its formal free for the runtime argument to supply.
    pub fn specialization_type_argument_regions(
        &self,
        instance: SymbolHandle,
        application: StaticMachineApplicationHandle,
    ) -> Result<Vec<(LifetimeParameterIdentity, LifetimeParameterIdentity)>, &'static str> {
        let (binding_application, operand_region_formals) =
            if let Some(specialization) = self.machine_specialization(instance) {
                (
                    specialization.binding_application,
                    specialization.operand_region_formals.as_slice(),
                )
            } else if let Some(closed) = self.closed_requirement_application(instance) {
                (closed.application, &[][..])
            } else {
                return Ok(Vec::new());
            };
        let extra_range = if operand_region_formals.is_empty() {
            let (declaration, declared, count) = self.executable_lifetime_counts(instance);
            let start = if declaration == instance { 0 } else { declared };
            if start >= count {
                return Ok(Vec::new());
            }
            start..count
        } else {
            0..0
        };
        let table = &self.expression_table;
        if !table.static_machine_application_is_valid(application) {
            return Err(
                "a specialization with type-argument regions needs its invoking application",
            );
        }
        let source = table.static_machine_application(application);
        let original = table.static_machine_application(binding_application);
        if source.binding_declaration != original.binding_declaration {
            return Err("specialization region arguments name a different declaration");
        }
        let bindings = table.static_machine_application_bindings(application);
        if !operand_region_formals.is_empty() {
            let actual = static_binding_regions(self, bindings, source.lexical_owner)?;
            if actual.len() != operand_region_formals.len() {
                return Err("specialization has another set of type-argument region positions");
            }
            let mut bound: Vec<(LifetimeParameterIdentity, LifetimeParameterIdentity)> =
                Vec::with_capacity(operand_region_formals.len());
            for (&formal, actual_region) in operand_region_formals.iter().zip(actual) {
                let Some(actual_region) = actual_region else {
                    continue;
                };
                if let Some((_, existing)) = bound.iter().find(|(existing, _)| *existing == formal)
                {
                    if *existing != actual_region {
                        return Err(
                            "specialization region arguments disagree on a shared lifetime formal",
                        );
                    }
                } else {
                    bound.push((formal, actual_region));
                }
            }
            return Ok(bound);
        }
        let mut actual = Vec::with_capacity(extra_range.len());
        let mut scratch = Vec::new();
        for binding in bindings {
            if let StaticMachineBindingValue::Type(reference) = binding.value {
                scratch.clear();
                append_operand_regions(self, reference, source.lexical_owner, &mut scratch)?;
                actual.extend(scratch.iter().map(RegionUse::supplied_type_region));
            }
        }
        if actual.len() != extra_range.len() {
            return Err("specialization has another set of type-argument region positions");
        }
        Ok(extra_range
            .map(|ordinal| LifetimeParameterIdentity {
                declaration: instance,
                ordinal,
            })
            .zip(actual)
            .filter_map(|(formal, actual)| actual.map(|actual| (formal, actual)))
            .collect())
    }
}
