use crate::source_state::{
    TypedTrees,
    types::{TypeReferenceHandle, TypeReferenceNode},
};
use symbols::SymbolHandle;

/// The target layouts evaluated against one typed program. Materialization
/// can return these rows without receiving mutable access to the declarations,
/// expressions or specializations that stage 04 will freeze.
pub struct EvaluatedLayoutTables {
    source: u64,
    layouts: Vec<crate::PlanLaidLayout>,
    targets: arena::RootedArena<crate::PlanLaidTargetLayout>,
    fields: arena::RootedArena<crate::PlanLaidSchemaField>,
    cases: arena::RootedArena<crate::PlanLaidSchemaCase>,
    retired: arena::RootedArena<crate::PlanLaidRetiredIdentity>,
    requests: Vec<(SymbolHandle, source_text::SourceSpan)>,
}

impl EvaluatedLayoutTables {
    pub fn from_evaluated(program: TypedTrees) -> Self {
        Self {
            source: program.identity.get(),
            layouts: program.plan_laid_layouts,
            targets: program.plan_laid_target_layouts,
            fields: program.plan_laid_schema_fields,
            cases: program.plan_laid_schema_cases,
            retired: program.plan_laid_retired_identities,
            requests: program
                .deferred_refusals
                .iter()
                .filter(|row| {
                    row.request == crate::deferred_refusals::DeferredRequest::LayoutPolicyStorage
                })
                .map(|row| (row.declaration, row.source_span))
                .collect(),
        }
    }

    pub fn install(self, program: &mut TypedTrees) -> Result<(), &'static str> {
        if self.source != program.identity.get() {
            return Err("layout inputs belong to another typed source");
        }
        program.plan_laid_layouts = self.layouts;
        program.plan_laid_target_layouts = self.targets;
        program.plan_laid_schema_fields = self.fields;
        program.plan_laid_schema_cases = self.cases;
        program.plan_laid_retired_identities = self.retired;
        let request = crate::deferred_refusals::DeferredRequest::LayoutPolicyStorage;
        program
            .deferred_refusals
            .retain(|row| row.request != request);
        for (declaration, span) in self.requests {
            program.record_deferred_refusal(declaration, request, span);
        }
        Ok(())
    }
}

#[derive(Debug, Clone, Copy)]
pub struct LayoutStorageArguments {
    pub application: TypeReferenceHandle,
    pub semantic_type: TypeReferenceHandle,
    pub policy: TypeReferenceHandle,
    pub contract: SymbolHandle,
}

#[derive(Debug, Clone, Copy)]
pub enum LayoutPolicyError {
    MissingEvidence(&'static str),
    WrongSemanticType,
}

impl LayoutPolicyError {
    pub fn message(self) -> &'static str {
        match self {
            Self::MissingEvidence(reason) => reason,
            Self::WrongSemanticType => "selected layout policy belongs to another semantic type",
        }
    }
}

impl From<&'static str> for LayoutPolicyError {
    fn from(reason: &'static str) -> Self {
        Self::MissingEvidence(reason)
    }
}

impl TypedTrees {
    pub fn field_layout_source(
        &self,
        mut reference: TypeReferenceHandle,
    ) -> crate::source_state::PlanLaidFieldLayoutSource {
        loop {
            if self.primitive_type_reference(reference).is_some() {
                return crate::source_state::PlanLaidFieldLayoutSource::Scalar;
            }
            reference = self
                .type_reference_table
                .unconstrained_type_reference(reference);
            if !self.plan_laid_layouts.is_empty()
                && self.layout_storage_arguments(reference).is_some()
                && self
                    .plan_laid_layout_for_type(reference)
                    .is_some_and(|plan| {
                        matches!(
                            plan.realizations,
                            crate::source_state::PlanLaidRealizations::TargetInputs(_)
                        )
                    })
            {
                return crate::source_state::PlanLaidFieldLayoutSource::Explicit;
            }
            match self.type_reference_table.type_reference(reference) {
                TypeReferenceNode::FixedArray { element_type, .. }
                    if self.closed_fixed_array_length(reference).is_some() =>
                {
                    reference = *element_type
                }
                _ => return crate::source_state::PlanLaidFieldLayoutSource::Default,
            }
        }
    }

    pub fn native_data_declaration_identity(
        &self,
        data: &crate::source_state::data::DataDefinition,
    ) -> Result<String, String> {
        self.normalized_hermetic_symbol_identity(data.symbol)
            .or_else(|reason| {
                let origin = data.generic_instance.ok_or_else(|| reason.clone())?;
                let TypeReferenceNode::Generic { base_symbol, .. } =
                    self.type_reference_table.type_reference(origin)
                else {
                    return Err(reason);
                };
                if !base_symbol.is_valid() || *base_symbol == data.symbol {
                    return Err(reason);
                }
                self.normalized_hermetic_symbol_identity(*base_symbol)?;
                let mut pending =
                    crate::source_state::references::collect_type_symbol_dependencies(self, origin);
                let mut seen = SeenSymbolSet::new();
                while let Some(symbol) = pending.pop() {
                    if !seen.insert((symbol.arena_index(), symbol.generation())) {
                        continue;
                    }
                    if self.symbols.builtin_type_atom(symbol).is_some() {
                        continue;
                    }
                    let Err(reason) = self.normalized_hermetic_symbol_identity(symbol) else {
                        continue;
                    };
                    let instance = self
                        .data_definition_by_symbol(symbol)
                        .and_then(|data| data.generic_instance)
                        .ok_or_else(|| reason.clone())?;
                    let TypeReferenceNode::Generic { base_symbol, .. } =
                        self.type_reference_table.type_reference(instance)
                    else {
                        return Err(reason);
                    };
                    if !base_symbol.is_valid() || *base_symbol == symbol {
                        return Err(reason);
                    }
                    self.normalized_hermetic_symbol_identity(*base_symbol)?;
                    pending.extend(
                        crate::source_state::references::collect_type_symbol_dependencies(
                            self, instance,
                        ),
                    );
                }
                Ok(format!(
                    "closed-data-instance::{}",
                    self.package_qualified_type_identity_text(origin)
                ))
            })
    }
    /*
        Whether `symbol` is the opaque core layout data the sealed
        intrinsic catalog names as `data`.
    */
    pub fn core_layout_declaration(
        &self,
        symbol: SymbolHandle,
        data: language_core::sealed_intrinsics::SealedIntrinsic,
    ) -> bool {
        self.symbols.sealed_intrinsic(symbol) == Some(data)
            && self
                .data_definition_by_symbol(symbol)
                .is_some_and(|definition| {
                    definition.supply_mode == language_core::DataSupplyMode::BoundaryOpaque
                })
    }

    pub fn layout_storage_arguments(
        &self,
        reference: TypeReferenceHandle,
    ) -> Option<LayoutStorageArguments> {
        let mut application = self
            .type_reference_table
            .unconstrained_type_reference(reference);
        if let TypeReferenceNode::Named { symbol, .. } =
            self.type_reference_table.type_reference(application)
        {
            application = self.data_definition_by_symbol(*symbol)?.generic_instance?;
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
        if !lifetime_arguments.is_empty()
            || self.symbols.sealed_intrinsic(*base_symbol)
                != Some(language_core::sealed_intrinsics::SealedIntrinsic::LayoutStorageData)
        {
            return None;
        }
        let [semantic_type, policy_arg] =
            self.type_reference_table.type_reference_handles(*arguments)
        else {
            return None;
        };
        let constructor = self.data_definition_by_symbol(*base_symbol)?;
        if constructor.supply_mode != language_core::DataSupplyMode::BoundaryOpaque {
            return None;
        }
        let [semantic, policy] = self.data_type_parameters(constructor).as_array()?;
        if semantic.kind != crate::source_state::data::TypeParameterKind::Type {
            return None;
        }
        let (contract_symbol, semantic_argument) = match policy.kind {
            crate::source_state::data::TypeParameterKind::Implementation => {
                let [bound] = constructor.conformance_bounds.as_slice() else {
                    return None;
                };
                if bound.binder != policy.symbol
                    || !bound.lifetime_arguments.is_empty()
                    || bound.arguments.len() != 1
                {
                    return None;
                }
                (bound.trait_symbol, bound.arguments[0])
            }
            crate::source_state::data::TypeParameterKind::Const { type_reference } => {
                let TypeReferenceNode::Generic {
                    base_symbol,
                    lifetime_arguments,
                    arguments,
                    ..
                } = self.type_reference_table.type_reference(type_reference)
                else {
                    return None;
                };
                let [semantic_argument] =
                    self.type_reference_table.type_reference_handles(*arguments)
                else {
                    return None;
                };
                if !lifetime_arguments.is_empty() {
                    return None;
                }
                (*base_symbol, *semantic_argument)
            }
            _ => return None,
        };
        // During stage-03 typing, a domain-qualified `LayoutStorage<T, L>` in a
        // data, domain, or trait declaration can be checked before `FixedLayout`
        // is lowered into `self.traits` (for example when a user or system file
        // is parsed before `core/layout.omg`). Fall back to `self.symbols`,
        // which already carries the resolved toolchain trait symbol and source.
        let is_fixed_layout = match self.trait_definition_by_symbol(contract_symbol) {
            Some(contract) => !contract.is_boundary && contract.name.as_str() == "FixedLayout",
            None => {
                self.symbols.symbols().nodes().is_valid(contract_symbol)
                    && self.symbols.get(contract_symbol).kind == symbols::SymbolKind::Trait
                    && self.symbols.name(contract_symbol) == "FixedLayout"
            }
        };
        if !is_fixed_layout
            || self.symbols.symbol_source_origin(contract_symbol)
                != Some(source_admission::SourceOrigin::Toolchain)
            || self.symbols.symbol_source_span(contract_symbol)?.source_id
                != self
                    .symbols
                    .symbol_source_span(constructor.symbol)?
                    .source_id
            || self.type_reference_table.type_symbol(semantic_argument) != semantic.symbol
        {
            return None;
        }
        Some(LayoutStorageArguments {
            application,
            semantic_type: *semantic_type,
            policy: *policy_arg,
            contract: contract_symbol,
        })
    }

    pub fn plan_laid_layout_for_type(
        &self,
        reference: TypeReferenceHandle,
    ) -> Option<&crate::source_state::PlanLaidLayout> {
        if self.plan_laid_layouts.is_empty() {
            return None;
        }
        let reference = self.type_reference_table.peeled_type_reference(reference);
        let identity = self.normalized_type_identity(reference);
        self.plan_laid_layouts.iter().find(|plan| {
            plan.application.is_valid()
                && self.normalized_type_identity(plan.application) == identity
        })
    }
}

impl LayoutStorageArguments {
    pub fn argument_owner(
        &self,
        program: &TypedTrees,
        argument: TypeReferenceHandle,
    ) -> SymbolHandle {
        if !program.data_implementation_applications.is_empty() {
            let application = program.normalized_type_identity(self.application);
            if let Some(owner) =
                program
                    .data_implementation_applications
                    .iter()
                    .find_map(|(_, demand)| {
                        (program.normalized_type_identity(demand.source_application) == application)
                            .then_some(demand.lexical_owner)
                    })
            {
                return owner;
            }
        }
        program
            .type_reference_table
            .operand_lifetime_owner(argument)
    }

    /// Resolve FixedLayout<T> through the selected policy's own binder
    /// environment. This is a source obligation even without target facts.
    pub fn plan_requirement(
        &self,
        program: &TypedTrees,
        requester: SymbolHandle,
    ) -> Result<SymbolHandle, LayoutPolicyError> {
        use crate::source_state::type_identity::portable_applied_type_identity;
        let contract = program
            .trait_definition_by_symbol(self.contract)
            .ok_or("layout storage lost its exact core contract")?;
        let Some([parameter]) = program.trait_type_parameters(contract).as_array() else {
            return Err("core layout contract lost its exact semantic parameter".into());
        };
        let Some([requirement]) = program.trait_machine_signatures(contract).as_array() else {
            return Err("fixed layout contract has no exact plan requirement".into());
        };
        let policy = program
            .applied_requirement_scope(requester, self.policy)
            .and_then(|scope| scope.declaring_scope(program, self.contract))
            .ok_or("selected policy does not retain the core layout application")?;
        let selected = policy
            .portable_parameter_identity(program, parameter.symbol)
            .ok_or("layout policy lost its complete applied semantic argument")?;
        let semantic = portable_applied_type_identity(program, self.semantic_type, requester, &[])
            .ok_or("layout storage lost its complete semantic argument")?;
        if selected != semantic {
            return Err(LayoutPolicyError::WrongSemanticType);
        }
        Ok(requirement.symbol)
    }

    pub fn native_semantic_identity(&self, program: &TypedTrees) -> Result<String, String> {
        use crate::source_state::type_identity::{
            IndexIdentityArgument, portable_applied_index_identity,
        };
        let owner = self.argument_owner(program, self.semantic_type);
        let identity = portable_applied_index_identity(
            program,
            IndexIdentityArgument::TypeArgument(self.semantic_type),
            owner,
            &[],
        )
        .ok_or("native layout lost its complete semantic argument identity")?;
        program
            .type_identity_text(identity)
            .ok_or("native layout lost its semantic argument coordinate".into())
    }

    pub fn native_policy_identity(&self, program: &TypedTrees) -> Result<String, String> {
        use crate::source_state::type_identity::{
            IndexIdentityArgument, portable_applied_index_identity,
        };
        let selected = program.static_operand_from_type_reference(self.policy)?;
        let owner = self.argument_owner(program, self.policy);
        let identity = portable_applied_index_identity(
            program,
            IndexIdentityArgument::StaticArgument(&selected),
            owner,
            &[],
        )
        .ok_or("native layout has no complete selected implementation identity")?;
        program
            .type_identity_text(identity)
            .ok_or("native layout lost its selected implementation coordinate".into())
    }

    pub fn native_data_identity(
        &self,
        program: &TypedTrees,
        data: &crate::source_state::data::DataDefinition,
        policy: &str,
    ) -> Result<String, String> {
        program.native_data_declaration_identity(data).or_else(|_| {
            program
                .normalized_hermetic_symbol_identity(data.symbol)
                .map(|schema| format!("closed-plan-laid-data::{policy}::{schema}"))
        })
    }
}

const INLINE_SEEN_SYMBOL_LIMIT: usize = 16;

enum SeenSymbolSet {
    Inline {
        entries: [(u32, u32); INLINE_SEEN_SYMBOL_LIMIT],
        count: usize,
    },
    Spilled {
        slots: Vec<Option<(u32, u32)>>,
        occupied_count: usize,
    },
}

fn symbol_key_hash(key: (u32, u32)) -> usize {
    let mut mixed = (key.0 as u64) ^ ((key.1 as u64) << 17);
    mixed ^= mixed >> 16;
    let low = mixed & 4_294_967_295u64;
    mixed ^= low << 11;
    mixed ^= mixed >> 19;
    mixed as usize
}

impl SeenSymbolSet {
    fn new() -> Self {
        Self::Inline {
            entries: [(0, 0); INLINE_SEEN_SYMBOL_LIMIT],
            count: 0,
        }
    }

    fn insert(&mut self, key: (u32, u32)) -> bool {
        match self {
            Self::Inline { entries, count } => {
                for existing in &entries[..*count] {
                    if *existing == key {
                        return false;
                    }
                }
                if *count < INLINE_SEEN_SYMBOL_LIMIT {
                    entries[*count] = key;
                    *count += 1;
                    return true;
                }
                let mut slots = vec![None; 64];
                for existing in &entries[..*count] {
                    insert_into_open_slots(&mut slots, *existing);
                }
                let inserted = insert_into_open_slots(&mut slots, key);
                let occupied_count = *count + usize::from(inserted);
                *self = Self::Spilled {
                    slots,
                    occupied_count,
                };
                inserted
            }
            Self::Spilled {
                slots,
                occupied_count,
            } => {
                if (*occupied_count + 1) * 10 >= slots.len() * 7 {
                    let mut grown = vec![None; slots.len() * 2];
                    for existing in slots.iter().copied().flatten() {
                        insert_into_open_slots(&mut grown, existing);
                    }
                    *slots = grown;
                }
                let inserted = insert_into_open_slots(slots, key);
                if inserted {
                    *occupied_count += 1;
                }
                inserted
            }
        }
    }
}

fn insert_into_open_slots(slots: &mut [Option<(u32, u32)>], key: (u32, u32)) -> bool {
    let mask = slots.len() - 1;
    let mut slot_index = symbol_key_hash(key) & mask;
    loop {
        match slots[slot_index] {
            None => {
                slots[slot_index] = Some(key);
                return true;
            }
            Some(existing) if existing == key => return false,
            Some(_) => slot_index = (slot_index + 1) & mask,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::SeenSymbolSet;

    #[test]
    fn seen_symbol_set_handles_inline_spill_and_growth() {
        let mut seen = SeenSymbolSet::new();
        for arena_index in (0u32..80).rev() {
            assert!(seen.insert((arena_index, 1)));
            assert!(!seen.insert((arena_index, 1)));
        }
        // Same arena_index with a different generation is distinct.
        for arena_index in 0u32..80 {
            assert!(seen.insert((arena_index, 2)));
            assert!(!seen.insert((arena_index, 2)));
            assert!(!seen.insert((arena_index, 1)));
        }
    }
}
