//! Runtime machine values retain a structural contract independently of targets.
//!
//! The declaration coordinate is a lowering memo, not a semantic identity. Copies
//! and applications own new contract rows and clear that coordinate. A complete
//! normalized contract supplies type identity after recursive lowering finishes.

use arena::Handle;
use symbols::SymbolHandle;

pub type RuntimeCallableContractHandle = Handle<RuntimeCallableContract>;

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct RuntimeCallableContract {
    pub signature: crate::source_state::signature::StateSignature,
    pub lexical_owner: SymbolHandle,
    pub resolved_source: Option<(u32, u32)>,
}

/// An explicit requirement binding route, `(machine satisfies Trait<Args>::member)`
/// or a standalone declared conformer's route. Kept on the selection across
/// copies, projections, returns, and widening to structural types.
#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct ExplicitRequirementBinding {
    pub trait_symbol: SymbolHandle,
    pub declaring_trait_symbol: SymbolHandle,
    pub trait_arguments: Vec<crate::source_state::types::TypeReferenceHandle>,
    pub requirement_symbol: SymbolHandle,
}

/// An exact named application awaiting ordinary checked contract refinement.
/// Selecting code constructs a value; it does not invoke the selected body.
#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct MachineValue {
    pub type_reference: crate::source_state::types::TypeReferenceHandle,
    pub selected: crate::source_state::expression::StaticMachineArgument,
    pub application: crate::source_state::static_applications::StaticMachineApplicationHandle,
    pub conformance: SymbolHandle,
    pub requirement: SymbolHandle,
    pub requirement_binding: Option<Box<ExplicitRequirementBinding>>,
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, record_storage::Record)]
pub struct RuntimeCallBinding {
    pub callee: crate::source_state::expression::ExpressionHandle,
    pub contract: RuntimeCallableContractHandle,
}

impl crate::source_state::expression::TableCallExpression {}

impl crate::source_state::TypedTrees {
    pub fn runtime_callable_contract(
        &self,
        contract: RuntimeCallableContractHandle,
    ) -> &RuntimeCallableContract {
        self.runtime_callable_contracts.get(contract)
    }

    /// Follow a chain of `const` aliases (`const clear_a = (clear satisfies A::clear);`)
    /// to its underlying bound callable selection, rejecting cycles.
    pub fn named_bound_callable_selection(
        &self,
        mut symbol: SymbolHandle,
    ) -> Result<Option<MachineValue>, String> {
        use crate::source_state::expression::ExpressionNode;
        let first = symbol;
        let mut hops = 0usize;
        let mut visited: Option<Vec<SymbolHandle>> = None;
        while let Some(constant) = self.const_declaration_by_symbol(symbol) {
            if hops > 0
                && (symbol == first || visited.as_ref().is_some_and(|seen| seen.contains(&symbol)))
            {
                return Err("constant bound callable depends on its own value".into());
            }
            let initializer = constant.authored_initializer;
            if !self.expression_table.expression_is_valid(initializer) {
                return Ok(None);
            }
            match self.expression_table.expression(initializer) {
                ExpressionNode::MachineValue(value) if value.requirement.is_valid() => {
                    return Ok(Some((**value).clone()));
                }
                ExpressionNode::Name(path) if path.symbol.is_valid() => {
                    if hops >= 1 {
                        visited.get_or_insert_with(Vec::new).push(symbol);
                    }
                    hops += 1;
                    symbol = path.symbol;
                }
                _ => return Ok(None),
            }
        }
        Ok(None)
    }
}

impl RuntimeCallBinding {
    pub fn signature<'program>(
        &self,
        program: &'program crate::source_state::TypedTrees,
    ) -> Result<&'program crate::source_state::signature::StateSignature, &'static str> {
        if !program.runtime_callable_contracts.is_valid(self.contract) {
            return Err("runtime call has no current callable contract");
        }
        Ok(&program
            .runtime_callable_contracts
            .get(self.contract)
            .signature)
    }
}

/// Source coordinates accelerate lowering; the pointed-to row remains authoritative.
#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct RuntimeCallableLowering {
    sources: Vec<RuntimeCallableContractHandle>,
    // Only requirements actually named as runtime types have rows here.
    requirements: Vec<((u32, u32), RuntimeCallableContractHandle)>,
    pending_requirements: Vec<RuntimeCallableContractHandle>,
    // Generic requirement types applied to explicit trait arguments (such as
    // `(encode satisfies Codec<Message>::encode)`).
    pending_applied_requirements: Vec<(
        RuntimeCallableContractHandle,
        SymbolHandle,
        Vec<crate::source_state::types::TypeReferenceHandle>,
    )>,
}

impl RuntimeCallableLowering {
    pub fn rebuild_source_rows(
        &mut self,
        contracts: &arena::RootedArena<RuntimeCallableContract>,
    ) -> Result<(), &'static str> {
        self.sources.clear();
        if let Some(max_index) = contracts
            .iter()
            .filter_map(|(_, contract)| contract.resolved_source.map(|(index, _)| index as usize))
            .max()
        {
            self.sources
                .resize(max_index + 1, RuntimeCallableContractHandle::invalid());
            for (handle, contract) in contracts.iter() {
                if let Some((index, _)) = contract.resolved_source {
                    self.retain(index, handle)?;
                }
            }
        }
        Ok(())
    }

    pub fn retain(
        &mut self,
        index: u32,
        contract: RuntimeCallableContractHandle,
    ) -> Result<(), &'static str> {
        let index = index as usize;
        if self.sources.len() <= index {
            self.sources
                .resize(index + 1, RuntimeCallableContractHandle::invalid());
        }
        if self.sources[index].is_valid() {
            return Err("runtime callable contract has duplicate source ownership");
        }
        self.sources[index] = contract;
        Ok(())
    }

    pub fn get(&self, index: u32) -> Option<RuntimeCallableContractHandle> {
        self.sources
            .get(index as usize)
            .copied()
            .filter(|handle| handle.is_valid())
    }

    pub fn requirement(
        &mut self,
        declarations: &mut arena::RootedArena<RuntimeCallableContract>,
        requirement: SymbolHandle,
        owner: SymbolHandle,
    ) -> RuntimeCallableContractHandle {
        let key = (requirement.arena_index(), requirement.generation());
        if let Some(&(last_key, last_handle)) = self.requirements.last() {
            match last_key.cmp(&key) {
                std::cmp::Ordering::Less => {
                    let handle = declarations.insert(RuntimeCallableContract {
                        signature: crate::source_state::signature::StateSignature {
                            symbol: requirement,
                            ..Default::default()
                        },
                        lexical_owner: owner,
                        resolved_source: None,
                    });
                    self.requirements.push((key, handle));
                    self.pending_requirements.push(handle);
                    return handle;
                }
                std::cmp::Ordering::Equal => return last_handle,
                std::cmp::Ordering::Greater => {}
            }
        }
        match self
            .requirements
            .binary_search_by_key(&key, |(key, _)| *key)
        {
            Ok(index) => self.requirements[index].1,
            Err(index) => {
                let handle = declarations.insert(RuntimeCallableContract {
                    signature: crate::source_state::signature::StateSignature {
                        symbol: requirement,
                        ..Default::default()
                    },
                    lexical_owner: owner,
                    resolved_source: None,
                });
                self.requirements.insert(index, (key, handle));
                self.pending_requirements.push(handle);
                handle
            }
        }
    }

    pub fn next_pending_requirement(&mut self) -> Option<RuntimeCallableContractHandle> {
        self.pending_requirements.pop()
    }

    pub fn applied_requirement(
        &mut self,
        declarations: &mut arena::RootedArena<RuntimeCallableContract>,
        trait_symbol: SymbolHandle,
        requirement: SymbolHandle,
        owner: SymbolHandle,
        trait_arguments: Vec<crate::source_state::types::TypeReferenceHandle>,
    ) -> RuntimeCallableContractHandle {
        if trait_arguments.is_empty() {
            return self.requirement(declarations, requirement, owner);
        }
        let handle = declarations.insert(RuntimeCallableContract {
            signature: crate::source_state::signature::StateSignature {
                symbol: requirement,
                ..Default::default()
            },
            lexical_owner: owner,
            resolved_source: None,
        });
        self.pending_applied_requirements
            .push((handle, trait_symbol, trait_arguments));
        handle
    }

    pub fn next_pending_applied_requirement(
        &mut self,
    ) -> Option<(
        RuntimeCallableContractHandle,
        SymbolHandle,
        Vec<crate::source_state::types::TypeReferenceHandle>,
    )> {
        self.pending_applied_requirements.pop()
    }
}

/// Scalar storage preserves callable contracts independently of numeric carriers.
#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub enum ScalarValueType {
    Primitive(crate::source_state::types::PrimitiveType),
    Callable(RuntimeCallableContractHandle),
}

impl ScalarValueType {
    pub fn from_type_reference(
        program: &crate::source_state::TypedTrees,
        reference: crate::source_state::types::TypeReferenceHandle,
    ) -> Option<Self> {
        let reference = program
            .type_reference_table
            .unconstrained_type_reference(reference);
        if let crate::source_state::types::TypeReferenceNode::Callable { contract } =
            program.type_reference_table.type_reference(reference)
        {
            return program
                .runtime_callable_contracts
                .is_valid(*contract)
                .then_some(Self::Callable(*contract));
        }
        program
            .primitive_type_reference(reference)
            .map(Self::Primitive)
    }

    pub fn same_type(
        self,
        program: &crate::source_state::TypedTrees,
        other: Self,
    ) -> Result<bool, crate::source_state::runtime_callable_identity::RuntimeCallableIdentityError>
    {
        match (self, other) {
            (Self::Primitive(left), Self::Primitive(right)) => Ok(left == right),
            (Self::Callable(left), Self::Callable(right)) => {
                if !program.runtime_callable_contracts.is_valid(left)
                    || !program.runtime_callable_contracts.is_valid(right)
                {
                    return Err(crate::source_state::runtime_callable_identity::RuntimeCallableIdentityError::MissingContract);
                }
                if left == right {
                    return Ok(true);
                }
                Ok(program.runtime_callable_contract_identity(left, &[])?
                    == program.runtime_callable_contract_identity(right, &[])?)
            }
            _ => Ok(false),
        }
    }

    pub const fn primitive(self) -> Option<crate::source_state::types::PrimitiveType> {
        match self {
            Self::Primitive(primitive) => Some(primitive),
            Self::Callable(_) => None,
        }
    }
}

impl From<crate::source_state::types::PrimitiveType> for ScalarValueType {
    fn from(primitive: crate::source_state::types::PrimitiveType) -> Self {
        Self::Primitive(primitive)
    }
}

impl PartialEq<crate::source_state::types::PrimitiveType> for ScalarValueType {
    fn eq(&self, other: &crate::source_state::types::PrimitiveType) -> bool {
        self.primitive() == Some(*other)
    }
}
impl PartialEq<ScalarValueType> for crate::source_state::types::PrimitiveType {
    fn eq(&self, other: &ScalarValueType) -> bool {
        other == self
    }
}

impl crate::source_state::TypedTrees {
    pub fn declared_callable_contract(
        &self,
        contract: RuntimeCallableContractHandle,
    ) -> Result<&RuntimeCallableContract, &'static str> {
        if !self.runtime_callable_contracts.is_valid(contract) {
            return Err("callable type query names a stale signature row");
        }
        let row = self.runtime_callable_contracts.get(contract);
        if !self.symbols.symbols().nodes().is_valid(row.lexical_owner)
            || !self
                .symbols
                .symbols()
                .nodes()
                .is_valid(row.signature.symbol)
        {
            return Err("callable type query has no complete declaration namespace");
        }
        Ok(row)
    }

    /// Read the type owned by a retained callable declaration. `None` means
    /// another source query owns this expression. A known Unit result keeps
    /// its ordinary invalid-handle sentinel; it is not an absent declaration.
    pub fn declared_callable_expression_type_reference(
        &self,
        expression: crate::source_state::expression::ExpressionHandle,
    ) -> Result<Option<crate::source_state::types::TypeReferenceHandle>, &'static str> {
        use crate::source_state::expression::ExpressionNode;
        use crate::source_state::types::TypeReferenceNode;
        if !self.expression_table.expression_is_valid(expression) {
            return Err("callable type query names a stale expression");
        }
        let reference = match self.expression_table.expression(expression) {
            ExpressionNode::MachineValue(value) => {
                let first = value.type_reference;
                let mut current = first;
                let mut hops = 0usize;
                let mut seen: Option<Vec<crate::source_state::types::TypeReferenceHandle>> = None;
                let contract = loop {
                    if !self.type_reference_table.contains_type_reference(current)
                        || (hops > 0
                            && (current == first
                                || seen
                                    .as_ref()
                                    .is_some_and(|visited| visited.contains(&current))))
                    {
                        return Err("machine value type query has a stale or cyclic type");
                    }
                    match self.type_reference_table.type_reference(current) {
                        TypeReferenceNode::Constrained { base_type, .. } => {
                            if hops >= 1 {
                                seen.get_or_insert_with(Vec::new).push(current);
                            }
                            hops += 1;
                            current = *base_type;
                        }
                        TypeReferenceNode::Callable { contract } => break *contract,
                        _ => {
                            return Err("machine value type query has no structural callable type");
                        }
                    }
                };
                self.declared_callable_contract(contract)?;
                value.type_reference
            }
            ExpressionNode::Call(call) => {
                let Some(binding) = call.runtime_call else {
                    return Ok(None);
                };
                if call.target_symbol.is_valid()
                    || call.static_machine_parameter.is_valid()
                    || call.receiver.is_valid()
                    || call.static_requirement_dispatch.is_some()
                    || call.requirement_application.is_valid()
                {
                    return Err("callable type query retains conflicting static call metadata");
                }
                if (call.authored_machine_application.is_valid()
                    || !call.machine_arguments.is_empty())
                    && !self
                        .finite_callable_family(binding.contract)
                        .is_ok_and(|family| family.is_some())
                {
                    return Err("callable type query retains conflicting static call metadata");
                }
                if !self.expression_table.expression_is_valid(binding.callee) {
                    return Err("callable type query lost its exact evaluated callee");
                }
                self.declared_callable_contract(binding.contract)?
                    .signature
                    .return_type
            }
            _ => return Ok(None),
        };
        if reference.is_valid() && !self.type_reference_table.contains_type_reference(reference) {
            return Err("callable declaration has a stale result type");
        }
        Ok(Some(reference))
    }
}
