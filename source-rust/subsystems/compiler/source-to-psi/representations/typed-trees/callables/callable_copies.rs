//! Copy callable types with every table their published contract refers to.
//!
//! The destination is reserved before following a contract's children. Shared
//! and recursive references therefore keep one destination, while staging and
//! later symbol rebinding never retain a source arena coordinate as identity.

use crate::source_state::callable_values::{
    RuntimeCallableContract, RuntimeCallableContractHandle,
};
use crate::source_state::domain::ProofFact;
use crate::source_state::expression::{
    ExpressionCopy, ExpressionHandle, ExpressionNode, StaticMachineArgument,
};
use crate::source_state::signature::{SignatureContractKind, StateSignature};
use crate::source_state::types::{TypeExpressionCopy, TypeReferenceHandle};
use crate::source_state::{SymbolRebinding, TypedTreeTables, remapped};
use arena::{Handle, HandleSpan};

const HANDLE_TABLE_INLINE_LIMIT: usize = 16;

#[inline]
fn handle_key_hash<T>(handle: Handle<T>) -> u64 {
    let packed = ((handle.arena_index() as u64) << 32) | (handle.generation() as u64);
    std::hash::BuildHasher::hash_one(&arena::BuildIndexHasher, packed)
}

/// Flat inline-16-to-open-addressed handle correspondence table.
pub(crate) struct HandleCopyMap<K, V = K> {
    entries: Vec<(Handle<K>, Handle<V>)>,
    slots: Option<Box<[Option<usize>]>>,
}

impl<K, V> Default for HandleCopyMap<K, V> {
    fn default() -> Self {
        Self {
            entries: Vec::new(),
            slots: None,
        }
    }
}

impl<K, V> HandleCopyMap<K, V> {
    pub(crate) fn get(&self, source: Handle<K>) -> Option<Handle<V>> {
        let Some(slots) = self.slots.as_deref() else {
            return self
                .entries
                .iter()
                .find(|(existing, _)| *existing == source)
                .map(|(_, copied)| *copied);
        };
        let slot_mask = slots.len() - 1;
        let mut slot_position = (handle_key_hash(source) as usize) & slot_mask;
        loop {
            let entry_index = slots[slot_position]?;
            if self.entries[entry_index].0 == source {
                return Some(self.entries[entry_index].1);
            }
            slot_position = (slot_position + 1) & slot_mask;
        }
    }

    fn rebuild_slots(&mut self, slot_count: usize) {
        let mut slots = vec![None; slot_count].into_boxed_slice();
        let slot_mask = slot_count - 1;
        for (entry_index, &(source, _)) in self.entries.iter().enumerate() {
            let mut slot_position = (handle_key_hash(source) as usize) & slot_mask;
            while slots[slot_position].is_some() {
                slot_position = (slot_position + 1) & slot_mask;
            }
            slots[slot_position] = Some(entry_index);
        }
        self.slots = Some(slots);
    }

    pub(crate) fn insert(&mut self, source: Handle<K>, copied: Handle<V>) {
        let entry_index = self.entries.len();
        self.entries.push((source, copied));
        if let Some(slots) = self.slots.as_deref_mut() {
            if self.entries.len() * 2 >= slots.len() {
                let next_slot_count = (slots.len() * 2).max(32);
                self.rebuild_slots(next_slot_count);
            } else {
                let slot_mask = slots.len() - 1;
                let mut slot_position = (handle_key_hash(source) as usize) & slot_mask;
                while slots[slot_position].is_some() {
                    slot_position = (slot_position + 1) & slot_mask;
                }
                slots[slot_position] = Some(entry_index);
            }
        } else if self.entries.len() > HANDLE_TABLE_INLINE_LIMIT {
            self.rebuild_slots(64);
        }
    }

    pub(crate) fn insert_if_absent(&mut self, source: Handle<K>, copied: Handle<V>) {
        if self.get(source).is_some() {
            return;
        }
        self.insert(source, copied);
    }
}

/// Flat inline-16-to-open-addressed visited handle set.
pub(crate) struct HandleVisitSet<T> {
    entries: Vec<Handle<T>>,
    slots: Option<Box<[Option<usize>]>>,
}

impl<T> Default for HandleVisitSet<T> {
    fn default() -> Self {
        Self {
            entries: Vec::new(),
            slots: None,
        }
    }
}

impl<T> HandleVisitSet<T> {
    pub(crate) fn clear(&mut self) {
        if !self.entries.is_empty() {
            self.entries.clear();
            if let Some(slots) = self.slots.as_deref_mut() {
                slots.fill(None);
            }
        }
    }

    pub(crate) fn contains(&self, handle: Handle<T>) -> bool {
        let Some(slots) = self.slots.as_deref() else {
            return self.entries.contains(&handle);
        };
        let slot_mask = slots.len() - 1;
        let mut slot_position = (handle_key_hash(handle) as usize) & slot_mask;
        while let Some(entry_index) = slots[slot_position] {
            if self.entries[entry_index] == handle {
                return true;
            }
            slot_position = (slot_position + 1) & slot_mask;
        }
        false
    }

    fn rebuild_slots(&mut self, slot_count: usize) {
        let mut slots = vec![None; slot_count].into_boxed_slice();
        let slot_mask = slot_count - 1;
        for (entry_index, &handle) in self.entries.iter().enumerate() {
            let mut slot_position = (handle_key_hash(handle) as usize) & slot_mask;
            while slots[slot_position].is_some() {
                slot_position = (slot_position + 1) & slot_mask;
            }
            slots[slot_position] = Some(entry_index);
        }
        self.slots = Some(slots);
    }

    pub(crate) fn insert(&mut self, handle: Handle<T>) -> bool {
        if self.contains(handle) {
            return false;
        }
        let entry_index = self.entries.len();
        self.entries.push(handle);
        if let Some(slots) = self.slots.as_deref_mut() {
            if self.entries.len() * 2 >= slots.len() {
                let next_slot_count = (slots.len() * 2).max(32);
                self.rebuild_slots(next_slot_count);
            } else {
                let slot_mask = slots.len() - 1;
                let mut slot_position = (handle_key_hash(handle) as usize) & slot_mask;
                while slots[slot_position].is_some() {
                    slot_position = (slot_position + 1) & slot_mask;
                }
                slots[slot_position] = Some(entry_index);
            }
        } else if self.entries.len() > HANDLE_TABLE_INLINE_LIMIT {
            self.rebuild_slots(64);
        }
        true
    }
}

pub(crate) struct TypeCopy<'source, 'target, 'records> {
    pub(crate) source: &'source TypedTreeTables,
    pub(crate) target: &'target mut TypedTreeTables,
    pub(crate) records: &'records mut Vec<TypeExpressionCopy>,
    pub(crate) types: HandleCopyMap<crate::source_state::types::TypeReferenceNode>,
    contracts: HandleCopyMap<RuntimeCallableContract>,
    build_requests: HandleVisitSet<crate::source_state::expression::BuildSelectionCall>,
}

pub(crate) struct TypeRemap<'target, 'scope> {
    pub(crate) target: &'target mut TypedTreeTables,
    pub(crate) symbols: SymbolRebinding<'scope>,
    pub(crate) types: HandleVisitSet<crate::source_state::types::TypeReferenceNode>,
    contracts: HandleVisitSet<RuntimeCallableContract>,
    expressions: Vec<ExpressionHandle>,
    facts: HandleVisitSet<ProofFact>,
    build_requests: HandleVisitSet<crate::source_state::expression::BuildSelectionCall>,
}

impl TypedTreeTables {
    pub fn copy_type_reference_from(
        &mut self,
        source: &Self,
        reference: TypeReferenceHandle,
    ) -> TypeReferenceHandle {
        self.copy_type_reference_with_expressions(source, reference, &mut Vec::new())
    }

    pub fn copy_type_reference_with_expressions(
        &mut self,
        source: &Self,
        reference: TypeReferenceHandle,
        records: &mut Vec<TypeExpressionCopy>,
    ) -> TypeReferenceHandle {
        TypeCopy::new(source, self, records).ty(reference)
    }

    pub fn remap_type_reference_symbols_in<'scope>(
        &mut self,
        reference: TypeReferenceHandle,
        symbols: impl Into<SymbolRebinding<'scope>>,
    ) {
        TypeRemap::new(self, symbols.into()).ty(reference);
    }

    pub fn copy_runtime_callable_binding_from(
        &mut self,
        source: &Self,
        binding: &crate::source_state::callable_values::RuntimeCallBinding,
        records: &mut Vec<TypeExpressionCopy>,
    ) -> crate::source_state::callable_values::RuntimeCallBinding {
        let mut copy = TypeCopy::new(source, self, records);
        crate::source_state::callable_values::RuntimeCallBinding {
            callee: copy.contract_expression(binding.callee),
            contract: copy.contract(binding.contract),
        }
    }

    pub fn remap_runtime_callable_binding_symbols_in<'scope>(
        &mut self,
        binding: &crate::source_state::callable_values::RuntimeCallBinding,
        symbols: impl Into<SymbolRebinding<'scope>>,
    ) {
        let mut remap = TypeRemap::new(self, symbols.into());
        remap.expression(binding.callee);
        remap.contract(binding.contract);
    }
}

impl<'source, 'target, 'records> TypeCopy<'source, 'target, 'records> {
    fn new(
        source: &'source TypedTreeTables,
        target: &'target mut TypedTreeTables,
        records: &'records mut Vec<TypeExpressionCopy>,
    ) -> Self {
        Self {
            source,
            target,
            records,
            types: HandleCopyMap::default(),
            contracts: HandleCopyMap::default(),
            build_requests: HandleVisitSet::default(),
        }
    }

    pub(crate) fn contract(
        &mut self,
        source: RuntimeCallableContractHandle,
    ) -> RuntimeCallableContractHandle {
        if let Some(existing) = self.contracts.get(source) {
            return existing;
        }
        let copied = self
            .target
            .runtime_callable_contracts
            .insert(RuntimeCallableContract::default());
        self.contracts.insert(source, copied);
        let source = self.source.runtime_callable_contracts.get(source).clone();
        let signature = self.signature(source.signature);
        *self.target.runtime_callable_contracts.get_mut(copied) = RuntimeCallableContract {
            signature,
            lexical_owner: source.lexical_owner,
            resolved_source: None,
        };
        copied
    }

    fn signature(&mut self, mut signature: StateSignature) -> StateSignature {
        use crate::source_state::data::{MachineParameterContract, TypeParameterKind};
        if !signature.type_parameters.is_empty() {
            let mut parameters = self
                .source
                .data_type_parameters
                .span_or_empty(signature.type_parameters)
                .to_vec();
            assert_eq!(
                parameters.len(),
                signature.type_parameters.len(),
                "copied callable keeps its complete generic parameter span"
            );
            for parameter in &mut parameters {
                match &mut parameter.kind {
                    TypeParameterKind::Const { type_reference }
                    | TypeParameterKind::Value { type_reference } => {
                        *type_reference = self.ty(*type_reference)
                    }
                    TypeParameterKind::Proof { contract } => {
                        **contract = self.signature((**contract).clone())
                    }
                    TypeParameterKind::Machine { contract } => match contract {
                        MachineParameterContract::Structural(required) => {
                            **required = self.signature((**required).clone())
                        }
                        MachineParameterContract::Nominal {
                            receiving_arguments,
                            trait_arguments,
                            instantiated,
                            ..
                        } => {
                            for reference in receiving_arguments
                                .iter_mut()
                                .chain(trait_arguments.iter_mut())
                            {
                                *reference = self.ty(*reference);
                            }
                            if let Some(required) = instantiated {
                                **required = self.signature((**required).clone());
                            }
                        }
                        MachineParameterContract::RequirementIdentity => {}
                    },
                    TypeParameterKind::Proposition { contract } => {
                        contract.parameters = self.parameters(contract.parameters)
                    }
                    TypeParameterKind::Type | TypeParameterKind::Implementation => {}
                }
            }
            signature.type_parameters = self.target.data_type_parameters.insert_many(parameters);
        }
        for bound in &mut signature.conformance_bounds {
            for argument in &mut bound.arguments {
                *argument = self.ty(*argument);
            }
        }
        signature.parameters = self.parameters(signature.parameters);
        signature.return_type = self.ty(signature.return_type);
        if !signature.invokes.is_empty() {
            let invokes = self
                .source
                .signature_invokes
                .span_or_empty(signature.invokes);
            assert_eq!(
                invokes.len(),
                signature.invokes.len(),
                "copied callable keeps its complete invocation span"
            );
            signature.invokes = self
                .target
                .signature_invokes
                .insert_many(invokes.iter().cloned());
        }
        if !signature.contracts.is_empty() {
            let mut contracts = self
                .source
                .signature_contracts
                .span_or_empty(signature.contracts)
                .to_vec();
            assert_eq!(
                contracts.len(),
                signature.contracts.len(),
                "copied callable keeps its complete contract span"
            );
            for contract in &mut contracts {
                if contract.facts.is_empty() {
                    continue;
                }
                let original_facts = contract.facts;
                let mut facts = Vec::with_capacity(original_facts.len());
                for fact in original_facts.handles() {
                    facts.push(self.fact(fact));
                }
                contract.facts = self.target.proof_facts.insert_many(facts);
                for (source, destination) in original_facts.handles().zip(contract.facts.handles())
                {
                    let source_index = crate::source_state::proof_fact_source_span_index(source);
                    if let Some(Some(span)) = self.source.proof_fact_source_spans.get(source_index)
                    {
                        let destination_index =
                            crate::source_state::proof_fact_source_span_index(destination);
                        self.target.proof_fact_source_spans.resize(
                            self.target
                                .proof_fact_source_spans
                                .len()
                                .max(destination_index + 1),
                            None,
                        );
                        self.target.proof_fact_source_spans[destination_index] = Some(*span);
                    }
                }
            }
            signature.contracts = self.target.signature_contracts.insert_many(contracts);
        }
        signature
    }

    fn parameters(
        &mut self,
        source: HandleSpan<crate::source_state::signature::StateParameter>,
    ) -> HandleSpan<crate::source_state::signature::StateParameter> {
        if source.is_empty() {
            return HandleSpan::empty();
        }
        let mut parameters = self.source.state_parameters.span_or_empty(source).to_vec();
        assert_eq!(
            parameters.len(),
            source.len(),
            "copied callable keeps its complete argument span"
        );
        for parameter in &mut parameters {
            parameter.type_reference = self.ty(parameter.type_reference);
        }
        self.target.state_parameters.insert_many(parameters)
    }

    fn fact(&mut self, handle: Handle<ProofFact>) -> ProofFact {
        match self.source.proof_facts.get(handle).clone() {
            ProofFact::Expression(expression) => {
                ProofFact::Expression(self.contract_expression(expression))
            }
            ProofFact::Membership(mut membership) => {
                membership.value = self.contract_expression(membership.value);
                if !membership.domain.is_empty() {
                    membership.domain = self.target.domain_path_members.insert_many(
                        self.source
                            .domain_path_members
                            .span_or_empty(membership.domain)
                            .iter()
                            .cloned(),
                    );
                }
                membership.domain_arguments = self.type_span(membership.domain_arguments);
                ProofFact::Membership(membership)
            }
            ProofFact::Proposition(mut application) => {
                if !application.arguments.is_empty() {
                    let mut arguments = self
                        .source
                        .expression_table
                        .expression_handles(application.arguments)
                        .to_vec();
                    for argument in &mut arguments {
                        *argument = self.contract_expression(*argument);
                    }
                    application.arguments = self
                        .target
                        .expression_table
                        .insert_expression_handles(arguments);
                }
                ProofFact::Proposition(application)
            }
        }
    }

    fn contract_expression(&mut self, expression: ExpressionHandle) -> ExpressionHandle {
        let copied = self.expression_graph(expression);
        let root = copied.root;
        self.records.push(TypeExpressionCopy {
            source: TypeReferenceHandle::invalid(),
            destination: TypeReferenceHandle::invalid(),
            expression: copied,
            contract_expression: true,
        });
        root
    }

    pub(crate) fn expression_graph(&mut self, expression: ExpressionHandle) -> ExpressionCopy {
        let copied = self
            .target
            .expression_table
            .copy_graph(Some(&self.source.expression_table), expression);
        for (_, expression) in &copied.correspondence {
            expression_type_payloads(self, *expression);
        }
        copied
    }
}

impl<'target, 'scope> TypeRemap<'target, 'scope> {
    fn new(target: &'target mut TypedTreeTables, symbols: SymbolRebinding<'scope>) -> Self {
        Self {
            target,
            symbols,
            types: HandleVisitSet::default(),
            contracts: HandleVisitSet::default(),
            expressions: Vec::new(),
            facts: HandleVisitSet::default(),
            build_requests: HandleVisitSet::default(),
        }
    }

    pub(crate) fn contract(&mut self, handle: RuntimeCallableContractHandle) {
        if !self.contracts.insert(handle) {
            return;
        }
        let mut contract = self.target.runtime_callable_contracts.get(handle).clone();
        self.signature(&mut contract.signature);
        contract.lexical_owner = remapped(contract.lexical_owner, self.symbols);
        contract.resolved_source = None;
        *self.target.runtime_callable_contracts.get_mut(handle) = contract;
    }

    fn signature(&mut self, signature: &mut StateSignature) {
        use crate::source_state::data::{MachineParameterContract, TypeParameterKind};
        signature.symbol = remapped(signature.symbol, self.symbols);
        for handle in signature.type_parameters.handles() {
            let mut parameter = self.target.data_type_parameters.get(handle).clone();
            parameter.symbol = remapped(parameter.symbol, self.symbols);
            match &mut parameter.kind {
                TypeParameterKind::Const { type_reference }
                | TypeParameterKind::Value { type_reference } => self.ty(*type_reference),
                TypeParameterKind::Proof { contract } => self.signature(contract),
                TypeParameterKind::Machine { contract } => match contract {
                    MachineParameterContract::Structural(required) => self.signature(required),
                    MachineParameterContract::Nominal {
                        receiving_trait,
                        receiving_arguments,
                        trait_definition,
                        requirement,
                        trait_arguments,
                        instantiated,
                    } => {
                        *receiving_trait = remapped(*receiving_trait, self.symbols);
                        *trait_definition = remapped(*trait_definition, self.symbols);
                        *requirement = remapped(*requirement, self.symbols);
                        for reference in receiving_arguments.iter().chain(trait_arguments.iter()) {
                            self.ty(*reference);
                        }
                        if let Some(required) = instantiated {
                            self.signature(required);
                        }
                    }
                    MachineParameterContract::RequirementIdentity => {}
                },
                TypeParameterKind::Proposition { contract } => self.parameters(contract.parameters),
                TypeParameterKind::Type | TypeParameterKind::Implementation => {}
            }
            self.target.data_type_parameters.set(handle, parameter);
        }
        for bound in &mut signature.conformance_bounds {
            bound.binder = remapped(bound.binder, self.symbols);
            bound.trait_symbol = remapped(bound.trait_symbol, self.symbols);
            for argument in &bound.arguments {
                self.ty(*argument);
            }
        }
        self.parameters(signature.parameters);
        self.ty(signature.return_type);
        let symbols = self.symbols;
        self.target
            .signature_invokes
            .for_each_span_mut(signature.invokes, |invocation| {
                match &mut invocation.target {
                    crate::source_state::signature::AuthoredInvocationTarget::Parameter {
                        symbol,
                        ..
                    }
                    | crate::source_state::signature::AuthoredInvocationTarget::Service(symbol) => {
                        *symbol = remapped(*symbol, symbols)
                    }
                    crate::source_state::signature::AuthoredInvocationTarget::AppliedService(_)
                    | crate::source_state::signature::AuthoredInvocationTarget::Unresolved
                    | crate::source_state::signature::AuthoredInvocationTarget::Undeclared => {}
                }
            });
        for handle in signature.contracts.handles() {
            let (remap_case, facts) = {
                let contract = self.target.signature_contracts.get(handle);
                let remap_case = match contract.kind {
                    SignatureContractKind::EnsuresForResultCase {
                        result_data,
                        result_case,
                    } => {
                        let new_data = remapped(result_data, self.symbols);
                        let new_case = remapped(result_case, self.symbols);
                        (new_data != result_data || new_case != result_case)
                            .then_some((new_data, new_case))
                    }
                    _ => None,
                };
                (remap_case, contract.facts)
            };
            if let Some((result_data, result_case)) = remap_case {
                self.target.signature_contracts.get_mut(handle).kind =
                    SignatureContractKind::EnsuresForResultCase {
                        result_data,
                        result_case,
                    };
            }
            for fact in facts.handles() {
                self.fact(fact);
            }
        }
    }

    fn parameters(
        &mut self,
        parameters: HandleSpan<crate::source_state::signature::StateParameter>,
    ) {
        for handle in parameters.handles() {
            let (old_symbol, type_reference) = {
                let parameter = self.target.state_parameters.get(handle);
                (parameter.symbol, parameter.type_reference)
            };
            let new_symbol = remapped(old_symbol, self.symbols);
            if new_symbol != old_symbol {
                self.target.state_parameters.get_mut(handle).symbol = new_symbol;
            }
            self.ty(type_reference);
        }
    }

    fn fact(&mut self, handle: Handle<ProofFact>) {
        if !self.facts.insert(handle) {
            return;
        }
        if let ProofFact::Expression(expression) = *self.target.proof_facts.get(handle) {
            self.expression(expression);
            return;
        }
        let mut fact = self.target.proof_facts.get(handle).clone();
        match &mut fact {
            ProofFact::Expression(expression) => self.expression(*expression),
            ProofFact::Membership(membership) => {
                self.expression(membership.value);
                membership.domain_symbol = remapped(membership.domain_symbol, self.symbols);
                if !membership.domain_arguments.is_empty() {
                    for argument in self
                        .target
                        .type_reference_table
                        .type_reference_handles(membership.domain_arguments)
                        .to_vec()
                    {
                        self.ty(argument);
                    }
                }
            }
            ProofFact::Proposition(application) => {
                application.proposition = remapped(application.proposition, self.symbols);
                for argument in &mut application.binder_arguments {
                    argument.symbol = remapped(argument.symbol, self.symbols.authored());
                }
                if !application.arguments.is_empty() {
                    for argument in self
                        .target
                        .expression_table
                        .expression_handles(application.arguments)
                        .to_vec()
                    {
                        self.expression(argument);
                    }
                }
            }
        }
        *self.target.proof_facts.get_mut(handle) = fact;
    }

    pub(crate) fn expression(&mut self, expression: ExpressionHandle) {
        let frontier = self.expressions.len();
        self.target.expression_table.remap_symbols_in_with_visited(
            expression,
            self.symbols,
            &mut self.expressions,
        );
        // Recursive payload remapping may append expressions. Keep the
        // just-visited range and its original order fixed for this pass.
        let end = self.expressions.len();
        for index in frontier..end {
            let expression = self.expressions[index];
            expression_type_payloads(self, expression);
        }
    }
}

trait TypePayloadTransform {
    fn mutates_handles(&self) -> bool;
    fn visit_build_request(
        &mut self,
        request: Handle<crate::source_state::expression::BuildSelectionCall>,
    ) -> bool;
    fn tables(&mut self) -> &mut TypedTreeTables;
    fn reference(&mut self, reference: TypeReferenceHandle) -> TypeReferenceHandle;
    fn reference_span(
        &mut self,
        references: HandleSpan<TypeReferenceHandle>,
    ) -> HandleSpan<TypeReferenceHandle>;
    fn callable(
        &mut self,
        contract: RuntimeCallableContractHandle,
    ) -> RuntimeCallableContractHandle;
}

impl TypePayloadTransform for TypeCopy<'_, '_, '_> {
    fn mutates_handles(&self) -> bool {
        true
    }
    fn visit_build_request(
        &mut self,
        request: Handle<crate::source_state::expression::BuildSelectionCall>,
    ) -> bool {
        self.build_requests.insert(request)
    }
    fn tables(&mut self) -> &mut TypedTreeTables {
        self.target
    }
    fn reference(&mut self, reference: TypeReferenceHandle) -> TypeReferenceHandle {
        self.ty(reference)
    }
    fn reference_span(
        &mut self,
        references: HandleSpan<TypeReferenceHandle>,
    ) -> HandleSpan<TypeReferenceHandle> {
        self.type_span(references)
    }
    fn callable(
        &mut self,
        contract: RuntimeCallableContractHandle,
    ) -> RuntimeCallableContractHandle {
        self.contract(contract)
    }
}

impl TypePayloadTransform for TypeRemap<'_, '_> {
    fn mutates_handles(&self) -> bool {
        false
    }
    fn visit_build_request(
        &mut self,
        request: Handle<crate::source_state::expression::BuildSelectionCall>,
    ) -> bool {
        self.build_requests.insert(request)
    }
    fn tables(&mut self) -> &mut TypedTreeTables {
        self.target
    }
    fn reference(&mut self, reference: TypeReferenceHandle) -> TypeReferenceHandle {
        self.ty(reference);
        reference
    }
    fn reference_span(
        &mut self,
        references: HandleSpan<TypeReferenceHandle>,
    ) -> HandleSpan<TypeReferenceHandle> {
        if !references.is_empty() {
            for reference in self
                .target
                .type_reference_table
                .type_reference_handles(references)
                .to_vec()
            {
                self.ty(reference);
            }
        }
        references
    }
    fn callable(
        &mut self,
        contract: RuntimeCallableContractHandle,
    ) -> RuntimeCallableContractHandle {
        self.contract(contract);
        contract
    }
}

fn static_argument_types(
    owner: &mut impl TypePayloadTransform,
    argument: &mut StaticMachineArgument,
) {
    argument.type_reference = owner.reference(argument.type_reference);
    if let Some(binding) = &mut argument.requirement_binding {
        for reference in &mut binding.trait_arguments {
            *reference = owner.reference(*reference);
        }
    }
    if let Some(application) = &mut argument.application {
        for argument in &mut application.arguments {
            static_argument_types(owner, argument);
        }
        if application.member.is_valid() {
            let mut member = owner
                .tables()
                .expression_table
                .static_member(application.member)
                .expect("copied static application keeps its member")
                .clone();
            static_argument_types(owner, &mut member);
            if owner.mutates_handles() {
                *owner
                    .tables()
                    .expression_table
                    .static_member_mut(application.member)
                    .expect("copied static application keeps its member") = member;
            }
        }
    }
}

fn application_types(
    owner: &mut impl TypePayloadTransform,
    application: crate::source_state::static_applications::StaticMachineApplicationHandle,
) {
    use crate::source_state::static_applications::StaticMachineBindingValue;
    if !application.is_valid() {
        return;
    }
    if !owner
        .tables()
        .expression_table
        .static_machine_application_arguments(application)
        .is_empty()
    {
        let mut arguments = owner
            .tables()
            .expression_table
            .static_machine_application_arguments(application)
            .to_vec();
        for argument in &mut arguments {
            static_argument_types(owner, argument);
        }
        if owner.mutates_handles() {
            owner
                .tables()
                .expression_table
                .static_machine_application_arguments_mut(application)
                .clone_from_slice(&arguments);
        }
    }
    if !owner
        .tables()
        .expression_table
        .static_machine_application_selected_machines(application)
        .is_empty()
    {
        let mut selected = owner
            .tables()
            .expression_table
            .static_machine_application_selected_machines(application)
            .to_vec();
        for argument in &mut selected {
            static_argument_types(owner, argument);
        }
        if owner.mutates_handles() {
            owner
                .tables()
                .expression_table
                .static_machine_application_selected_machines_mut(application)
                .clone_from_slice(&selected);
        }
    }
    if !owner
        .tables()
        .expression_table
        .static_machine_application_bindings(application)
        .is_empty()
    {
        let mut bindings = owner
            .tables()
            .expression_table
            .static_machine_application_bindings(application)
            .to_vec();
        for binding in &mut bindings {
            match &mut binding.value {
                StaticMachineBindingValue::Type(reference)
                | StaticMachineBindingValue::Const(reference)
                | StaticMachineBindingValue::RuntimeValue {
                    type_reference: reference,
                    ..
                } => *reference = owner.reference(*reference),
                StaticMachineBindingValue::Conformance(argument)
                | StaticMachineBindingValue::Proof(argument)
                | StaticMachineBindingValue::Machine(argument) => {
                    static_argument_types(owner, argument)
                }
            }
        }
        if owner.mutates_handles() {
            owner
                .tables()
                .expression_table
                .static_machine_application_bindings_mut(application)
                .clone_from_slice(&bindings);
        }
    }
}

fn expression_type_payloads(owner: &mut impl TypePayloadTransform, expression: ExpressionHandle) {
    enum PayloadKind {
        None,
        TypeExpression(TypeReferenceHandle),
        ZeroValue(TypeReferenceHandle),
        StructLiteralInline(TypeReferenceHandle),
        Complex,
    }
    let payload_kind = {
        let table = &owner.tables().expression_table;
        match table.expression(expression) {
            ExpressionNode::TypeExpression(reference) => PayloadKind::TypeExpression(*reference),
            ExpressionNode::ZeroValue(reference) => PayloadKind::ZeroValue(*reference),
            ExpressionNode::StructLiteral(literal) if literal.package.is_none() => {
                PayloadKind::StructLiteralInline(literal.application_type)
            }
            ExpressionNode::MachineValue(_)
            | ExpressionNode::Call(_)
            | ExpressionNode::Cast(_)
            | ExpressionNode::StructLiteral(_) => PayloadKind::Complex,
            ExpressionNode::Match(matched) => {
                if table.match_arms(matched.arms).iter().any(|arm| {
                    table.match_patterns(arm.patterns).iter().any(|component| {
                        matches!(
                            component,
                            crate::source_state::expression::MatchPattern::Destructure(_)
                        )
                    })
                }) {
                    PayloadKind::Complex
                } else {
                    PayloadKind::None
                }
            }
            ExpressionNode::Block(_)
            | ExpressionNode::SavedSubject(_)
            | ExpressionNode::ArrayLiteral(_)
            | ExpressionNode::Atomic(_)
            | ExpressionNode::Binary(_)
            | ExpressionNode::Boolean(_)
            | ExpressionNode::Float(_)
            | ExpressionNode::UndeterminedNaN(_)
            | ExpressionNode::Indexed(_)
            | ExpressionNode::Integer(_)
            | ExpressionNode::Member(_)
            | ExpressionNode::Borrow(_)
            | ExpressionNode::Name(_)
            | ExpressionNode::Range(_)
            | ExpressionNode::String(_)
            | ExpressionNode::Unary(_) => PayloadKind::None,
        }
    };
    let has_type_payloads = match payload_kind {
        PayloadKind::None => false,
        PayloadKind::TypeExpression(original) => {
            let updated = owner.reference(original);
            if updated != original {
                *owner.tables().expression_table.expression_mut(expression) =
                    ExpressionNode::TypeExpression(updated);
            }
            false
        }
        PayloadKind::ZeroValue(original) => {
            let updated = owner.reference(original);
            if updated != original {
                *owner.tables().expression_table.expression_mut(expression) =
                    ExpressionNode::ZeroValue(updated);
            }
            false
        }
        PayloadKind::StructLiteralInline(original) => {
            let updated = owner.reference(original);
            if updated != original
                && let ExpressionNode::StructLiteral(literal) =
                    owner.tables().expression_table.expression_mut(expression)
            {
                literal.application_type = updated;
            }
            false
        }
        PayloadKind::Complex => true,
    };
    if has_type_payloads {
        let mut node = owner
            .tables()
            .expression_table
            .expression(expression)
            .clone();
        match &mut node {
            ExpressionNode::MachineValue(value) => {
                value.type_reference = owner.reference(value.type_reference);
                static_argument_types(owner, &mut value.selected);
                application_types(owner, value.application);
                if let Some(binding) = &mut value.requirement_binding {
                    for reference in &mut binding.trait_arguments {
                        *reference = owner.reference(*reference);
                    }
                }
            }
            ExpressionNode::Call(call) => {
                if call.build_selection.is_valid()
                    && owner.visit_build_request(call.build_selection)
                {
                    let request = owner
                        .tables()
                        .expression_table
                        .build_selection_request(call.build_selection)
                        .expect("Build type payload keeps its current request")
                        .clone();
                    let request = match request.map_requirement(|reference| {
                        Ok::<_, std::convert::Infallible>(owner.reference(reference))
                    }) {
                        Ok(request) => request,
                        Err(never) => match never {},
                    };
                    if owner.mutates_handles() {
                        owner
                            .tables()
                            .expression_table
                            .replace_build_selection_request(call.build_selection, request);
                    }
                }
                call.requirement_application = owner.reference(call.requirement_application);
                call.exact_coercion_target = owner.reference(call.exact_coercion_target);
                if let Some(binding) = &mut call.runtime_call {
                    binding.contract = owner.callable(binding.contract);
                }
                call.visit_static_arguments_mut(|argument| static_argument_types(owner, argument));
                application_types(owner, call.authored_machine_application);
            }
            ExpressionNode::Cast(cast) => {
                cast.target_type = owner.reference(cast.target_type);
                cast.operand_type = owner.reference(cast.operand_type);
                cast.result_type = owner.reference(cast.result_type);
                cast.recast_storage_type = owner.reference(cast.recast_storage_type);
                cast.semantic_domain_arguments =
                    owner.reference_span(cast.semantic_domain_arguments);
                if let Some(mut plan) = owner
                    .tables()
                    .expression_table
                    .resolved_domain_cast(expression)
                    .cloned()
                {
                    plan.input_type = owner.reference(plan.input_type);
                    plan.result_type = owner.reference(plan.result_type);
                    for entry in &mut plan.added_domains {
                        entry.arguments = owner.reference_span(entry.arguments);
                    }
                    for entry in &mut plan.removed_domains {
                        entry.arguments = owner.reference_span(entry.arguments);
                    }
                    if owner.mutates_handles()
                        && let Some(slot) = owner
                            .tables()
                            .expression_table
                            .resolved_domain_cast_mut(expression)
                    {
                        *slot = plan;
                    }
                }
            }
            ExpressionNode::StructLiteral(literal) => {
                literal.application_type = owner.reference(literal.application_type);
                for reference in literal
                    .package
                    .iter_mut()
                    .flat_map(|package| package.type_references_mut())
                {
                    *reference = owner.reference(*reference);
                }
            }
            ExpressionNode::Match(matched) => {
                let mut arms = owner
                    .tables()
                    .expression_table
                    .match_arms(matched.arms)
                    .to_vec();
                let mut arms_changed = false;
                for arm in &mut arms {
                    let has_destructure = owner
                        .tables()
                        .expression_table
                        .match_patterns(arm.patterns)
                        .iter()
                        .any(|component| {
                            matches!(
                                component,
                                crate::source_state::expression::MatchPattern::Destructure(_)
                            )
                        });
                    if !has_destructure {
                        continue;
                    }
                    let mut components = owner
                        .tables()
                        .expression_table
                        .match_patterns(arm.patterns)
                        .to_vec();
                    let mut patterns_changed = false;
                    for component in &mut components {
                        if let crate::source_state::expression::MatchPattern::Destructure(pattern) =
                            component
                        {
                            let updated = owner.reference(pattern.application_type);
                            if updated != pattern.application_type {
                                pattern.application_type = updated;
                                patterns_changed = true;
                            }
                        }
                    }
                    if patterns_changed {
                        arm.patterns = owner
                            .tables()
                            .expression_table
                            .insert_match_patterns(components);
                        arms_changed = true;
                    }
                }
                if arms_changed {
                    matched.arms = owner.tables().expression_table.insert_match_arms(arms);
                }
            }
            _ => unreachable!("checked payload-bearing variants above"),
        }
        if owner.mutates_handles() {
            *owner.tables().expression_table.expression_mut(expression) = node;
        }
    }
    let constructed = owner
        .tables()
        .expression_table
        .constructed_value_type_reference(expression);
    if constructed.is_valid() {
        let copied = owner.reference(constructed);
        if copied != constructed {
            owner
                .tables()
                .expression_table
                .set_constructed_value_type_reference(expression, copied);
        }
    }
    let required = owner
        .tables()
        .expression_table
        .construction_required_type_reference(expression);
    if required.is_valid() {
        let copied = owner.reference(required);
        if copied != required {
            owner
                .tables()
                .expression_table
                .set_construction_required_type_reference(expression, copied);
        }
    }
}

#[cfg(test)]
mod build_request_copy_tests {
    use super::*;
    use crate::declaration_selection::ProductDeclarationOperand;
    use crate::declaration_selection::ProviderReadinessRequest;
    use crate::source_state::expression::BuildSelectionCall;
    use crate::source_state::expression::{
        BuildSelectionInputs, BuildSelectionPhase, BuildSelectionRequest, TableCallExpression,
    };
    use crate::source_state::types::TypeReferenceNode;
    use language_core::build_protocol::SelectionProtocolOperation as Protocol;
    use symbols::SymbolHandle;

    #[test]
    fn signature_invocation_remapping_refuses_a_bad_tail_before_changing_its_prefix() {
        use crate::source_state::signature::{AuthoredInvocation, AuthoredInvocationTarget};

        let old = SymbolHandle::from_parts(7, 1);
        let new = SymbolHandle::from_parts(8, 1);
        let substitutions = [(old, new)];
        for retired_tail in [false, true] {
            let mut target = TypedTreeTables::default();
            let first = target.signature_invokes.insert(AuthoredInvocation {
                target: AuthoredInvocationTarget::Service(old),
                ..Default::default()
            });
            if retired_tail {
                let last = target
                    .signature_invokes
                    .insert(AuthoredInvocation::default());
                assert!(target.signature_invokes.free(last));
            }
            let predecessor = target.clone();
            let mut signature = StateSignature {
                invokes: HandleSpan::from_parts(first, 2),
                ..Default::default()
            };
            assert!(
                std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                    TypeRemap::new(&mut target, SymbolRebinding::new(&substitutions, &[]))
                        .signature(&mut signature);
                }))
                .is_err()
            );
            assert_eq!(
                target.signature_invokes.get(first).target,
                AuthoredInvocationTarget::Service(old)
            );
            assert!(std::ptr::eq(
                target.signature_invokes.get(first),
                predecessor.signature_invokes.get(first)
            ));
            signature.invokes = HandleSpan::from_parts(first, 1);
            TypeRemap::new(&mut target, SymbolRebinding::new(&substitutions, &[]))
                .signature(&mut signature);
            assert_eq!(
                target.signature_invokes.get(first).target,
                AuthoredInvocationTarget::Service(new)
            );
            assert_eq!(
                predecessor.signature_invokes.get(first).target,
                AuthoredInvocationTarget::Service(old)
            );
        }
    }

    #[test]
    fn provider_readiness_copies_and_rebinds_its_exact_requirement_type_once() {
        let owner = SymbolHandle::from_parts(3, 1);
        let binder = SymbolHandle::from_parts(4, 1);
        let mut source = TypedTreeTables::default();
        let requirement = source
            .type_reference_table
            .insert(TypeReferenceNode::Named {
                symbol: binder,
                name: crate::source_state::name::Identifier::generated("T"),
            });
        let request = BuildSelectionRequest::ProviderReadiness(ProviderReadinessRequest {
            source_span: Default::default(),
            requirement,
            backing: ProductDeclarationOperand::default(),
        });
        let preparation = source
            .expression_table
            .insert_build_selection_call(BuildSelectionCall {
                request: request.clone(),
                operation: Protocol::Prepare,
            });
        let request = source
            .expression_table
            .insert_build_selection_call(BuildSelectionCall {
                request,
                operation: Protocol::AwaitProvider,
            });
        let prepared = source
            .expression_table
            .insert(ExpressionNode::Call(Box::new(TableCallExpression {
                build_selection: preparation,
                ..Default::default()
            })));
        source
            .expression_table
            .retain_build_selection_inputs(
                prepared,
                BuildSelectionInputs {
                    request: preparation,
                    lexical_owner: owner,
                    phase: BuildSelectionPhase::Preparation,
                    inputs: Vec::new(),
                },
            )
            .unwrap();
        let arguments = source
            .expression_table
            .insert_expression_handles([prepared]);
        let commit = source
            .expression_table
            .insert(ExpressionNode::Call(Box::new(TableCallExpression {
                build_selection: request,
                arguments,
                ..Default::default()
            })));
        source
            .expression_table
            .retain_build_selection_inputs(
                commit,
                BuildSelectionInputs {
                    request,
                    lexical_owner: owner,
                    phase: BuildSelectionPhase::Commit,
                    inputs: Vec::new(),
                },
            )
            .unwrap();
        let mut target = TypedTreeTables::default();
        target.type_reference_table.insert(TypeReferenceNode::Unit);
        let copied = TypeCopy::new(&source, &mut target, &mut Vec::new())
            .expression_graph(commit)
            .root;
        let inputs = target
            .expression_table
            .build_selection_inputs(copied)
            .unwrap()
            .unwrap();
        let request = inputs.request;
        let BuildSelectionRequest::ProviderReadiness(applied) = target
            .expression_table
            .build_selection_request(request)
            .unwrap()
        else {
            panic!("readiness request")
        };
        let copied_requirement = applied.requirement;
        assert_ne!(copied_requirement, requirement);
        assert!(
            matches!(target.type_reference_table.type_reference(copied_requirement), TypeReferenceNode::Named { symbol, .. } if *symbol == binder)
        );
        let next_binder = SymbolHandle::from_parts(5, 1);
        let next_owner = SymbolHandle::from_parts(6, 1);
        let substitutions = [(binder, next_binder), (owner, next_owner)];
        TypeRemap::new(&mut target, SymbolRebinding::new(&substitutions, &[])).expression(copied);
        assert!(
            matches!(target.type_reference_table.type_reference(copied_requirement), TypeReferenceNode::Named { symbol, .. } if *symbol == next_binder)
        );
        assert_eq!(
            target
                .expression_table
                .build_selection_inputs(copied)
                .unwrap()
                .unwrap()
                .lexical_owner,
            next_owner
        );
        assert!(
            matches!(source.type_reference_table.type_reference(requirement), TypeReferenceNode::Named { symbol, .. } if *symbol == binder)
        );
    }

    #[test]
    fn handle_copy_map_and_visit_set_rehash_past_inline_limit() {
        let mut copy_map = HandleCopyMap::<u32>::default();
        let mut visit_set = HandleVisitSet::<u32>::default();
        for step in (0u32..36).rev() {
            let source_handle = Handle::<u32>::from_parts(step, (step % 3) + 1);
            let copied_handle = Handle::<u32>::from_parts(step + 100, 1);
            copy_map.insert(source_handle, copied_handle);
            assert!(visit_set.insert(source_handle));
            assert!(!visit_set.insert(source_handle));
        }
        assert!(copy_map.slots.is_some());
        assert!(visit_set.slots.is_some());
        for step in 0u32..36 {
            let source_handle = Handle::<u32>::from_parts(step, (step % 3) + 1);
            let copied_handle = Handle::<u32>::from_parts(step + 100, 1);
            assert_eq!(copy_map.get(source_handle), Some(copied_handle));
            assert!(!visit_set.insert(source_handle));
        }
        assert_eq!(copy_map.get(Handle::<u32>::from_parts(999, 1)), None);
    }
}
