//! Whether a concrete witness requires unsized inline storage, independent of
//! its target's word or pointer size.

use crate::TypedTrees;
use crate::data::{DataDefinition, DataField};
use crate::storage::declaration_tables_and_index::flat_handle_index::FlatKeyMap;
use crate::types::{TypeReferenceHandle, TypeReferenceNode};
use symbols::SymbolHandle;

impl TypedTrees {
    /// A bare slice has no fixed size; a reference or callable value has its
    /// own size. Generic parameters in a checking form defer to substitution.
    /// The caller has already established this is a live type reference.
    pub fn package_witness_is_unsized(&self, mut witness: TypeReferenceHandle) -> bool {
        let types = &self.type_reference_table;
        loop {
            match types.type_reference(witness) {
                TypeReferenceNode::Slice { .. } => return true,
                TypeReferenceNode::Reference { .. }
                | TypeReferenceNode::Callable { .. }
                | TypeReferenceNode::Unit
                | TypeReferenceNode::ConstExpression(_) => return false,
                TypeReferenceNode::Constrained { base_type, .. } => witness = *base_type,
                TypeReferenceNode::FixedArray { element_type, .. } => witness = *element_type,
                TypeReferenceNode::Named { symbol, .. } => {
                    if self.unique_data_definition_by_symbol(*symbol).is_none() {
                        return false;
                    }
                    break;
                }
                TypeReferenceNode::Generic { base_symbol, .. } => {
                    if self
                        .unique_data_definition_by_symbol(*base_symbol)
                        .is_none()
                    {
                        return false;
                    }
                    break;
                }
            }
        }
        StorageCheck::default().unsized_type(self, witness, &[])
    }

    /// Runtime fields contributed by the record or any one of its cases.
    pub fn stored_data_fields<'a>(
        &'a self,
        data: &DataDefinition,
    ) -> impl Iterator<Item = &'a DataField> {
        self.data_members(data)
            .into_iter()
            .flat_map(|member| {
                let payload = member
                    .as_variant()
                    .into_iter()
                    .flat_map(|case| self.data_payload_fields(case));
                member.as_field().into_iter().chain(payload)
            })
            .filter(|field| !field.relevance.is_erased())
    }
}

const INLINE_ARGUMENT_SIZING_LIMIT: usize = 64;
const INLINE_BINDING_LIMIT: usize = 8;

#[derive(Clone, PartialEq, Eq, Hash)]
enum ArgumentSizingKey {
    Inline {
        unsized_bits: u64,
        argument_count: u8,
    },
    Extended(Box<[bool]>),
}

impl ArgumentSizingKey {
    const fn empty() -> Self {
        Self::Inline {
            unsized_bits: 0,
            argument_count: 0,
        }
    }

    fn is_empty(&self) -> bool {
        match self {
            Self::Inline { argument_count, .. } => *argument_count == 0,
            Self::Extended(flags) => flags.is_empty(),
        }
    }

    fn len(&self) -> usize {
        match self {
            Self::Inline { argument_count, .. } => *argument_count as usize,
            Self::Extended(flags) => flags.len(),
        }
    }

    fn is_argument_unsized(&self, argument_index: usize) -> bool {
        match self {
            Self::Inline { unsized_bits, .. } => ((unsized_bits >> argument_index) & 1) != 0,
            Self::Extended(flags) => flags[argument_index],
        }
    }
}

#[derive(Default)]
struct StorageCheck {
    active: Vec<SymbolHandle>,
    complete: FlatKeyMap<(SymbolHandle, ArgumentSizingKey), bool>,
}

impl StorageCheck {
    fn unsized_type(
        &mut self,
        program: &TypedTrees,
        mut ty: TypeReferenceHandle,
        bindings: &[(SymbolHandle, bool)],
    ) -> bool {
        let types = &program.type_reference_table;
        loop {
            match types.type_reference(ty) {
                TypeReferenceNode::Slice { .. } => return true,
                TypeReferenceNode::Reference { .. }
                | TypeReferenceNode::Callable { .. }
                | TypeReferenceNode::Unit
                | TypeReferenceNode::ConstExpression(_) => return false,
                TypeReferenceNode::Constrained { base_type, .. } => ty = *base_type,
                TypeReferenceNode::FixedArray { element_type, .. } => ty = *element_type,
                TypeReferenceNode::Named { symbol, .. } => {
                    if let Some((_, unsized_storage)) =
                        bindings.iter().find(|(binder, _)| binder == symbol)
                    {
                        return *unsized_storage;
                    }
                    return self.nominal(program, *symbol, ArgumentSizingKey::empty());
                }
                TypeReferenceNode::Generic {
                    base_symbol,
                    arguments,
                    ..
                } => {
                    if program
                        .unique_data_definition_by_symbol(*base_symbol)
                        .is_none()
                    {
                        return false;
                    }
                    let argument_handles = types.type_reference_handles(*arguments);
                    let argument_key = if argument_handles.len() <= INLINE_ARGUMENT_SIZING_LIMIT {
                        let mut unsized_bits = 0u64;
                        for (argument_index, argument_handle) in argument_handles.iter().enumerate()
                        {
                            if self.unsized_type(program, *argument_handle, bindings) {
                                unsized_bits |= 1u64 << argument_index;
                            }
                        }
                        ArgumentSizingKey::Inline {
                            unsized_bits,
                            argument_count: argument_handles.len() as u8,
                        }
                    } else {
                        let flags: Box<[bool]> = argument_handles
                            .iter()
                            .map(|argument_handle| {
                                self.unsized_type(program, *argument_handle, bindings)
                            })
                            .collect();
                        ArgumentSizingKey::Extended(flags)
                    };
                    return self.nominal(program, *base_symbol, argument_key);
                }
            }
        }
    }

    fn nominal(
        &mut self,
        program: &TypedTrees,
        symbol: SymbolHandle,
        arguments: ArgumentSizingKey,
    ) -> bool {
        let Some(data) = program.unique_data_definition_by_symbol(symbol) else {
            // Builtins, an open type parameter and opaque nominal operands have
            // no authored storage fields to inspect here.
            return false;
        };
        let key = (symbol, arguments);
        if let Some(unsized_storage) = self.complete.get(&key) {
            return *unsized_storage;
        }
        if self.active.contains(&symbol) {
            // A cycle along inline field edges has no finite representation.
            // A borrowed/referenced edge never recurses into its target.
            return true;
        }
        self.active.push(symbol);
        let unsized_storage = if key.1.is_empty() {
            program
                .stored_data_fields(data)
                .any(|field| self.unsized_type(program, field.type_reference, &[]))
        } else {
            let type_parameters = program.data_type_parameters(data);
            let binding_count = type_parameters.len().min(key.1.len());
            if binding_count <= INLINE_BINDING_LIMIT {
                let mut inline_bindings = [(SymbolHandle::invalid(), false); INLINE_BINDING_LIMIT];
                for (binding_index, binder) in
                    type_parameters.iter().take(binding_count).enumerate()
                {
                    inline_bindings[binding_index] =
                        (binder.symbol, key.1.is_argument_unsized(binding_index));
                }
                let bindings = &inline_bindings[..binding_count];
                program
                    .stored_data_fields(data)
                    .any(|field| self.unsized_type(program, field.type_reference, bindings))
            } else {
                let bindings: Vec<_> = type_parameters
                    .iter()
                    .take(binding_count)
                    .enumerate()
                    .map(|(binding_index, binder)| {
                        (binder.symbol, key.1.is_argument_unsized(binding_index))
                    })
                    .collect();
                program
                    .stored_data_fields(data)
                    .any(|field| self.unsized_type(program, field.type_reference, &bindings))
            }
        };
        self.active.pop();
        self.complete.insert(key, unsized_storage);
        unsized_storage
    }
}
