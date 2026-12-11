//! Whether a concrete witness requires unsized inline storage, independent of
//! its target's word or pointer size.

use crate::TypedTrees;
use crate::data::{DataDefinition, DataField};
use crate::types::{TypeReferenceHandle, TypeReferenceNode};
use arena::HandleKeyMap;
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

#[derive(Default)]
struct StorageCheck {
    active: Vec<SymbolHandle>,
    complete: HandleKeyMap<(SymbolHandle, Vec<bool>), bool>,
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
                    return self.nominal(program, *symbol, Vec::new());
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
                    let arguments = types
                        .type_reference_handles(*arguments)
                        .iter()
                        .map(|arg| self.unsized_type(program, *arg, bindings))
                        .collect();
                    return self.nominal(program, *base_symbol, arguments);
                }
            }
        }
    }

    fn nominal(
        &mut self,
        program: &TypedTrees,
        symbol: SymbolHandle,
        arguments: Vec<bool>,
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
            let bindings: Vec<_> = program
                .data_type_parameters(data)
                .iter()
                .zip(&key.1)
                .map(|(binder, value)| (binder.symbol, *value))
                .collect();
            program
                .stored_data_fields(data)
                .any(|field| self.unsized_type(program, field.type_reference, &bindings))
        };
        self.active.pop();
        self.complete.insert(key, unsized_storage);
        unsized_storage
    }
}
