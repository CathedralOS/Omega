//! A type variable has a logical identity and an independent storage carrier.
//! The carrier keeps the original binder and unknown contents. It grants no
//! geometry, field access or cleanup permission.
use crate::source_state::data::TypeParameterKind;
use crate::source_state::types::{TypeReferenceHandle, TypeReferenceNode};
use semantic_vocabulary::{MachineId, StructuralTypeId};
use symbols::SymbolHandle;
use terminal_check_tables::values::RigidType;
use terminal_check_tables::{Checked, Construct, Refusal, RefusalReason, RefusalSite};

use crate::body::{RecordType, StorageShape, ValueType};
use crate::read::{Program, places::RecordSource};

fn identity(machine: MachineId, detail: impl Into<String>) -> Refusal {
    Refusal {
        reason: RefusalReason::ForeignIdentity,
        site: RefusalSite::Machine(machine, Construct::Machine),
        source_span: None,
        detail: detail.into(),
        obligation: None,
    }
}

pub(in crate::read) struct ParameterStorage {
    pub rigid: RigidType,
    pub declaration: SymbolHandle,
    pub storage: StructuralTypeId,
    pub reference: TypeReferenceHandle,
    multiplicity: terminal_psi::StructuralMultiplicity,
}

pub(in crate::read) fn is_reflection_callable_info_carrier(
    typed: &crate::source_state::TypedTrees,
    reference: TypeReferenceHandle,
) -> bool {
    use language_core::core_vocabulary::{CoreVocabulary, ReflectionDeclaration};
    if !typed
        .type_reference_table
        .contains_type_reference(reference)
    {
        return false;
    }
    let inner = match typed.type_reference_table.type_reference(reference) {
        TypeReferenceNode::FixedArray { element_type, .. } => *element_type,
        _ => reference,
    };
    if !typed.type_reference_table.contains_type_reference(inner) {
        return false;
    }
    let symbol = match typed.type_reference_table.type_reference(inner) {
        TypeReferenceNode::Named { symbol, .. }
        | TypeReferenceNode::Generic {
            base_symbol: symbol,
            ..
        } => *symbol,
        _ => return false,
    };
    typed.core_vocabulary(symbol)
        == Some(CoreVocabulary::Reflection(
            ReflectionDeclaration::CallableInfo,
        ))
}

pub(in crate::read) fn can_check_implementation_parameter(
    typed: &crate::source_state::TypedTrees,
    parameter: &crate::source_state::data::TypeParameter,
) -> bool {
    match parameter.kind {
        TypeParameterKind::Type => true,
        TypeParameterKind::Const { type_reference } if parameter.bounds == Default::default() => {
            crate::source_state::canonical_const_carrier_is_supported(typed, type_reference)
                || is_reflection_callable_info_carrier(typed, type_reference)
        }
        _ => false,
    }
}

pub(in crate::read) fn rigid_type_scope<'a>(
    parameters: impl IntoIterator<Item = &'a crate::source_state::data::TypeParameter>,
) -> Vec<(SymbolHandle, ValueType)> {
    parameters
        .into_iter()
        .enumerate()
        .filter(|(_, parameter)| parameter.kind == TypeParameterKind::Type)
        .map(|(position, parameter)| {
            (
                parameter.symbol,
                ValueType::Rigid(RigidType(position as u32)),
            )
        })
        .collect()
}

impl Program<'_> {
    pub(in crate::read) fn is_const_reflection_binder(&self, symbol: SymbolHandle) -> bool {
        if !symbol.is_valid() || !self.typed.symbols.symbols().nodes().is_valid(symbol) {
            return false;
        }
        let parent = self.typed.symbols.get(symbol).parent;
        if !parent.is_valid() {
            return false;
        }
        self.typed
            .declaration_type_parameters(parent)
            .iter()
            .any(|parameter| {
                parameter.symbol == symbol
                    && matches!(
                        parameter.kind,
                        TypeParameterKind::Const { type_reference }
                            if is_reflection_callable_info_carrier(self.typed, type_reference)
                    )
            })
    }

    pub(in crate::read) fn extended_source_scope(
        &self,
        bindings: Vec<(
            SymbolHandle,
            crate::source_state::types::TypeReferenceHandle,
        )>,
    ) -> std::sync::Arc<crate::source_state::SourceTypeScope> {
        if bindings.is_empty() {
            return self.source_scope.clone();
        }
        std::sync::Arc::new(crate::source_state::SourceTypeScope {
            parent: Some(self.source_scope.clone()),
            substitutions: bindings,
            rigid_parameters: Vec::new(),
        })
    }

    pub(in crate::read) fn parameter_storage(
        &mut self,
        machine: MachineId,
        rigid: RigidType,
        reference: TypeReferenceHandle,
    ) -> Checked<ValueType> {
        let fault = |detail| identity(machine, detail);
        let table = &self.typed.type_reference_table;
        let TypeReferenceNode::Named { symbol, .. } = table.type_reference(reference) else {
            return Err(fault("type parameter lost its exact source reference"));
        };
        let symbol = *symbol;
        if !self.typed.symbols.symbols().nodes().is_valid(symbol) {
            return Err(fault("type parameter has a stale source declaration"));
        }
        let ordinal = usize::try_from(rigid.0)
            .map_err(|_| fault("type parameter ordinal exceeds this host"))?;
        if let Some(known) = self.rigid_storage.get(ordinal).and_then(Option::as_ref) {
            if known.declaration != symbol {
                return Err(fault(
                    "rigid type identity belongs to another source binder",
                ));
            }
            return Ok(ValueType::record(known.storage));
        }
        let owner = self.typed.symbols.get(symbol).parent;
        let parameters = self.typed.declaration_type_parameters(owner);
        let parameter = parameters
            .iter()
            .find(|parameter| parameter.symbol == symbol)
            .or_else(|| {
                self.typed
                    .prepared_callable_signatures()
                    .find_map(|signature| {
                        self.typed
                            .state_signature_type_parameters(signature)
                            .iter()
                            .find(|parameter| parameter.symbol == symbol)
                    })
            })
            .ok_or_else(|| fault("type parameter has no binder in its declaring scope"))?;
        let mathematical_type = self.mathematical
            && matches!(parameter.kind, TypeParameterKind::Value { type_reference }
            if self.typed.mathematical_sort_argument(type_reference).is_some());
        if parameter.kind != TypeParameterKind::Type && !mathematical_type {
            return Err(fault("type parameter has an unrepresented kind"));
        }
        let identity = self.typed.package_qualified_type_identity_text(reference);
        if identity.is_empty() {
            return Err(fault("type parameter has no complete declared identity"));
        }
        let multiplicity = match parameter.bounds.multiplicity {
            language_core::Multiplicity::Unrestricted => {
                terminal_psi::StructuralMultiplicity::Unrestricted
            }
            language_core::Multiplicity::Affine => terminal_psi::StructuralMultiplicity::Affine,
            language_core::Multiplicity::Linear => terminal_psi::StructuralMultiplicity::Linear,
        };
        let record_type = RecordType {
            multiplicity,
            cleanup: None,
            identity,
            shape: StorageShape::TypeParameter(rigid),
            requires: Vec::new(),
            authored_layout: None,
            has_erased_lifetimes: false,
            erased: Vec::new(),
        };
        let source = RecordSource {
            constant_input_owner: None,
            declaration: symbol,
            cleanup: None,
            application: Some(crate::source_state::SourceTypeApplication {
                reference,
                substitutions: Vec::new(),
                scope: Default::default(),
            }),
            region_owner: owner,
            fields: Vec::new(),
            cases: Vec::new(),
            erased: Vec::new(),
        };
        let storage = self.push_record_row(record_type, source);
        self.rigid_storage
            .resize_with(self.rigid_storage.len().max(ordinal + 1), || None);
        self.rigid_storage[ordinal] = Some(ParameterStorage {
            rigid,
            declaration: symbol,
            storage,
            reference,
            multiplicity,
        });
        Ok(ValueType::record(storage))
    }

    pub(crate) fn generic_storage_bindings(
        &self,
        machine: MachineId,
    ) -> Checked<Vec<terminal_check_tables::program::GenericStorageBinding>> {
        if self.rigid_storage.is_empty() {
            return Ok(Vec::new());
        }
        self.rigid_storage
            .iter()
            .flatten()
            .map(|parameter| {
                let Some(record) = self.records.get(parameter.storage) else {
                    return Err(identity(
                        machine,
                        "registered type parameter lost its storage carrier",
                    ));
                };
                Ok(terminal_check_tables::program::GenericStorageBinding {
                    parameter: parameter.declaration,
                    ordinal: parameter.rigid.0,
                    storage: parameter.storage,
                    identity: record.identity.clone(),
                    multiplicity: parameter.multiplicity,
                })
            })
            .collect()
    }

    /// A binder and its storage carrier name the same applied type. Keep all
    /// other type and qualification comparisons exact, including concrete types.
    pub(in crate::read) fn same_type_arguments(
        &self,
        left: &[ValueType],
        right: &[ValueType],
    ) -> bool {
        left.len() == right.len()
            && left.iter().zip(right).all(|(left, right)| {
                left == right
                    || matches!(
                        (self.logical_parameter(*left), self.logical_parameter(*right)),
                        (Some(left), Some(right)) if left == right
                    )
            })
    }

    pub(in crate::read) fn logical_parameter(&self, value: ValueType) -> Option<RigidType> {
        match value {
            ValueType::Rigid(rigid) => Some(rigid),
            ValueType::Record(storage, qualification, _) if qualification.is_none() => {
                match self.records.get(storage)?.shape {
                    StorageShape::TypeParameter(rigid) => Some(rigid),
                    _ => None,
                }
            }
            _ => None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::source_state::TypedTrees;
    use crate::source_state::data::TypeParameter;
    use crate::source_state::machine::Machine;
    use crate::source_state::name::Identifier;
    use crate::source_symbols::{SymbolTableBuilder, builtin_type_symbols};
    use symbols::{BuiltinTypeAtom, SymbolKind, SymbolNameRef};

    fn diag_id() -> MachineId {
        MachineId::new(1).expect("nonzero machine id")
    }

    #[test]
    fn parameter_storage_allocates_valid_binder_and_reports_corrupt_identities() {
        let mut builder = SymbolTableBuilder::new();
        let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let decls = builder.insert_children(
            root,
            builtin_type_symbols().into_iter().chain([
                (SymbolKind::Machine, SymbolNameRef::Static("owner")),
                (SymbolKind::TypeParameter, SymbolNameRef::Static("orphan")),
            ]),
        );
        let owner = decls.handle_at(symbols::BUILTIN_TYPE_COUNT as u32);
        let orphan = decls.handle_at(symbols::BUILTIN_TYPE_COUNT as u32 + 1);
        let params = builder.insert_children(
            owner,
            [
                (SymbolKind::TypeParameter, SymbolNameRef::Static("T")),
                (SymbolKind::TypeParameter, SymbolNameRef::Static("U")),
                (SymbolKind::TypeParameter, SymbolNameRef::Static("N")),
            ],
        );
        let param_t = params.handle_at(0);
        let param_u = params.handle_at(1);
        let param_n = params.handle_at(2);

        let mut typed = TypedTrees {
            symbols: builder.finish(),
            ..Default::default()
        };
        let u64_sym = typed
            .symbols
            .builtin_atom_symbol(BuiltinTypeAtom::U64)
            .expect("u64 builtin");
        let u64_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol: u64_sym,
            name: Identifier::generated("u64"),
        });
        let t_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol: param_t,
            name: Identifier::generated("T"),
        });
        let u_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol: param_u,
            name: Identifier::generated("U"),
        });
        let n_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol: param_n,
            name: Identifier::generated("N"),
        });
        let orphan_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol: orphan,
            name: Identifier::generated("orphan"),
        });
        let unit_ref = typed.type_reference_table.insert(TypeReferenceNode::Unit);
        let stale_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol: SymbolHandle::invalid(),
            name: Identifier::generated("stale"),
        });
        let tparams = typed.data_type_parameters.insert_many([
            TypeParameter {
                name: "T".into(),
                symbol: param_t,
                kind: TypeParameterKind::Type,
                bounds: Default::default(),
            },
            TypeParameter {
                name: "U".into(),
                symbol: param_u,
                kind: TypeParameterKind::Type,
                bounds: Default::default(),
            },
            TypeParameter {
                name: "N".into(),
                symbol: param_n,
                kind: TypeParameterKind::Const {
                    type_reference: u64_ref,
                },
                bounds: Default::default(),
            },
        ]);
        typed.push_machine(Machine {
            symbol: owner,
            type_parameters: tparams,
            ..Default::default()
        });

        let mut program = Program::new(&typed, false);
        let id = diag_id();

        // Positive: allocates and reuses rigid storage, and publishes its binding.
        let first = program.parameter_storage(id, RigidType(0), t_ref).unwrap();
        let second = program.parameter_storage(id, RigidType(0), t_ref).unwrap();
        assert_eq!(first, second);
        let bindings = program.generic_storage_bindings(id).unwrap();
        assert_eq!(bindings.len(), 1);
        assert_eq!(bindings[0].parameter, param_t);

        // Negative twins: corrupt producer/internal identities report ForeignIdentity.
        for (label, rigid, reference, expected_detail) in [
            (
                "non-named reference",
                RigidType(1),
                unit_ref,
                "type parameter lost its exact source reference",
            ),
            (
                "stale symbol",
                RigidType(1),
                stale_ref,
                "type parameter has a stale source declaration",
            ),
            (
                "conflicting ordinal",
                RigidType(0),
                u_ref,
                "rigid type identity belongs to another source binder",
            ),
            (
                "missing binder in scope",
                RigidType(1),
                orphan_ref,
                "type parameter has no binder in its declaring scope",
            ),
            (
                "non-type parameter kind",
                RigidType(2),
                n_ref,
                "type parameter has an unrepresented kind",
            ),
        ] {
            let refusal = program.parameter_storage(id, rigid, reference).unwrap_err();
            assert_eq!(refusal.reason, RefusalReason::ForeignIdentity, "{label}");
            assert_eq!(refusal.detail, expected_detail, "{label}");
        }

        // Negative: registered type parameter pointing to an absent storage row.
        program.rigid_storage.push(Some(ParameterStorage {
            rigid: RigidType(9),
            declaration: param_u,
            storage: StructuralTypeId::new(999).expect("nonzero"),
            reference: u_ref,
            multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
        }));
        let refusal = program.generic_storage_bindings(id).unwrap_err();
        assert_eq!(refusal.reason, RefusalReason::ForeignIdentity);
        assert_eq!(
            refusal.detail,
            "registered type parameter lost its storage carrier"
        );
    }
}
