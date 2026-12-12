//! One source storage-description pass over the shared reader's canonical
//! record namespace. This pass parses no body and grants no value, lifetime,
//! access, initialization, disposal or claim authority.
#![deny(clippy::wildcard_enum_match_arm)]

use crate::source_state::types::{TypeReferenceHandle, TypeReferenceNode};
use semantic_vocabulary::MachineId;
use terminal_check_tables::Checked;

use crate::publication::calling::PreparedCallingStorage;
use crate::read::Program;
use crate::read::calling::SourceCallingPolicies;

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub(in crate::read) enum TypePurpose {
    #[default]
    Value,
    StorageDescription,
}

pub(crate) struct PreparedCallingDescriptions {
    pub(crate) signatures: Vec<PreparedCallingStorage>,
}

impl Program<'_> {
    /// Both default and selected policies describe the same retained source
    /// application. Interpret supplied types before installing its simultaneous
    /// required frame; const operands remain in the binding list and ABI key.
    pub(in crate::read) fn bind_calling_storage_substitutions(
        &mut self,
        context: MachineId,
        source: symbols::SymbolHandle,
        substitutions: &[(symbols::SymbolHandle, TypeReferenceHandle)],
    ) -> Checked<()> {
        self.scope.clear();
        self.lifetime_owner = source;
        if substitutions.is_empty() {
            return Ok(());
        }
        let mut type_parameter_count = 0usize;
        for (entry_index, &(parameter, actual)) in substitutions.iter().enumerate() {
            if substitutions[..entry_index]
                .iter()
                .any(|(prior_parameter, _)| *prior_parameter == parameter)
            {
                return Err(crate::read::unavailable(
                    context,
                    "calling storage needs its complete repeated-binder application scopes",
                ));
            }
            let Some(data_parameter) = self.typed.data_type_parameter_by_symbol(parameter) else {
                return Err(crate::publication::identity(
                    context,
                    "calling storage has a stale source application binding",
                ));
            };
            if !self.typed.symbols.symbols().nodes().is_valid(parameter)
                || !self
                    .typed
                    .type_reference_table
                    .contains_type_reference(actual)
            {
                return Err(crate::publication::identity(
                    context,
                    "calling storage has a stale source application binding",
                ));
            }
            if data_parameter.kind == crate::source_state::data::TypeParameterKind::Type {
                type_parameter_count += 1;
            }
        }
        if type_parameter_count == 0 {
            return Ok(());
        }
        // Non-type operands remain in the complete ABI key and
        // original binding list. Reading one as a type is never a
        // fabricated scalar value or an erased actual.
        let mut supplied_types = Vec::with_capacity(type_parameter_count);
        for &(parameter, actual) in substitutions {
            if self
                .typed
                .data_type_parameter_by_symbol(parameter)
                .is_some_and(|parameter| {
                    parameter.kind == crate::source_state::data::TypeParameterKind::Type
                })
            {
                let value = self.value_type(context, actual)?;
                supplied_types.push((parameter, value));
            }
        }
        // Actuals are interpreted in their supplier namespace,
        // before the simultaneous required frame is installed.
        self.scope = supplied_types;
        Ok(())
    }

    /// Describe selected ABI storage after the complete body closure. The
    /// reader remains in its storage phase; describing a carrier never admits
    /// it as an executable value or permits discovery of another body.
    pub(crate) fn prepare_calling_storage(
        &mut self,
        context: MachineId,
        source: &SourceCallingPolicies,
    ) -> Checked<PreparedCallingDescriptions> {
        if self.type_purpose != TypePurpose::StorageDescription {
            return Err(crate::publication::identity(
                context,
                "calling storage before the complete body closure",
            ));
        }
        let typed = self.typed;
        let signatures = source.signatures(typed, context)?;
        let previous_scope = std::mem::take(&mut self.scope);
        let previous_owner = self.lifetime_owner;
        let result = (|| {
            // Read headers in the shared record namespace before describing
            // their ABI storage. Reading a linear type establishes no value
            // or ownership claim.
            self.read_calling_requirement_headers(context, source)?;
            let mut descriptions = Vec::with_capacity(source.signatures.len());
            for signature in signatures {
                let signature = signature?;
                descriptions.push(self.prepare_calling_signature_storage(context, signature)?);
            }
            Ok(PreparedCallingDescriptions {
                signatures: descriptions,
            })
        })();
        self.scope = previous_scope;
        self.lifetime_owner = previous_owner;
        result
    }

    fn prepare_calling_signature_storage(
        &mut self,
        context: MachineId,
        signature: &crate::source_state::service_declarations::signatures::PreparedBoundaryAbiSignature,
    ) -> Checked<PreparedCallingStorage> {
        let typed = self.typed;
        let mut projections = signature.projections_in_context(typed, self.purpose);
        let selected = projections.next().ok_or_else(|| {
            crate::publication::identity(
                context,
                "calling ABI has no declaration in the selected checked context",
            )
        })?;
        let physical_owner = selected
            .physical_owner
            .as_ref()
            .map_err(|reason| crate::read::unavailable(context, reason.clone()))?;
        let mut agreed = None;
        for original in std::iter::once(selected).chain(projections) {
            if agreed.is_some()
                && (original.formals != selected.formals
                    || original.default_eligible != selected.default_eligible
                    || original.physical_owner != selected.physical_owner)
            {
                return Err(crate::publication::identity(
                    context,
                    "equal declaration ABI keys have different declarations in the selected checked context",
                ));
            }
            let telescope = original
                .telescope
                .as_ref()
                .map_err(|reason| crate::read::unavailable(context, reason.clone()))?;
            let projection = original
                .storage
                .as_ref()
                .map_err(|reason| crate::read::unavailable(context, reason.clone()))?;
            if projection.parameters.len() != telescope.parameters.len() {
                return Err(crate::publication::identity(
                    context,
                    "calling storage differs from its exact native formal telescope",
                ));
            }
            self.bind_calling_storage_substitutions(
                context,
                original.source,
                &projection.substitutions,
            )?;
            let typed = self.typed;
            let has_substitutions = !projection.substitutions.is_empty();
            let mut parameters = Vec::with_capacity(projection.parameters.len());
            for &reference in &projection.parameters {
                let reference = if has_substitutions {
                    crate::source_state::type_system::source_projections::substituted_type_reference(
                        typed,
                        reference,
                        &projection.substitutions,
                    )
                } else {
                    reference
                };
                // Both publications describe the same declared formal.
                // Keep its canonical direct carrier, including borrowed
                // slice descriptors and their callback backing.
                parameters.push(
                    self.calling_abi_parameter(context, reference)
                        .map_err(|reason| crate::read::unavailable(context, reason))?,
                );
            }
            let omitted_unit = !projection.result.is_valid()
                && {
                    if let Some((_, declared)) = typed.trait_machine_signature(original.source) {
                        !declared.return_type.is_valid()
                    } else if let Some(machine) = typed.machine_by_symbol(original.source) {
                        matches!(typed.machine_states(machine).as_array(), Some([state]) if !state.return_type.is_valid())
                    } else {
                        false
                    }
                };
            if !omitted_unit
                && !typed
                    .type_reference_table
                    .contains_type_reference(projection.result)
            {
                return Err(crate::publication::identity(
                    context,
                    "calling storage lost its explicit result type",
                ));
            }
            let result = if omitted_unit
                || matches!(
                    typed.type_reference_table.type_reference(projection.result),
                    TypeReferenceNode::Unit
                ) {
                None
            } else {
                let reference = if has_substitutions {
                    crate::source_state::type_system::source_projections::substituted_type_reference(
                        typed,
                        projection.result,
                        &projection.substitutions,
                    )
                } else {
                    projection.result
                };
                Some(
                    self.calling_abi_storage(context, reference)
                        .map_err(|reason| crate::read::unavailable(context, reason))?,
                )
            };
            if let Some((prior_parameters, prior_result, prior_telescope)) = agreed.as_ref() {
                if prior_parameters != &parameters
                    || prior_result != &result
                    || prior_telescope != telescope
                {
                    return Err(crate::publication::identity(
                        context,
                        "equal declaration ABI keys have different complete storage projections",
                    ));
                }
            } else {
                agreed = Some((parameters, result, telescope.clone()));
            }
        }
        let (parameters, result, telescope) = agreed.ok_or_else(|| {
            crate::publication::identity(
                context,
                "calling ABI has no exact source storage projection",
            )
        })?;
        Ok(PreparedCallingStorage {
            id: signature.id,
            parameters,
            result,
            telescope,
            formals: selected.formals.clone(),
            default_eligible: selected.default_eligible,
            physical_owner: *physical_owner,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use terminal_check_tables::RefusalReason;

    #[test]
    fn stale_calling_storage_binding_refuses_as_foreign_identity() {
        let typed = crate::source_state::TypedTrees::default();
        let mut program = Program::new(&typed, false);
        let context = MachineId::new(1).unwrap();
        let refusal = program
            .bind_calling_storage_substitutions(
                context,
                symbols::SymbolHandle::invalid(),
                &[(
                    symbols::SymbolHandle::invalid(),
                    TypeReferenceHandle::invalid(),
                )],
            )
            .unwrap_err();
        assert_eq!(refusal.reason, RefusalReason::ForeignIdentity);
        assert_eq!(
            refusal.detail,
            "calling storage has a stale source application binding"
        );
    }

    #[test]
    fn calling_storage_refusals_cover_repeated_binders_and_unavailable_projections() {
        use crate::source_inputs::SourceMap;
        use crate::source_state::data::{DataDefinition, TypeParameter, TypeParameterKind};
        use crate::source_state::name::Identifier;
        use crate::source_state::service_declarations::signatures::{
            PreparedAbiSource, PreparedAbiStorage, PreparedBoundaryAbiSignature,
        };
        use crate::source_symbols::SymbolTableBuilder;
        use semantic_vocabulary::{CallingSignatureId, ScalarType};
        use source_admission::{SourceOrigin, SourceResolutionStratum};
        use source_provenance::DependencyScope;
        use source_text::{SourceSpan, Span};
        use std::sync::Arc;
        use symbols::{BuiltinTypeAtom, SymbolHandle, SymbolKind, SymbolNameRef};

        let mut sources = SourceMap::default();
        let source_id = sources
            .add_checked_instance(
                "package/api.omg".into(),
                "read",
                "package".into(),
                None,
                SourceOrigin::User,
                SourceResolutionStratum::Base,
                DependencyScope::Product,
            )
            .source_id;
        let mut builder = SymbolTableBuilder::with_sources(Some(Arc::new(sources)));
        let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let children = SymbolTableBuilder::child_handles(
            builder.insert_children(
                root,
                crate::source_symbols::builtin_type_symbols()
                    .into_iter()
                    .chain([
                        (
                            SymbolKind::Machine,
                            SymbolNameRef::Source(SourceSpan::new(source_id, Span::new(0, 4))),
                        ),
                        (SymbolKind::Data, SymbolNameRef::Static("Box")),
                        (SymbolKind::TypeParameter, SymbolNameRef::Static("T")),
                        (SymbolKind::TypeParameter, SymbolNameRef::Static("Rigid")),
                    ]),
            ),
        )
        .collect::<Vec<_>>();
        let owner_machine = children[children.len() - 4];
        let box_symbol = children[children.len() - 3];
        let binder_symbol = children[children.len() - 2];
        let rigid_symbol = children[children.len() - 1];
        let u32_symbol = children[BuiltinTypeAtom::Integer(
            numerics::integer_carrier::FixedInteger::unsigned(32),
        )
        .ordinal()];

        let mut typed = crate::source_state::TypedTrees {
            symbols: builder.finish(),
            ..Default::default()
        };
        let u32_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol: u32_symbol,
            name: Identifier::generated("u32"),
        });
        let rigid_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol: rigid_symbol,
            name: Identifier::generated("Rigid"),
        });
        let type_parameters = typed.data_type_parameters.insert_many([TypeParameter {
            symbol: binder_symbol,
            name: Identifier::generated("T"),
            kind: TypeParameterKind::Type,
            ..Default::default()
        }]);
        typed.push_data_definition(DataDefinition {
            symbol: box_symbol,
            name: Identifier::generated("Box"),
            type_parameters,
            ..Default::default()
        });

        let context = MachineId::new(1).unwrap();

        // 1. Repeated binder in calling storage substitutions refuses as Unsupported.
        let mut program = Program::new(&typed, false);
        let repeated = program
            .bind_calling_storage_substitutions(
                context,
                owner_machine,
                &[(binder_symbol, u32_ref), (binder_symbol, u32_ref)],
            )
            .unwrap_err();
        assert_eq!(repeated.reason, RefusalReason::Unsupported);
        assert_eq!(
            repeated.detail,
            "calling storage needs its complete repeated-binder application scopes"
        );

        let id = CallingSignatureId::for_application(
            "Service::read",
            "Service",
            std::iter::empty::<(u32, semantic_vocabulary::CallingOperandKind, &str)>(),
        );
        let unit_ref = typed.type_reference_table.insert(TypeReferenceNode::Unit);
        let run_prepare = |source_entry: PreparedAbiSource, scope_val: Option<SymbolHandle>| {
            let mut program = Program::new(&typed, false);
            program.type_purpose = TypePurpose::StorageDescription;
            if let Some(sym) = scope_val {
                program.scope.push((
                    sym,
                    crate::body::ValueType::Rigid(terminal_check_tables::values::RigidType(0)),
                ));
            }
            let signature = PreparedBoundaryAbiSignature {
                id,
                requirement_identity: "Service::read".into(),
                declaring_application: "Service".into(),
                operands: Vec::new(),
                projections: vec![source_entry],
            };
            program.prepare_calling_signature_storage(context, &signature)
        };
        let base_source = || PreparedAbiSource {
            source: owner_machine,
            formals: Vec::new(),
            default_eligible: true,
            physical_owner: Ok(semantic_vocabulary::CallingDeclarationOwner::BoundaryTrait),
            telescope: Ok(Default::default()),
            storage: Ok(PreparedAbiStorage {
                parameters: Vec::new(),
                result: unit_ref,
                substitutions: Vec::new(),
            }),
        };

        let assert_unsupported =
            |source_entry: PreparedAbiSource, scope_val: Option<SymbolHandle>| match run_prepare(
                source_entry,
                scope_val,
            ) {
                Err(err) => assert_eq!(err.reason, RefusalReason::Unsupported),
                Ok(_) => panic!("expected Unsupported refusal"),
            };

        // 2. physical_owner unavailable.
        let mut missing_owner = base_source();
        missing_owner.physical_owner =
            Err("declaration ABI has no exact physical calling owner".into());
        assert_unsupported(missing_owner, None);

        // 3. telescope unavailable.
        let mut missing_telescope = base_source();
        missing_telescope.telescope = Err("unavailable Build callback telescope".into());
        assert_unsupported(missing_telescope, None);

        // 4. storage unavailable.
        let mut missing_storage = base_source();
        missing_storage.storage = Err(
            "declaration ABI requires its complete declaring and non-callback local application"
                .into(),
        );
        assert_unsupported(missing_storage, None);

        // 5. calling_abi_parameter unavailable (rigid parameter type).
        let mut rigid_param_source = base_source();
        rigid_param_source.telescope = Ok(
            application_identity::callback_declarations::BoundaryTelescope {
                parameters: vec![
                    application_identity::callback_declarations::BoundaryRuntimeFormal {
                        identity: semantic_vocabulary::NativeParameterId::new(1).unwrap(),
                        native_ordinal: 0,
                    },
                ],
                ..Default::default()
            },
        );
        rigid_param_source.storage = Ok(PreparedAbiStorage {
            parameters: vec![rigid_ref],
            result: unit_ref,
            substitutions: Vec::new(),
        });
        assert_unsupported(rigid_param_source, Some(rigid_symbol));

        // 6. calling_abi_storage unavailable (rigid result type).
        let mut rigid_result_source = base_source();
        rigid_result_source.storage = Ok(PreparedAbiStorage {
            parameters: Vec::new(),
            result: rigid_ref,
            substitutions: Vec::new(),
        });
        assert_unsupported(rigid_result_source, Some(rigid_symbol));
        let _ = ScalarType::Boolean;
    }
}
