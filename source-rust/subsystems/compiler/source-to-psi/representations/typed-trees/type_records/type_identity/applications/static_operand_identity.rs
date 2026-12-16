use super::identity_context::{SubstitutionSemantics, TypeIdentityContext};
use super::{
    IndexIdentityArgument, NormalizedTypeIdentity, program_intern_type_identity, substitution,
};
use crate::source_state::{TypedTrees, types::TypeReferenceHandle};
use std::cell::Cell;
use symbols::SymbolHandle;

#[derive(Clone, Copy)]
pub struct StaticOperandIdentityRequest<'a> {
    pub operand: IndexIdentityArgument<'a>,
    pub lexical_owner: SymbolHandle,
    pub substitutions: &'a [(SymbolHandle, TypeReferenceHandle)],
}

pub struct DeclaredStaticOperandIdentityRequest<'a> {
    pub operand: IndexIdentityArgument<'a>,
    pub lexical_owner: SymbolHandle,
    pub binders: &'a [(SymbolHandle, String)],
    pub lifetime_binders: &'a [(super::LifetimeParameterIdentity, usize)],
    pub exact_toolchain_sources: &'a [(source_text::SourceId, [u8; 32])],
}

impl TypedTrees {
    /// Reconstructs the original callable operand from one retained argument
    /// tuple. Build capture and its identity must read the same actuals,
    /// including literal values kept beside their receiving carriers.
    pub fn specialization_source_operand(
        &self,
        receipt: &crate::source_state::MachineSpecialization,
    ) -> Result<crate::source_state::expression::StaticMachineArgument, &'static str> {
        use crate::source_state::data::TypeParameterKind;
        use crate::source_state::expression::{StaticMachineArgument, StaticSymbolApplication};
        use crate::source_state::static_applications::StaticMachineBindingValue;
        if !self
            .expression_table
            .static_machine_application_is_valid(receipt.binding_application)
        {
            return Err("source application lost its retained bindings");
        }
        let template = self
            .machine_by_symbol(receipt.template)
            .ok_or("source application lost its original declaration")?;
        let binding_declaration = self.specialization_binding_declaration(receipt)?;
        let binding_owner = self
            .machine_by_symbol(binding_declaration)
            .ok_or("source application lost its binding declaration")?;
        let parameters = self.machine_callable_parameters(binding_owner);
        // The enclosing tuple does not supply a child's additional own arguments.
        if self.machine_callable_parameters(template).len() != parameters.len()
            || (binding_declaration != receipt.template && !template.lifetime_parameters.is_empty())
        {
            return Err(
                "source callable still needs its remaining own static or lifetime arguments",
            );
        }
        let bindings = self.static_machine_application_bindings(receipt.binding_application);
        let authored = self.static_machine_application_arguments(receipt.binding_application);
        if parameters.len() != bindings.len() || parameters.len() != authored.len() {
            return Err("source application has an incomplete argument tuple");
        }
        let mut arguments = Vec::with_capacity(parameters.len());
        for (parameter, authored) in parameters.iter().zip(authored) {
            let mut selected = bindings
                .iter()
                .filter(|binding| binding.parameter == parameter.symbol);
            let (Some(binding), None) = (selected.next(), selected.next()) else {
                return Err("source application has no unique parameter binding");
            };
            if !matches!(
                (&parameter.kind, &binding.value),
                (TypeParameterKind::Type, StaticMachineBindingValue::Type(_))
                    | (
                        TypeParameterKind::Const { .. } | TypeParameterKind::Value { .. },
                        StaticMachineBindingValue::Const(_)
                    )
                    | (
                        TypeParameterKind::Machine { .. },
                        StaticMachineBindingValue::Machine(_)
                    )
                    | (
                        TypeParameterKind::Implementation,
                        StaticMachineBindingValue::Conformance(_)
                    )
            ) {
                return Err("source application binding disagrees with its parameter kind");
            }
            arguments.push(match &binding.value {
                StaticMachineBindingValue::Type(reference) => {
                    self.static_operand_from_type_reference(*reference)?
                }
                // The current source producer retains a literal beside its
                // receiving carrier. A nonliteral const binding instead
                // retains the complete const type-reference operand.
                StaticMachineBindingValue::Const(_) if authored.const_literal.is_some() => {
                    authored.clone()
                }
                StaticMachineBindingValue::Const(reference) => {
                    self.static_operand_from_type_reference(*reference)?
                }
                StaticMachineBindingValue::Machine(argument)
                | StaticMachineBindingValue::Conformance(argument) => argument.clone(),
                StaticMachineBindingValue::Proof(_) => {
                    return Err("logical evidence is not a static source application key");
                }
                StaticMachineBindingValue::RuntimeValue { .. } => {
                    return Err("a runtime value is not a static source application key");
                }
            });
        }
        let bindings = self.static_application_lifetimes_for_declaration(
            receipt.binding_application,
            binding_declaration,
        )?;
        if bindings.len() != binding_owner.lifetime_parameters.len() {
            return Err("source application has an incomplete lifetime tuple");
        }
        let lifetimes = binding_owner
            .lifetime_parameters
            .iter()
            .map(|parameter| {
                let mut selected = bindings
                    .iter()
                    .filter(|binding| &binding.parameter == parameter);
                let (Some(binding), None) = (selected.next(), selected.next()) else {
                    return Err("source application has no unique lifetime binding");
                };
                Ok(binding.argument.clone())
            })
            .collect::<Result<Vec<_>, &'static str>>()?;
        Ok(StaticMachineArgument {
            symbol: receipt.template,
            application: Some(Box::new(StaticSymbolApplication {
                member: Default::default(),
                lifetime_arguments: lifetimes.into_boxed_slice(),
                arguments: arguments.into_boxed_slice(),
            })),
            ..Default::default()
        })
    }

    /// Identifies the source application, independent of generated names or
    /// allocation order, through ordinary static-operand normalization.
    pub fn specialization_source_identity(
        &self,
        receipt: &crate::source_state::MachineSpecialization,
    ) -> Result<String, &'static str> {
        let operand = self.specialization_source_operand(receipt)?;
        let source = self.static_machine_application(receipt.binding_application);
        self.static_operand_identity(StaticOperandIdentityRequest {
            operand: IndexIdentityArgument::StaticArgument(&operand),
            lexical_owner: source.lexical_owner,
            substitutions: &[],
        })
        .and_then(|identity| self.type_identity_text(identity))
        .ok_or("source application lost its static operand or lifetime identity")
    }

    pub fn declared_static_operand_identity(
        &self,
        request: DeclaredStaticOperandIdentityRequest<'_>,
    ) -> Option<NormalizedTypeIdentity> {
        self.declared_static_operand_identity_with_records(request, None)
    }

    pub fn declared_static_operand_identity_with_records(
        &self,
        request: DeclaredStaticOperandIdentityRequest<'_>,
        operation_records: Option<&super::OperationRecordTable>,
    ) -> Option<NormalizedTypeIdentity> {
        let invalid = Cell::new(false);
        let identity = substitution::index_argument(
            self,
            request.operand,
            &TypeIdentityContext {
                operation_records,
                application_owner: request.lexical_owner,
                application_argument_owner: request.lexical_owner,
                binders: request.binders,
                lifetime_binders: request.lifetime_binders,
                exact_toolchain_sources: request.exact_toolchain_sources,
                qualification: super::TypeIdentityQualification::PackageQualified,
                invalid_application: Some(&invalid),
                encountered_elided_regions: Some(&invalid),
                invalid_index_argument: Some(&invalid),
                ..Default::default()
            },
        );
        (!invalid.get()).then(|| program_intern_type_identity(self, identity))
    }

    pub fn static_operand_identity(
        &self,
        request: StaticOperandIdentityRequest<'_>,
    ) -> Option<NormalizedTypeIdentity> {
        self.static_operand_identity_with_semantics(request, SubstitutionSemantics::Transitive)
    }

    #[cfg(test)]
    pub fn static_operand_identity_with_simultaneous_substitutions(
        &self,
        request: StaticOperandIdentityRequest<'_>,
    ) -> Option<NormalizedTypeIdentity> {
        self.static_operand_identity_with_semantics(request, SubstitutionSemantics::Simultaneous)
    }

    fn static_operand_identity_with_semantics(
        &self,
        request: StaticOperandIdentityRequest<'_>,
        substitution_semantics: SubstitutionSemantics,
    ) -> Option<NormalizedTypeIdentity> {
        let invalid = Cell::new(false);
        let identity = substitution::index_argument(
            self,
            request.operand,
            &TypeIdentityContext {
                application_owner: request.lexical_owner,
                substitutions: request.substitutions,
                substitution_semantics,
                invalid_application: Some(&invalid),
                encountered_elided_regions: Some(&invalid),
                invalid_index_argument: Some(&invalid),
                ..TypeIdentityContext::default()
            },
        );
        (!invalid.get()).then(|| program_intern_type_identity(self, identity))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::source_state::{
        expression::ExpressionNode, name::Identifier, types::TypeReferenceNode,
    };
    use crate::source_symbols::SymbolTableBuilder;
    use numeric_literals::{IntegerLiteral, IntegerRadix};
    use symbols::{SymbolKind, SymbolNameRef};

    #[test]
    fn receiving_static_indices_do_not_resubstitute_sibling_bindings() {
        let mut symbols = SymbolTableBuilder::default();
        let owner = symbols.insert_root(SymbolKind::Machine, SymbolNameRef::Static("Owner"));
        let parameters = symbols
            .insert_children(
                owner,
                [
                    (SymbolKind::TypeParameter, SymbolNameRef::Static("N")),
                    (SymbolKind::TypeParameter, SymbolNameRef::Static("M")),
                ],
            )
            .handles()
            .collect::<Vec<_>>();
        let mut program = TypedTrees {
            symbols: symbols.finish(),
            ..TypedTrees::default()
        };
        let references = parameters
            .iter()
            .map(|symbol| {
                let name = Identifier::from(program.symbols.name(*symbol));
                program
                    .type_reference_table
                    .insert(TypeReferenceNode::Named {
                        symbol: *symbol,
                        name,
                    })
            })
            .collect::<Vec<_>>();
        let integer = program.expression_table.insert(ExpressionNode::Integer(
            IntegerLiteral::from_parts(false, IntegerRadix::Decimal, "7").unwrap(),
        ));
        let seven = program
            .type_reference_table
            .insert(TypeReferenceNode::ConstExpression(integer));
        let bindings = [(parameters[0], references[1]), (parameters[1], seven)];
        let request = StaticOperandIdentityRequest {
            operand: IndexIdentityArgument::TypeReference(references[0]),
            lexical_owner: owner,
            substitutions: &bindings,
        };
        let direct = |reference| {
            program.static_operand_identity(StaticOperandIdentityRequest {
                operand: IndexIdentityArgument::TypeReference(reference),
                substitutions: &[],
                ..request
            })
        };
        let receiving = program.static_operand_identity_with_simultaneous_substitutions(request);
        assert!(receiving.is_some());
        assert_eq!(receiving, direct(references[1]));
        assert_eq!(program.static_operand_identity(request), direct(seven));
        assert_ne!(receiving, direct(seven));
        let permutation = [
            (parameters[0], references[1]),
            (parameters[1], references[0]),
        ];
        let request = StaticOperandIdentityRequest {
            substitutions: &permutation,
            ..request
        };
        assert_eq!(
            program.static_operand_identity_with_simultaneous_substitutions(request),
            direct(references[1]),
        );
        assert!(program.static_operand_identity(request).is_none());
    }
}
