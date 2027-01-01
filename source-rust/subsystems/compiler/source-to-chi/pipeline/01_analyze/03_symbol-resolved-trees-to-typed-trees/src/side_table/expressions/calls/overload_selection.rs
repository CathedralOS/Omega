// Trait method lookup and direct-call overload selection for Stage 03 call expressions.

use super::*;

impl<'input> SideTableTyper<'input> {
    pub(super) fn lookup_trait_method_for_call(
        &mut self,
        trait_sym: u32,
        callee_name: &str,
        argument_handles: &[ExpressionHandle],
        receiver_type_arguments: &[TypeId],
    ) -> Option<(
        typed_trees::side_table::TraitMethodId,
        TypeId,
        syntax_trees::item::StateSignatureHandle,
        u32,
    )> {
        let candidates: Vec<(
            typed_trees::side_table::TraitMethodId,
            TypeId,
            syntax_trees::item::StateSignatureHandle,
            u32,
        )> = self
            .find_trait_schema(trait_sym)?
            .methods
            .iter()
            .filter(|method| method.name.as_ref() == callee_name)
            .map(|method| {
                (
                    method.id,
                    method.signature_type,
                    method.signature_handle,
                    method.method_generic_owner,
                )
            })
            .collect();
        if candidates.len() <= 1 {
            return candidates.into_iter().next();
        }
        let same_arity: Vec<_> = candidates
            .into_iter()
            .filter(|&(_, sig, _, _)| {
                self.typed.type_pool.row(sig).is_some_and(|row| {
                    row.kind == TypeKind::Machine
                        && row.data_second as usize == argument_handles.len()
                })
            })
            .collect();
        if same_arity.len() <= 1 {
            return same_arity.into_iter().next();
        }
        let argument_types: Vec<Option<TypeId>> = argument_handles
            .iter()
            .map(|&arg| self.type_expression(arg, None))
            .collect();
        let bindings = if !receiver_type_arguments.is_empty() {
            let raw_args: Vec<u32> = receiver_type_arguments.iter().map(|ty| ty.raw()).collect();
            generic_bindings_for_owner(&self.generic_params, trait_sym, &raw_args)
        } else {
            Vec::new()
        };
        let mut compatible = Vec::new();
        for cand in same_arity {
            let sig = if bindings.is_empty() {
                cand.1
            } else {
                substitute_type(&mut self.typed.type_pool, cand.1, &bindings)
            };
            let Some(row) = self.typed.type_pool.row(sig) else {
                continue;
            };
            let parameters = self
                .typed
                .type_pool
                .arguments_slice(row.data_first, row.data_second)
                .to_vec();
            let matches = parameters
                .iter()
                .zip(argument_types.iter())
                .all(|(&p_raw, &a_opt)| {
                    let Some(formal) = TypeId::new(p_raw) else {
                        return false;
                    };
                    let Some(actual) = a_opt else {
                        return false;
                    };
                    if self.typed.type_pool.row(formal).is_some_and(|r| {
                        r.kind == TypeKind::GenericParam
                            && (r.data_first == cand.3
                                || self
                                    .generic_params
                                    .is_owner_param_symbol(cand.3, r.data_first))
                    }) {
                        return true;
                    }
                    self.overload_argument_compatible(formal, actual, 0)
                });
            if matches {
                compatible.push(cand);
            }
        }
        if compatible.len() > 1 {
            let concrete: Vec<_> = compatible
                .iter()
                .copied()
                .filter(|&(_, _, sig_handle, _)| {
                    self.ast
                        .items
                        .state_signature(sig_handle)
                        .type_parameters
                        .is_empty()
                })
                .collect();
            if concrete.len() == 1 {
                return Some(concrete[0]);
            }
        }
        compatible.into_iter().next()
    }

    pub(in crate::side_table) fn overload_argument_compatible(
        &self,
        formal: TypeId,
        actual: TypeId,
        depth: u8,
    ) -> bool {
        if depth > 8 {
            return false;
        }
        if formal == actual
            || self.is_generic_parameter_type(formal)
            || self.typed.type_pool.types_compatible(formal, actual)
            || self.same_atomic_carrier(formal, actual)
        {
            return true;
        }
        if actual == TypeId::STR
            && (self.is_shared_u8_slice(formal)
                || self.typed.type_pool.row(formal).is_some_and(|row| {
                    row.kind == TypeKind::Array && TypeId::new(row.data_first) == Some(TypeId::U8)
                }))
        {
            return true;
        }
        let (Some(formal_row), Some(actual_row)) = (
            self.typed.type_pool.row(formal),
            self.typed.type_pool.row(actual),
        ) else {
            return false;
        };
        match (formal_row.kind, actual_row.kind) {
            (TypeKind::Reference, TypeKind::Reference) => {
                let access_ok = formal_row.data_second == actual_row.data_second
                    || (formal_row.data_second == REFERENCE_ACCESS_SHARED
                        && actual_row.data_second == REFERENCE_ACCESS_MUTABLE);
                access_ok
                    && TypeId::new(formal_row.data_first).is_some_and(|fi| {
                        TypeId::new(actual_row.data_first)
                            .is_some_and(|ai| self.overload_argument_compatible(fi, ai, depth + 1))
                    })
            }
            (TypeKind::Slice, TypeKind::Slice | TypeKind::Array) => {
                let empty_untyped = actual_row.kind == TypeKind::Array
                    && self.typed.type_pool.array_extent(actual) == FixedArrayExtent::Literal(0)
                    && TypeId::new(actual_row.data_first) == Some(TypeId::UNIT);
                empty_untyped
                    || TypeId::new(formal_row.data_first).is_some_and(|fe| {
                        TypeId::new(actual_row.data_first)
                            .is_some_and(|ae| self.overload_argument_compatible(fe, ae, depth + 1))
                    })
            }
            (TypeKind::Array, TypeKind::Array) => {
                TypeId::new(formal_row.data_first).is_some_and(|fe| {
                    TypeId::new(actual_row.data_first)
                        .is_some_and(|ae| self.overload_argument_compatible(fe, ae, depth + 1))
                })
            }
            (
                TypeKind::Data | TypeKind::GenericInstance,
                TypeKind::Data | TypeKind::GenericInstance,
            ) => formal_row.data_first == actual_row.data_first,
            _ => false,
        }
    }

    // Both lift and define may return ordinary observations or a class
    // whose declared carrier is exactly the operation's result.
    pub(super) fn quotient_operation_result(
        &self,
        result: TypeId,
        expected: Option<TypeId>,
    ) -> TypeId {
        if let Some(class) = expected
            && let Some(row) = self.typed.type_pool.row(class)
            && row.kind == TypeKind::Data
            && let Some(Item::Data(data)) =
                SymbolId::new(row.data_first).and_then(|sym| self.root_declaration(sym))
            && let Some(carrier) = data.quotient.as_ref().map(|quotient| quotient.carrier)
            && let Some(slot) = self.dense_index.type_reference_slot(carrier)
            && self.read_type_reference_type(slot) == Some(result)
        {
            return class;
        }
        result
    }

    pub(super) fn overloads_for_arity(
        &self,
        group: SymbolId,
        arity: usize,
    ) -> impl Iterator<Item = (SymbolId, &[u32])> {
        let pool = &self.typed.type_pool;
        self.resolved
            .machine_overloads
            .iter()
            .filter(move |entry| entry.group == group)
            .filter_map(move |entry| {
                let symbol = entry.machine_symbol;
                let row = pool.row(self.symbol_type(symbol)?)?;
                if row.kind != TypeKind::Machine || row.data_second as usize != arity {
                    return None;
                }
                Some((
                    symbol,
                    pool.arguments_slice(row.data_first, row.data_second),
                ))
            })
    }

    pub(super) fn overload_parameters_match(
        &self,
        parameters: &[u32],
        arguments: &[OverloadArgument],
    ) -> bool {
        parameters.iter().zip(arguments).all(|(&raw, &argument)| {
            let Some(formal) = TypeId::new(raw) else {
                return false;
            };
            match argument {
                OverloadArgument::Truth => {
                    self.is_boolean_carrier(formal) || self.is_generic_parameter_type(formal)
                }
                OverloadArgument::ClassifiedTruth(modality) => {
                    self.typed
                        .type_pool
                        .classified_scalar_parts(formal)
                        .is_some_and(|(carrier, formal_mod)| {
                            formal_mod == modality && self.is_boolean_carrier(carrier)
                        })
                        || self.is_generic_parameter_type(formal)
                }
                OverloadArgument::Fixed(actual) => {
                    self.overload_argument_compatible(formal, actual, 0)
                }
            }
        })
    }

    pub(super) fn overload_result_domain(&self, symbol: SymbolId) -> Option<SymbolId> {
        // A call inside a declaration can precede signature registration.
        let machine = self
            .registered_machine(symbol)
            .map(|entry| entry.declaration)
            .or_else(|| self.find_machine_for_symbol(symbol))?;
        let &entry = self.ast.items.state_handles(machine.states).first()?;
        self.binding_domain(self.ast.items.state(entry).return_type)
    }

    pub(super) fn expected_result_domain(&self, destination: Destination) -> Option<SymbolId> {
        match destination {
            Destination::Result => self.binding_domain(self.state_return_type_ref),
            Destination::Local(reference) => self.binding_domain(reference),
            Destination::RemovedDomain(domain) => Some(domain),
            Destination::Value
            | Destination::ArrayElement
            | Destination::Field { .. }
            | Destination::Assignment
            | Destination::Argument
            | Destination::Pattern
            | Destination::RecordPattern
            | Destination::Arm(_)
            | Destination::DomainMembership => None,
        }
    }

    pub(super) fn select_direct_call(
        &mut self,
        target: SymbolId,
        argument_handles: &[ExpressionHandle],
        destination: Destination,
        span: SourceSpan,
    ) -> Option<SymbolId> {
        let Some(entry) = self.resolved.machine_overload(target) else {
            return Some(target);
        };
        let arity = argument_handles.len();
        {
            let mut candidates = self.overloads_for_arity(entry.group, arity);
            let Some((first, _)) = candidates.next() else {
                // Keep the resolved target for the ordinary arity diagnostic.
                return Some(target);
            };
            if candidates.next().is_none() {
                return Some(first);
            }
        }

        // Type each argument once. Fresh truth values take their width from the winner.
        let arguments: Vec<_> = argument_handles
            .iter()
            .map(|&handle| self.type_argument(handle, ArgumentUse::OverloadCandidate))
            .collect::<Option<_>>()?;
        let contextual = arguments
            .iter()
            .any(|argument| matches!(argument, OverloadArgument::Truth));
        let (first, second) = {
            let mut compatible = self
                .overloads_for_arity(entry.group, arity)
                .filter(|(_, parameters)| self.overload_parameters_match(parameters, &arguments))
                .map(|(symbol, _)| symbol)
                .peekable();
            if compatible.peek().is_none() && !contextual {
                // Let ordinary argument checking report the mismatched parameter.
                return Some(target);
            }

            // No domain expectation selects the empty key, even for fixed arguments.
            let required_domain = self.expected_result_domain(destination);
            let mut exact =
                compatible.filter(|&symbol| self.overload_result_domain(symbol) == required_domain);
            (exact.next(), exact.next())
        };
        let message = match (first, second) {
            (None, _) if contextual => "no matching overload accepts this truth argument",
            (None, _) => "no matching overload has the expected result domain",
            (Some(_), Some(_)) if contextual => {
                "ambiguous call: multiple overloads accept this truth argument"
            }
            (Some(selected), _) => return Some(selected),
        };
        self.record_diagnostic(
            TypeRefusalKind::UnresolvedSymbol,
            span,
            None,
            None,
            message.to_owned(),
        );
        None
    }
}
