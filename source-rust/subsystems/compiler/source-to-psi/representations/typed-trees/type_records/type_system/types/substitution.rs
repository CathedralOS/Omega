use super::*;
use crate::source_state::expression::{ExpressionNode, ExpressionTable};

impl TypeReferenceTable {
    pub fn substitute_node(&mut self, handle: TypeReferenceHandle, node: TypeReferenceNode) {
        let same_region_slots = match (self.type_references.get(handle), &node) {
            (
                TypeReferenceNode::Generic {
                    lifetime_arguments: before,
                    ..
                },
                TypeReferenceNode::Generic {
                    lifetime_arguments: after,
                    ..
                },
            ) => before == after,
            (
                TypeReferenceNode::Reference {
                    lifetime: before, ..
                },
                TypeReferenceNode::Reference {
                    lifetime: after, ..
                },
            ) => before == after,
            _ => false,
        };
        let replaced = std::mem::replace(self.type_references.get_mut(handle), node);
        if !same_region_slots {
            *self.operand_lifetime_spans.get_mut(Handle::from_parts(
                handle.arena_index(),
                handle.generation(),
            )) = HandleSpan::empty();
        }
        let replaced_named = match replaced {
            TypeReferenceNode::Named { symbol, .. } => Some(symbol),
            _ => None,
        };
        if !matches!(
            self.type_reference(handle),
            TypeReferenceNode::FixedArray { .. }
        ) {
            *self.array_extent_arguments.get_mut(Handle::from_parts(
                handle.arena_index(),
                handle.generation(),
            )) = TypeReferenceHandle::invalid();
        }
        if !matches!(self.type_reference(handle), TypeReferenceNode::Named { .. }) {
            *self.integer_family_arguments.get_mut(Handle::from_parts(
                handle.arena_index(),
                handle.generation(),
            )) = super::IntegerFamilyOrigin::default();
        }
        self.renamed_row(handle, replaced_named);
    }

    pub fn substitute_from(
        &mut self,
        occurrence: TypeReferenceHandle,
        replacement: TypeReferenceHandle,
    ) -> Result<(), &'static str> {
        self.substitute_occurrence(occurrence, replacement, false)
    }

    pub fn substitute_applied_from(
        &mut self,
        occurrence: TypeReferenceHandle,
        replacement: TypeReferenceHandle,
    ) -> Result<(), &'static str> {
        self.substitute_occurrence(occurrence, replacement, true)
    }

    fn substitute_occurrence(
        &mut self,
        occurrence: TypeReferenceHandle,
        replacement: TypeReferenceHandle,
        complete_applied_view: bool,
    ) -> Result<(), &'static str> {
        self.constant_origins(occurrence)?;
        let origins = self.constant_origins(replacement)?.to_vec();
        if occurrence == replacement {
            return Ok(());
        }
        let argument = self.array_extent_argument(replacement);
        let family_origin = self.raw_integer_family_origin(replacement);
        let node = self.type_reference(replacement).clone();
        self.attach_constant_origins(occurrence, origins)?;
        let owner = self.operand_lifetime_owner(replacement);
        *self.operand_lifetime_owners.get_mut(Handle::from_parts(
            occurrence.arena_index(),
            occurrence.generation(),
        )) = owner;
        self.set_operand_origin(occurrence, self.operand_origin(replacement));
        let lifetimes = self.operand_lifetimes(replacement).to_vec();
        self.substitute_node(occurrence, node);
        *self.array_extent_arguments.get_mut(Handle::from_parts(
            occurrence.arena_index(),
            occurrence.generation(),
        )) = argument;
        *self.integer_family_arguments.get_mut(Handle::from_parts(
            occurrence.arena_index(),
            occurrence.generation(),
        )) = family_origin;
        self.retain_operand_lifetimes(occurrence, lifetimes)?;
        let applications = self
            .type_alias_applications(replacement)
            .cloned()
            .collect::<Vec<_>>();
        let mut previous = if complete_applied_view {
            self.type_alias_applications
                .iter()
                .filter_map(|(handle, application)| {
                    (application.instance == occurrence).then_some(handle)
                })
                .collect::<Vec<_>>()
        } else {
            Vec::new()
        }
        .into_iter();
        for application in applications {
            let application = crate::source_state::type_aliases::TypeAliasApplication {
                instance: occurrence,
                ..application
            };
            match previous.next() {
                Some(handle) => *self.type_alias_applications.get_mut(handle) = application,
                None => self.retain_type_alias_application(application),
            }
        }
        for handle in previous {
            self.type_alias_applications.free(handle);
        }
        self.alias_applications_by_instance.0.take();
        Ok(())
    }

    pub(crate) fn renamed_row(
        &mut self,
        handle: TypeReferenceHandle,
        replaced_named: Option<SymbolHandle>,
    ) {
        self.arithmetic_rows.0.take();
        if let Some(symbol) = replaced_named
            && self
                .named_rows
                .0
                .get()
                .is_some_and(|rows| rows.get(&symbol) == Some(&handle))
        {
            self.rescan_named_row(symbol);
        }
        if let Some(symbol) = self.type_references.get(handle).as_named_symbol() {
            self.note_named_row(symbol, handle);
        }
    }

    pub fn substitute_shared_children(
        &mut self,
        type_start: usize,
        parameter_symbol: SymbolHandle,
        replacement: TypeReferenceHandle,
    ) -> usize {
        let parents: Vec<TypeReferenceHandle> = self
            .references_from(type_start)
            .map(|(handle, _)| handle)
            .collect();
        let mut rewritten = 0;
        for parent in parents {
            match self.type_references.get(parent).clone() {
                TypeReferenceNode::Reference {
                    referee,
                    access,
                    lifetime,
                } if self.named_child_matches(referee, parameter_symbol) => {
                    self.substitute_node(
                        parent,
                        TypeReferenceNode::Reference {
                            referee: replacement,
                            access,
                            lifetime,
                        },
                    );
                    rewritten += 1;
                }
                TypeReferenceNode::Constrained {
                    base_type,
                    constraints,
                } if self.named_child_matches(base_type, parameter_symbol) => {
                    self.substitute_node(
                        parent,
                        TypeReferenceNode::Constrained {
                            base_type: replacement,
                            constraints,
                        },
                    );
                    rewritten += 1;
                }
                TypeReferenceNode::FixedArray {
                    element_type,
                    length,
                } if self.named_child_matches(element_type, parameter_symbol) => {
                    self.substitute_node(
                        parent,
                        TypeReferenceNode::FixedArray {
                            element_type: replacement,
                            length,
                        },
                    );
                    rewritten += 1;
                }
                TypeReferenceNode::Slice { element_type }
                    if self.named_child_matches(element_type, parameter_symbol) =>
                {
                    self.substitute_node(
                        parent,
                        TypeReferenceNode::Slice {
                            element_type: replacement,
                        },
                    );
                    rewritten += 1;
                }
                TypeReferenceNode::Generic { arguments, .. } => {
                    for (offset, child) in self
                        .type_reference_handles(arguments)
                        .to_vec()
                        .into_iter()
                        .enumerate()
                    {
                        if self.named_child_matches(child, parameter_symbol) {
                            self.set_type_reference_handle_at_offset(
                                arguments,
                                u32::try_from(offset).expect("generic argument offset"),
                                replacement,
                            );
                            rewritten += 1;
                        }
                    }
                }
                _ => {}
            }
        }
        rewritten
    }

    fn named_child_matches(&self, child: TypeReferenceHandle, symbol: SymbolHandle) -> bool {
        matches!(
            self.type_references.get(child),
            TypeReferenceNode::Named {
                symbol: named,
                ..
            } if *named == symbol
        )
    }

    pub fn instantiate(
        &mut self,
        handle: TypeReferenceHandle,
        substitutions: &[(SymbolHandle, TypeReferenceHandle)],
        expressions: &ExpressionTable,
    ) -> Result<TypeReferenceHandle, &'static str> {
        if !handle.is_valid() {
            return Ok(handle);
        }
        let rebuilt = match self.type_reference(handle).clone() {
            TypeReferenceNode::Named { symbol, .. } => {
                return Ok(substitutions
                    .iter()
                    .find(|(binder, _)| *binder == symbol)
                    .map_or(handle, |(_, argument)| *argument));
            }
            TypeReferenceNode::Reference {
                referee,
                access,
                lifetime,
            } => {
                let instantiated = self.instantiate(referee, substitutions, expressions)?;
                (instantiated != referee).then_some(TypeReferenceNode::Reference {
                    referee: instantiated,
                    access,
                    lifetime,
                })
            }
            TypeReferenceNode::Constrained {
                base_type,
                constraints,
            } => {
                // `run: Run<P, T> in Live<P, T>` applied at `<u8, Item>`
                // is `Run<u8, Item> in Live<u8, Item>`: a domain's
                // arguments are types of the same telescope as the
                // carrier, so they take the same substitution. The
                // authored span stays as written for the template;
                // whether the applied domain holds is not asked here.
                let instantiated = self.instantiate(base_type, substitutions, expressions)?;
                let mut applied = self.constraints(constraints).to_vec();
                let mut changed = false;
                for constraint in &mut applied {
                    let TypeConstraintNode::Domain(domain) = constraint else {
                        continue;
                    };
                    for argument in &mut domain.arguments {
                        let actual = self.instantiate(*argument, substitutions, expressions)?;
                        changed |= actual != *argument;
                        *argument = actual;
                    }
                }
                let constraints = if changed {
                    self.insert_constraints(applied)
                } else {
                    constraints
                };
                (changed || instantiated != base_type).then_some(TypeReferenceNode::Constrained {
                    base_type: instantiated,
                    constraints,
                })
            }
            TypeReferenceNode::FixedArray {
                element_type,
                length,
            } => {
                let instantiated_length = match &length {
                    FixedArrayLength::ConstParameter { symbol, .. } => {
                        match substitutions.iter().find(|(binder, _)| binder == symbol) {
                            Some((_, argument)) => {
                                self.substituted_extent(*argument, expressions)?
                            }
                            None => length.clone(),
                        }
                    }
                    _ => length.clone(),
                };
                let instantiated = self.instantiate(element_type, substitutions, expressions)?;
                (instantiated != element_type || instantiated_length != length).then_some(
                    TypeReferenceNode::FixedArray {
                        element_type: instantiated,
                        length: instantiated_length,
                    },
                )
            }
            TypeReferenceNode::Slice { element_type } => {
                let instantiated = self.instantiate(element_type, substitutions, expressions)?;
                (instantiated != element_type).then_some(TypeReferenceNode::Slice {
                    element_type: instantiated,
                })
            }
            TypeReferenceNode::Generic {
                base_symbol,
                base_name,
                lifetime_arguments,
                arguments,
            } => self
                .instantiate_arguments(arguments, substitutions, expressions)?
                .map(|arguments| TypeReferenceNode::Generic {
                    base_symbol,
                    base_name,
                    lifetime_arguments,
                    arguments,
                }),
            TypeReferenceNode::Callable { .. } => {
                return Err("a machine contract requires TypedTrees::instantiate_type_reference");
            }
            TypeReferenceNode::ConstExpression(_) | TypeReferenceNode::Unit => None,
        };
        let Some(node) = rebuilt else {
            return Ok(handle);
        };
        let owner = self.operand_lifetime_owner(handle);
        let lifetimes = self.operand_lifetimes(handle).to_vec();
        let origin = self.operand_origin(handle);
        let origins = self.constant_origins(handle)?.to_vec();
        let extent_argument = self.array_extent_argument(handle);
        let rebuilt = self.insert(node);
        if extent_argument.is_valid() {
            self.retain_array_extent_argument(rebuilt, extent_argument)?;
        }
        self.retain_operand_lifetime_owner(rebuilt, owner)?;
        self.retain_operand_lifetimes(rebuilt, lifetimes)?;
        self.set_operand_origin(rebuilt, origin);
        self.attach_constant_origins(rebuilt, origins)?;
        Ok(rebuilt)
    }

    fn substituted_extent(
        &self,
        argument: TypeReferenceHandle,
        expressions: &ExpressionTable,
    ) -> Result<FixedArrayLength, &'static str> {
        let node = self.type_reference(argument);
        if let Some(literal) = node.integer_literal(expressions) {
            return literal
                .value_u64()
                .and_then(|value| usize::try_from(value).ok())
                .map(FixedArrayLength::Literal)
                .ok_or("an applied array length is not a closed nonnegative integer");
        }
        match node {
            TypeReferenceNode::Named { symbol, name } if symbol.is_valid() => {
                Ok(FixedArrayLength::ConstParameter {
                    symbol: *symbol,
                    name: name.clone(),
                })
            }
            // An unevaluated argument keeps its handle so settlement can update the extent.
            TypeReferenceNode::ConstExpression(expression)
                if !matches!(
                    expressions.expression(*expression),
                    ExpressionNode::Boolean(_)
                ) =>
            {
                Ok(FixedArrayLength::Expression(argument))
            }
            _ => Err("an applied array length is not a closed nonnegative integer"),
        }
    }

    fn instantiate_arguments(
        &mut self,
        arguments: HandleSpan<TypeReferenceHandle>,
        substitutions: &[(SymbolHandle, TypeReferenceHandle)],
        expressions: &ExpressionTable,
    ) -> Result<Option<HandleSpan<TypeReferenceHandle>>, &'static str> {
        let original = self.type_reference_handles(arguments).to_vec();
        let mut instantiated = Vec::with_capacity(original.len());
        for argument in &original {
            instantiated.push(self.instantiate(*argument, substitutions, expressions)?);
        }
        Ok((instantiated != original).then(|| self.insert_type_reference_handles(instantiated)))
    }
}
