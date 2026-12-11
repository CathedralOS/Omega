//! A qualification's exact core Content application. Its owner and algebra
//! are source declarations; neither field spelling nor a report fingerprint
//! identifies which application the machine implements.
use crate::read::refuse_at;

mod body;
mod naturals;

use crate::Unserved;
use crate::read::Program;
use crate::source_state::domain::DomainDefinition;
use crate::source_state::machine::{Machine, SatisfiedDeclaration};
use crate::source_state::types::TypeReferenceNode;
use language_core::core_vocabulary::CoreVocabulary;
use semantic_vocabulary::{
    ContentAlgebra, ContentAlgebraKind, ContentProjectionExpression, MachineId,
};
use terminal_check_tables::Checked;

#[derive(Clone)]
pub(crate) struct Definition {
    pub algebra: ContentAlgebra,
    pub expression: ContentProjectionExpression,
}

struct Header {
    algebra: ContentAlgebra,
    result: crate::source_state::types::TypeReferenceHandle,
}

impl Program<'_> {
    /// Check the source header before its ordinary mathematical or executable
    /// judgment. The projection body still owes that separate judgment.
    pub(in crate::read) fn projection_subject(
        &self,
        id: MachineId,
        machine: &Machine,
    ) -> Checked<bool> {
        let typed = self.typed;
        if !typed
            .machine_trait_conformances(machine)
            .iter()
            .any(|edge| {
                typed.core_vocabulary(edge.symbol) == Some(CoreVocabulary::Content)
                    && edge
                        .requirement
                        .as_ref()
                        .is_some_and(|name| name.as_str() == "project")
            })
        {
            return Ok(false);
        }
        let domain = typed
            .domain_definition(machine.attached_domain_symbol)
            .filter(|domain| domain.content_projections.contains(&machine.symbol))
            .ok_or_else(|| {
                crate::publication::identity(
                    id,
                    "core Content projection lost its declaring domain's publication",
                )
            })?;
        self.projection_header(id, domain, machine.symbol)
            .map(|_| true)
    }

    pub(in crate::read) fn contract_projection(
        &self,
        id: MachineId,
        symbol: symbols::SymbolHandle,
        expected: &str,
    ) -> Checked<(crate::body::DomainInstance, ContentAlgebra)> {
        let typed = self.typed;
        let invalid = |rule| {
            crate::reject(
                id,
                crate::SourceOrigin::of(
                    typed
                        .symbols
                        .symbol_provenance_source_span(symbol)
                        .unwrap_or_default(),
                ),
                rule,
            )
        };
        let symbol = self
            .entered_machine(symbol)
            .ok_or_else(|| invalid("content term does not call an owner projection"))?;
        let machine = typed.machine_by_symbol(symbol).ok_or_else(|| {
            crate::publication::identity(id, "content projection machine lost its declaration")
        })?;
        let domain = typed
            .domain_definition(machine.attached_domain_symbol)
            .filter(|domain| domain.content_projections.as_slice() == [symbol])
            .ok_or_else(|| {
                invalid("content term must select its qualification's unique owner projection")
            })?;
        let selected = self.projection_header(id, domain, symbol)?;
        let actual = crate::source_state::reflection::construction::schema_type_identity(
            typed,
            selected.result,
            symbol,
        )
        .map_err(|_| {
            crate::publication::identity(id, "content term lost its complete algebra application")
        })?;
        if actual != expected {
            return Err(invalid(
                "content equation mixes distinct algebra applications",
            ));
        }
        Ok((
            crate::body::DomainInstance {
                declaration: domain.symbol,
                identity: domain.semantic_id,
            },
            selected.algebra,
        ))
    }

    pub(in crate::read) fn content_algebra_kind(
        &self,
        symbol: symbols::SymbolHandle,
    ) -> Option<ContentAlgebraKind> {
        match self.typed.core_vocabulary(symbol)? {
            CoreVocabulary::IntervalSet => Some(ContentAlgebraKind::IntervalSet),
            CoreVocabulary::CountedQuantity => Some(ContentAlgebraKind::CountedQuantity),
            _ => None,
        }
    }

    fn projection_header(
        &self,
        id: MachineId,
        domain: &DomainDefinition,
        symbol: symbols::SymbolHandle,
    ) -> Checked<Header> {
        let typed = self.typed;
        let missing = |what| refuse_at(id, Unserved::Declaration(what));
        let invalid = |rule| {
            crate::reject(
                id,
                crate::SourceOrigin::of(
                    typed
                        .symbols
                        .symbol_provenance_source_span(symbol)
                        .unwrap_or_default(),
                ),
                rule,
            )
        };
        let read = (|| {
            let (machine, state) = self.declaration(id, symbol)?;
            self.served(id, symbol)?;
            if machine.attached_domain_symbol != domain.symbol {
                return Err(crate::publication::identity(
                    id,
                    "content projection lost its declaring qualification",
                ));
            }
            if !typed
                .symbols
                .same_symbol_source_package(symbol, domain.symbol)
            {
                return Err(invalid(
                    "only the qualification's owning package may publish a core Content projection",
                ));
            }
            if !domain.type_parameters.is_empty() || !domain.index_arguments.is_empty() {
                return Err(missing(
                    "content projection without its closed declaring qualification",
                ));
            }
            let conformances = typed.machine_trait_conformances(machine);
            let edge = match conformances.as_array() {
                Some([edge]) => edge,
                None if conformances.is_empty() => {
                    return Err(crate::publication::identity(
                        id,
                        "content projection lost its trait conformance",
                    ));
                }
                None => {
                    return Err(missing(
                        "content projection with additional conformance obligations",
                    ));
                }
            };
            let Some(SatisfiedDeclaration::Trait {
                definition,
                requirement,
            }) = crate::source_state::machine::resolve_satisfied_declaration(typed, machine, edge)
            else {
                return Err(crate::publication::identity(
                    id,
                    "content projection lost its selected trait requirement",
                ));
            };
            if edge.requirement_symbol != requirement.symbol {
                return Err(crate::publication::identity(
                    id,
                    "content projection requirement symbol disagrees with resolved requirement",
                ));
            }
            if typed.core_vocabulary(definition.symbol) != Some(CoreVocabulary::Content)
                || requirement.name.as_str() != "project"
                || edge.alias.is_some()
                || edge.via_expression.is_valid()
                || edge.external_binding.is_some()
                || !edge.trait_lifetime_arguments.is_empty()
            {
                return Err(invalid(
                    "content projection must directly implement the core Content::project requirement",
                ));
            }
            let applied =
                crate::source_state::trait_definition::AppliedTraitScope::from_machine_conformance(
                    typed, machine, edge,
                )
                .ok_or_else(|| {
                    crate::publication::identity(
                        id,
                        "content projection lost its complete trait application",
                    )
                })?;
            let [(_, owner), (_, algebra)] = applied.substitutions.as_slice() else {
                return Err(crate::publication::identity(
                    id,
                    "content projection needs its owner and algebra applications",
                ));
            };
            let exact = |reference, declaration| {
                crate::source_state::reflection::construction::schema_type_identity(
                    typed,
                    reference,
                    declaration,
                )
                .map_err(|_| {
                    crate::publication::identity(
                        id,
                        "content projection without an exact closed type identity",
                    )
                })
            };
            let Some([subject]) = typed.state_parameters(state).as_array() else {
                return Err(invalid("content projection without exactly one subject"));
            };
            let TypeReferenceNode::Reference {
                referee,
                access: language_core::ReferenceAccess::Shared,
                ..
            } = typed
                .type_reference_table
                .type_reference(subject.type_reference)
            else {
                return Err(invalid(
                    "content projection subject must be a shared borrow of its owner",
                ));
            };
            let owner_identity = exact(*owner, symbol)?;
            // A domain declared directly on a record names the declaration.
            // A projector over that record supplies its own lifetime binders.
            // Its subject and Content application must still name the same
            // complete type, including those lifetimes.
            let carrier = match (
                typed
                    .type_reference_table
                    .type_reference(domain.target_type),
                typed.type_reference_table.type_reference(*owner),
            ) {
                (
                    TypeReferenceNode::Named {
                        symbol: declared, ..
                    },
                    TypeReferenceNode::Generic {
                        base_symbol,
                        arguments,
                        lifetime_arguments,
                        ..
                    },
                ) if declared == base_symbol
                    && arguments.is_empty()
                    && !lifetime_arguments.is_empty() =>
                {
                    typed
                        .unique_data_definition_by_symbol(*declared)
                        .is_some_and(|data| {
                            data.type_parameters.is_empty()
                                && data.lifetime_parameters.len() == lifetime_arguments.len()
                                && machine.lifetime_parameters.len() == lifetime_arguments.len()
                                && lifetime_arguments
                                    .iter()
                                    .enumerate()
                                    .all(|(index, argument)| {
                                        machine
                                            .lifetime_parameters
                                            .iter()
                                            .any(|binder| binder.as_str() == argument.as_str())
                                            && !lifetime_arguments[..index].contains(argument)
                                    })
                        })
                }
                _ => {
                    machine.lifetime_parameters.is_empty()
                        && owner_identity == exact(domain.target_type, domain.symbol)?
                }
            };
            if subject.is_const
                || subject.is_mutable
                || subject.relevance.is_erased()
                || exact(*referee, symbol)? != owner_identity
                || !carrier
                || exact(*algebra, symbol)? != exact(state.return_type, symbol)?
            {
                return Err(invalid(
                    "content projection signature must match its declaring carrier and selected algebra",
                ));
            }
            let TypeReferenceNode::Generic {
                base_symbol,
                arguments,
                lifetime_arguments,
                ..
            } = typed.type_reference_table.type_reference(*algebra)
            else {
                return Err(invalid(
                    "core Content requires IntervalSet<Space> or CountedQuantity<Unit>",
                ));
            };
            let [parameter] = typed
                .type_reference_table
                .type_reference_handles(*arguments)
            else {
                return Err(crate::publication::identity(
                    id,
                    "content algebra without exactly one coordinate space or unit",
                ));
            };
            if !lifetime_arguments.is_empty() {
                return Err(invalid("content algebra with region arguments"));
            }
            let kind = self.content_algebra_kind(*base_symbol).ok_or_else(|| {
                invalid("core Content requires IntervalSet<Space> or CountedQuantity<Unit>")
            })?;
            Ok(Header {
                algebra: ContentAlgebra {
                    kind,
                    parameter: exact(*parameter, symbol)?,
                },
                result: *algebra,
            })
        })();
        read.map_err(|failure| self.read_failure_at(failure, symbol, "the core Content projection"))
    }
    /// Normalize a concrete publication against its own applied result and
    /// subject. A stored membership may expose only a fully read publication.
    pub(in crate::read) fn form_content_projection(
        &mut self,
        id: MachineId,
        domain: &DomainDefinition,
        carrier: crate::body::ValueType,
    ) -> Checked<Option<Definition>> {
        let symbol = match domain.content_projections.as_slice() {
            [] => return Ok(None),
            [symbol] => *symbol,
            _ => {
                return Err(crate::reject(
                    id,
                    crate::SourceOrigin::of(
                        self.typed
                            .symbols
                            .symbol_provenance_source_span(domain.symbol)
                            .unwrap_or_default(),
                    ),
                    "several core Content publications for one exact qualification",
                ));
            }
        };
        let header = self.projection_header(id, domain, symbol)?;
        let formed = self
            .closed_projection_body(id, symbol, header, carrier)
            .map_err(|failure| {
                self.read_failure_at(failure, symbol, "the core Content projection")
            })?;
        self.admitted_declarations.include(symbol);
        Ok(Some(formed))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::source_state::TypedTrees;
    use crate::source_symbols::SymbolTableBuilder;
    use symbols::{SymbolKind, SymbolNameRef};
    use terminal_check_tables::RefusalReason;

    #[test]
    fn contract_projection_classifies_non_owner_violations_and_missing_machine_identity() {
        let mut symbols = SymbolTableBuilder::default();
        let root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let children = symbols.insert_children(
            root,
            [
                (SymbolKind::Data, SymbolNameRef::Static("NotMachine")),
                (SymbolKind::Machine, SymbolNameRef::Static("plain_machine")),
                (SymbolKind::Machine, SymbolNameRef::Static("orphan_machine")),
            ],
        );
        let mut handles = children.handles();
        let data_symbol = handles.next().unwrap();
        let plain_machine = handles.next().unwrap();
        let orphan_machine = handles.next().unwrap();

        let mut typed = TypedTrees {
            symbols: symbols.finish(),
            ..Default::default()
        };
        typed.push_machine(Machine {
            symbol: plain_machine,
            name: "plain_machine".into(),
            ..Default::default()
        });
        let program = Program::new(&typed, false);
        let id = MachineId::new(1).unwrap();

        // Calling a non-machine symbol in a content equation is a user violation.
        let non_machine = program
            .contract_projection(id, data_symbol, "IntervalSet<Nat>")
            .unwrap_err();
        assert_eq!(non_machine.reason, RefusalReason::Violation);
        assert_eq!(
            non_machine.detail,
            "content term does not call an owner projection"
        );

        // Calling an ordinary machine that is not a qualification's owner projection is a violation.
        let not_owner = program
            .contract_projection(id, plain_machine, "IntervalSet<Nat>")
            .unwrap_err();
        assert_eq!(not_owner.reason, RefusalReason::Violation);
        assert_eq!(
            not_owner.detail,
            "content term must select its qualification's unique owner projection"
        );

        // A resolved machine symbol missing its Machine table row is a Stage 04 handoff fault.
        let orphan = program
            .contract_projection(id, orphan_machine, "IntervalSet<Nat>")
            .unwrap_err();
        assert_eq!(orphan.reason, RefusalReason::ForeignIdentity);
    }

    #[test]
    fn projection_header_classifies_open_domain_extra_conformances_and_missing_conformance() {
        use crate::source_state::data::{TypeParameter, TypeParameterKind};
        use crate::source_state::machine::{Machine, TraitConformance};
        use crate::source_state::name::Identifier;
        use crate::source_state::state::State;
        use terminal_check_tables::RefusalReason::{ForeignIdentity, Unsupported};

        let mut symbols = SymbolTableBuilder::default();
        let root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let children = symbols.insert_children(
            root,
            [
                (SymbolKind::Domain, SymbolNameRef::Static("OpenDomain")),
                (SymbolKind::Domain, SymbolNameRef::Static("ClosedDomain")),
                (SymbolKind::Machine, SymbolNameRef::Static("open_proj")),
                (SymbolKind::Machine, SymbolNameRef::Static("no_edge_proj")),
                (SymbolKind::Machine, SymbolNameRef::Static("two_edge_proj")),
                (SymbolKind::State, SymbolNameRef::Static("entry")),
                (SymbolKind::Trait, SymbolNameRef::Static("Content")),
                (SymbolKind::Trait, SymbolNameRef::Static("Other")),
            ],
        );
        let mut handles = children.handles();
        let open_domain_sym = handles.next().unwrap();
        let closed_domain_sym = handles.next().unwrap();
        let open_proj_sym = handles.next().unwrap();
        let no_edge_proj_sym = handles.next().unwrap();
        let two_edge_proj_sym = handles.next().unwrap();
        let entry_sym = handles.next().unwrap();
        let content_trait_sym = handles.next().unwrap();
        let other_trait_sym = handles.next().unwrap();

        let mut typed = TypedTrees {
            symbols: symbols.finish(),
            ..Default::default()
        };
        let open_params = typed.data_type_parameters.insert_many([TypeParameter {
            symbol: open_domain_sym,
            name: Identifier::generated("T"),
            kind: TypeParameterKind::Type,
            ..Default::default()
        }]);
        let open_domain = DomainDefinition {
            symbol: open_domain_sym,
            name: Identifier::generated("OpenDomain"),
            type_parameters: open_params,
            ..Default::default()
        };
        let closed_domain = DomainDefinition {
            symbol: closed_domain_sym,
            name: Identifier::generated("ClosedDomain"),
            ..Default::default()
        };

        let push_proj = |typed: &mut TypedTrees,
                         sym: symbols::SymbolHandle,
                         attached: symbols::SymbolHandle,
                         conformances: Vec<TraitConformance>| {
            let states = typed.machine_states.insert_many([State {
                symbol: entry_sym,
                name: Identifier::generated("entry"),
                ..Default::default()
            }]);
            let machine_conformances = typed.machine_trait_conformances.insert_many(conformances);
            typed.push_machine(Machine {
                symbol: sym,
                name: Identifier::generated("proj"),
                attached_domain_symbol: attached,
                states,
                body_is_present: true,
                satisfies: machine_conformances,
                ..Default::default()
            });
        };
        let edge = |trait_sym| TraitConformance {
            symbol: trait_sym,
            ..Default::default()
        };
        push_proj(&mut typed, open_proj_sym, open_domain_sym, vec![]);
        push_proj(&mut typed, no_edge_proj_sym, closed_domain_sym, vec![]);
        push_proj(
            &mut typed,
            two_edge_proj_sym,
            closed_domain_sym,
            vec![edge(content_trait_sym), edge(other_trait_sym)],
        );

        let mut program = Program::new(&typed, false);
        program.admitted_declarations.include(open_proj_sym);
        program.admitted_declarations.include(no_edge_proj_sym);
        program.admitted_declarations.include(two_edge_proj_sym);
        let id = MachineId::new(1).unwrap();

        let expect_err = |res: Checked<Header>| match res {
            Err(err) => err,
            Ok(_) => panic!("expected refusal"),
        };

        let open_err = expect_err(program.projection_header(id, &open_domain, open_proj_sym));
        assert_eq!(open_err.reason, Unsupported);
        assert!(
            open_err
                .detail
                .contains("content projection without its closed declaring qualification")
        );

        let no_edge_err =
            expect_err(program.projection_header(id, &closed_domain, no_edge_proj_sym));
        assert_eq!(no_edge_err.reason, ForeignIdentity);

        let two_edge_err =
            expect_err(program.projection_header(id, &closed_domain, two_edge_proj_sym));
        assert_eq!(two_edge_err.reason, Unsupported);
        assert!(
            two_edge_err
                .detail
                .contains("content projection with additional conformance obligations")
        );
    }
}
