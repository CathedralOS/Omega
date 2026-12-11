use symbols::{SymbolHandle, SymbolKind};

use crate::source_state::TypedTrees;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DeclarationVisibility {
    kind: &'static str,
    is_public: bool,
}

impl DeclarationVisibility {
    pub const fn kind(self) -> &'static str {
        self.kind
    }

    pub const fn is_public(self) -> bool {
        self.is_public
    }
}

pub const fn requires_declaration_visibility(kind: SymbolKind) -> bool {
    matches!(
        kind,
        SymbolKind::Data
            | SymbolKind::TypeAlias
            | SymbolKind::Conformance
            | SymbolKind::Domain
            | SymbolKind::Field
            | SymbolKind::Variant
            | SymbolKind::Machine
            | SymbolKind::Operator
            | SymbolKind::Measure
            | SymbolKind::Proposition
            | SymbolKind::State
            | SymbolKind::Trait
            | SymbolKind::Const
            | SymbolKind::WireSchema
    )
}

pub fn owning_machine_is_retained(program: &TypedTrees, symbol: SymbolHandle) -> bool {
    let mut current = symbol;
    while current.is_valid() {
        let entry = program.symbols.get(current);
        if entry.kind == SymbolKind::Machine {
            return program.machine(current).is_some();
        }
        current = entry.parent;
    }
    true
}

pub fn authored_selection_visibility(
    program: &TypedTrees,
    symbol: SymbolHandle,
) -> Option<DeclarationVisibility> {
    if !symbol.is_valid() {
        return None;
    }
    if let Some(application) = program.closed_requirement_application(symbol) {
        if !application.application.is_valid() || application.template == symbol {
            return None;
        }
        let (owner, _) = program.trait_machine_signature(application.template)?;
        let source = program
            .expression_table
            .static_machine_application(application.application);
        if owner.symbol != application.declaring_trait
            || source.registration_operation != application.template
            || source.binding_declaration != application.template
        {
            return None;
        }
        return declaration_visibility(program, application.template);
    }
    let mut declaration = symbol;
    let entry = program.symbols.get(declaration);
    if entry.kind == SymbolKind::State {
        declaration = entry.parent;
    }
    if !declaration.is_valid() {
        return None;
    }
    if program.symbols.get(declaration).kind != SymbolKind::Machine {
        return declaration_visibility(program, symbol);
    }
    let Some(origin) = program.machine_instantiation(declaration).ok()? else {
        return authored_machine_visibility(program, declaration);
    };
    let template = origin.template();
    if template == declaration {
        return authored_machine_visibility(program, declaration);
    }
    if !template.is_valid() || program.symbols.get(template).kind != SymbolKind::Machine {
        return None;
    }
    let Some(next_origin) = program.machine_instantiation(template).ok()? else {
        return authored_machine_visibility(program, template);
    };
    let next_template = next_origin.template();
    if next_template == template {
        return authored_machine_visibility(program, template);
    }
    if !next_template.is_valid()
        || program.symbols.get(next_template).kind != SymbolKind::Machine
        || next_template == declaration
    {
        return None;
    }
    let mut visited = vec![declaration, template];
    declaration = next_template;
    while !visited.contains(&declaration) {
        visited.push(declaration);
        let Some(origin) = program.machine_instantiation(declaration).ok()? else {
            return authored_machine_visibility(program, declaration);
        };
        let template = origin.template();
        if template == declaration {
            return authored_machine_visibility(program, declaration);
        }
        if !template.is_valid() || program.symbols.get(template).kind != SymbolKind::Machine {
            return None;
        }
        declaration = template;
    }
    None
}

fn authored_machine_visibility(
    program: &TypedTrees,
    machine: SymbolHandle,
) -> Option<DeclarationVisibility> {
    let owner = program.symbols.get(machine).declaration_owner;
    if owner.is_valid() && program.symbols.get(owner).kind == SymbolKind::Conformance {
        let (implementation, _) = program.owned_conformance_realization(machine)?;
        let visibility = declaration_visibility(program, implementation.symbol)?;
        return Some(DeclarationVisibility {
            kind: "machine",
            is_public: visibility.is_public(),
        });
    }
    declaration_visibility(program, machine)
}

pub fn declaration_visibility(
    program: &TypedTrees,
    mut symbol: SymbolHandle,
) -> Option<DeclarationVisibility> {
    if !symbol.is_valid() {
        return None;
    }
    loop {
        let kind = program.symbols.get(symbol).kind;
        macro_rules! indexed_visibility {
            ($table:ident, $kind:literal) => {
                consistent_visibility(
                    $kind,
                    program
                        .tables
                        .$table
                        .handles_for_symbol(symbol)
                        .iter()
                        .map(|&handle| program.tables.$table.get(handle).is_public),
                )
            };
        }
        macro_rules! retained_visibility {
            ($table:ident, $kind:literal) => {
                consistent_visibility(
                    $kind,
                    program
                        .tables
                        .$table
                        .iter()
                        .filter(|(_, declaration)| declaration.symbol == symbol)
                        .map(|(_, declaration)| declaration.is_public),
                )
            };
        }
        match kind {
            SymbolKind::Data => return indexed_visibility!(data_definitions, "data"),
            SymbolKind::MathematicalDefinition => {
                return indexed_visibility!(mathematical_definitions, "mathematical definition");
            }
            SymbolKind::TypeAlias => return retained_visibility!(type_aliases, "type alias"),
            SymbolKind::Conformance => return indexed_visibility!(conformances, "conformance"),
            SymbolKind::Domain => return indexed_visibility!(domain_definitions, "domain"),
            SymbolKind::Machine => return indexed_visibility!(machines, "machine"),
            SymbolKind::Operator => return indexed_visibility!(operators, "operator"),
            SymbolKind::Measure => {
                return program
                    .tables
                    .measures
                    .iter()
                    .any(|(_, declaration)| declaration.symbol == symbol)
                    .then_some(DeclarationVisibility {
                        kind: "measure",
                        is_public: false,
                    });
            }
            SymbolKind::Proposition => return indexed_visibility!(propositions, "proposition"),
            SymbolKind::Trait => return indexed_visibility!(traits, "trait"),
            SymbolKind::Const => return indexed_visibility!(const_declarations, "const"),
            SymbolKind::WireSchema => return retained_visibility!(wire_schemas, "wire schema"),
            SymbolKind::Field | SymbolKind::Variant | SymbolKind::State => {
                let mut parent = program.symbols.get(symbol).parent;
                while parent.is_valid()
                    && matches!(
                        program.symbols.get(parent).kind,
                        SymbolKind::ConformanceParameter
                            | SymbolKind::MachineParameter
                            | SymbolKind::PropositionMachineParameter
                    )
                {
                    parent = program.symbols.get(parent).parent;
                }
                if !parent.is_valid() {
                    return None;
                }
                symbol = parent;
            }
            _ => return None,
        }
    }
}

fn consistent_visibility(
    kind: &'static str,
    mut copies: impl Iterator<Item = bool>,
) -> Option<DeclarationVisibility> {
    let is_public = copies.next()?;
    copies
        .all(|copy| copy == is_public)
        .then_some(DeclarationVisibility { kind, is_public })
}

#[cfg(test)]
mod tests {
    use super::{consistent_visibility, declaration_visibility, owning_machine_is_retained};
    use crate::source_state::{TypedTrees, machine::Machine};
    use crate::source_symbols::SymbolTableBuilder;
    use symbols::{SymbolKind, SymbolNameRef};

    #[test]
    fn projected_machine_visibility_does_not_restore_execution_membership() {
        for is_public in [false, true] {
            let mut builder = SymbolTableBuilder::default();
            let machine = builder.insert_root(SymbolKind::Machine, SymbolNameRef::Static("owner"));
            let state = builder
                .insert_children(
                    machine,
                    [(SymbolKind::State, SymbolNameRef::Static("entry"))],
                )
                .start();
            let mut program = TypedTrees {
                symbols: builder.finish(),
                ..Default::default()
            };
            let declaration = Machine {
                symbol: machine,
                is_public,
                ..Machine::default()
            };
            program.tables.machines.insert(declaration.clone());
            program.tables.machines.insert(declaration);
            let visibility = declaration_visibility(&program, state)
                .expect("the exact backing owner retains visibility");
            assert_eq!(visibility.kind(), "machine");
            assert_eq!(visibility.is_public(), is_public);
            assert!(!owning_machine_is_retained(&program, state));
        }
    }

    #[test]
    fn transparent_alias_visibility_requires_exact_consistent_retained_headers() {
        use crate::source_state::type_aliases::TypeAliasDefinition;
        for is_public in [false, true] {
            let mut builder = SymbolTableBuilder::default();
            let symbol = builder.insert_root(SymbolKind::TypeAlias, SymbolNameRef::Static("Alias"));
            let mut program = TypedTrees {
                symbols: builder.finish(),
                ..Default::default()
            };
            assert!(super::requires_declaration_visibility(
                SymbolKind::TypeAlias
            ));
            assert!(declaration_visibility(&program, symbol).is_none());
            let header = TypeAliasDefinition {
                symbol,
                is_public,
                ..Default::default()
            };
            program.tables.type_aliases.insert(header.clone());
            program.tables.type_aliases.insert(header);
            let visibility = super::authored_selection_visibility(&program, symbol).unwrap();
            assert_eq!(visibility.kind(), "type alias");
            assert_eq!(visibility.is_public(), is_public);
            program.tables.type_aliases.insert(TypeAliasDefinition {
                symbol,
                is_public: !is_public,
                ..Default::default()
            });
            assert!(declaration_visibility(&program, symbol).is_none());
            assert!(super::authored_selection_visibility(&program, symbol).is_none());
        }
    }

    #[test]
    fn capture_and_invocation_selection_keep_authored_member_visibility() {
        use crate::source_state::{CapturedMachineApplication, MachineSpecialization};
        for is_public in [false, true] {
            let mut builder = SymbolTableBuilder::default();
            let template =
                builder.insert_root(SymbolKind::Machine, SymbolNameRef::Static("member"));
            let captured =
                builder.insert_root(SymbolKind::Machine, SymbolNameRef::Static("captured"));
            let invoked =
                builder.insert_root(SymbolKind::Machine, SymbolNameRef::Static("invoked"));
            let mut program = TypedTrees {
                symbols: builder.finish(),
                ..Default::default()
            };
            for (symbol, is_public) in [(template, is_public), (captured, false), (invoked, false)]
            {
                program.push_machine(Machine {
                    symbol,
                    is_public,
                    ..Default::default()
                });
            }
            program
                .captured_machine_applications
                .insert(CapturedMachineApplication {
                    declarations: vec![crate::source_state::CapturedMachineDeclaration {
                        template,
                        instance: captured,
                        ..Default::default()
                    }],
                    ..Default::default()
                });
            program.machine_specializations.push(MachineSpecialization {
                template: captured,
                instance: invoked,
                ..Default::default()
            });
            for symbol in [captured, invoked] {
                assert!(
                    !declaration_visibility(&program, symbol)
                        .unwrap()
                        .is_public()
                );
                assert_eq!(
                    super::authored_selection_visibility(&program, symbol)
                        .unwrap()
                        .is_public(),
                    is_public
                );
            }
            program
                .captured_machine_applications
                .insert(CapturedMachineApplication {
                    declarations: vec![crate::source_state::CapturedMachineDeclaration {
                        template,
                        instance: invoked,
                        ..Default::default()
                    }],
                    ..Default::default()
                });
            assert!(super::authored_selection_visibility(&program, invoked).is_none());
        }
    }

    #[test]
    fn owned_member_selection_uses_map_visibility_without_exporting_helpers() {
        use crate::source_state::CapturedMachineApplication;
        use crate::source_state::trait_definition::{
            Conformance, ConformanceRow, ConformanceRowSource,
        };

        for is_public in [false, true] {
            for source in [
                ConformanceRowSource::Inline,
                ConformanceRowSource::TraitDefault,
                ConformanceRowSource::Synthesized,
                ConformanceRowSource::Reference,
            ] {
                let mut builder = SymbolTableBuilder::default();
                let owner =
                    builder.insert_root(SymbolKind::Conformance, SymbolNameRef::Static("Selected"));
                let member =
                    builder.insert_root(SymbolKind::Machine, SymbolNameRef::Static("member"));
                let children = builder.insert_children(
                    member,
                    [
                        (SymbolKind::State, SymbolNameRef::Static("entry")),
                        (SymbolKind::Machine, SymbolNameRef::Static("helper")),
                    ],
                );
                let state = children.start();
                let nested = children.handle_at(1);
                let instance =
                    builder.insert_root(SymbolKind::Machine, SymbolNameRef::Static("captured"));
                let mut program = TypedTrees {
                    symbols: builder.finish(),
                    ..Default::default()
                };
                if source.owns_realization() {
                    program
                        .symbols
                        .record_declaration_owner(member, owner)
                        .unwrap();
                }
                for symbol in [member, nested, instance] {
                    program.push_machine(Machine {
                        symbol,
                        ..Default::default()
                    });
                }
                let row = ConformanceRow {
                    declaring_trait: symbols::SymbolHandle::invalid(),
                    declaring_trait_name: Default::default(),
                    requirement: symbols::SymbolHandle::invalid(),
                    requirement_name: Default::default(),
                    realization_machine: member,
                    realization_state: state,
                    realization_name: Default::default(),
                    source,
                };
                program.push_conformance(Conformance {
                    symbol: owner,
                    is_public,
                    rows: vec![row.clone()],
                    ..Default::default()
                });
                program
                    .captured_machine_applications
                    .insert(CapturedMachineApplication {
                        declarations: vec![crate::source_state::CapturedMachineDeclaration {
                            template: member,
                            instance,
                            ..Default::default()
                        }],
                        ..Default::default()
                    });
                for symbol in [member, state, instance] {
                    assert!(
                        !declaration_visibility(&program, symbol)
                            .unwrap()
                            .is_public()
                    );
                    assert_eq!(
                        super::authored_selection_visibility(&program, symbol)
                            .unwrap()
                            .is_public(),
                        source.owns_realization() && is_public,
                    );
                }
                assert!(
                    !super::authored_selection_visibility(&program, nested)
                        .unwrap()
                        .is_public()
                );

                if source.owns_realization() {
                    program
                        .tables
                        .conformances
                        .get_mut(program.roots.conformances.start())
                        .rows
                        .push(row);
                } else {
                    program
                        .symbols
                        .record_declaration_owner(member, owner)
                        .unwrap();
                }
                assert!(super::authored_selection_visibility(&program, member).is_none());
            }
        }
    }

    #[test]
    fn conflicting_retained_visibility_never_selects_a_public_copy() {
        assert!(consistent_visibility("machine", [].into_iter()).is_none());
        assert!(consistent_visibility("machine", [false, true].into_iter()).is_none());
        assert!(consistent_visibility("machine", [true, false].into_iter()).is_none());
    }
}
