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
    use super::{consistent_visibility, declaration_visibility};
    use crate::source_state::{TypedTrees, machine::Machine};
    use crate::source_symbols::SymbolTableBuilder;
    use symbols::{SymbolKind, SymbolNameRef};

    #[test]
    fn projected_machine_visibility_retains_backing_owner_visibility() {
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
            assert!(declaration_visibility(&program, symbol).is_none());
            let header = TypeAliasDefinition {
                symbol,
                is_public,
                ..Default::default()
            };
            program.tables.type_aliases.insert(header.clone());
            program.tables.type_aliases.insert(header);
            let visibility = declaration_visibility(&program, symbol).unwrap();
            assert_eq!(visibility.kind(), "type alias");
            assert_eq!(visibility.is_public(), is_public);
            program.tables.type_aliases.insert(TypeAliasDefinition {
                symbol,
                is_public: !is_public,
                ..Default::default()
            });
            assert!(declaration_visibility(&program, symbol).is_none());
        }
    }

    #[test]
    fn conflicting_retained_visibility_never_selects_a_public_copy() {
        assert!(consistent_visibility("machine", [].into_iter()).is_none());
        assert!(consistent_visibility("machine", [false, true].into_iter()).is_none());
        assert!(consistent_visibility("machine", [true, false].into_iter()).is_none());
    }
}
