/*
    The integer carriers this forest spells that have no fixed root slot:
    `u13` as a type, a path qualifier or a static selection, and `7u13` as
    a literal with that carrier.
    Names can only be bound to symbols that exist, so the table is given one
    builtin type per carrier before any reference is resolved. Whether a
    spelling is used as a type is not decided here: an unused symbol binds
    nothing, and a carrier this scan missed stays unresolved and is refused
    where it is used.

    An application `u<N>` or `i<N>` that the width pass left as written (its
    width is a const parameter or must be computed) names the family head,
    which is installed for the same reason.
*/

use crate::source_symbols::SymbolTable;

#[derive(Default)]
pub(crate) struct SpelledIntegers {
    carriers: Vec<numerics::integer_carrier::FixedInteger>,
    family_heads: bool,
}

impl SpelledIntegers {
    pub(crate) fn install(&self, symbols: &mut SymbolTable) {
        symbols.install_integer_types(self.carriers.iter().copied());
        if self.family_heads {
            symbols.install_integer_families();
        }
    }

    fn record_carrier(&mut self, carrier: numerics::integer_carrier::FixedInteger) {
        if symbols::BuiltinTypeAtom::Integer(carrier)
            .roster_ordinal()
            .is_none()
        {
            self.carriers.push(carrier);
        }
    }

    #[inline]
    fn record_name(&mut self, name: &str) {
        let bytes = name.as_bytes();
        let Some(&first) = bytes.first() else {
            return;
        };
        if !matches!(first, b'u' | b'i') {
            return;
        }
        if bytes.len() == 1 {
            self.family_heads = true;
        } else if bytes[1].is_ascii_digit()
            && let Some(carrier) =
                numerics::integer_carrier::FixedInteger::from_decimal_spelling(name)
        {
            self.record_carrier(carrier);
        }
    }

    fn record_selection(
        &mut self,
        syntax: &syntax_trees::SyntaxTrees,
        argument: &syntax_trees::expression::StaticMachineArgument,
    ) {
        for name in &argument.path {
            self.record_name(name.as_str(syntax));
        }
        if let Some(application) = &argument.application {
            self.record_application(syntax, application);
        }
    }

    fn record_application(
        &mut self,
        syntax: &syntax_trees::SyntaxTrees,
        application: &syntax_trees::expression::StaticSymbolApplication,
    ) {
        for argument in &application.arguments {
            self.record_selection(syntax, argument);
        }
        if let Some(member) = syntax.expressions.static_member(application.member) {
            self.record_selection(syntax, member);
        }
    }
}

pub(crate) fn spelled_integers(syntax: &syntax_trees::SyntaxTrees) -> SpelledIntegers {
    use syntax_trees::expression::ExpressionNode;
    use syntax_trees::types::TypeReferenceNode;
    let mut integers = SpelledIntegers::default();
    for (_, node) in syntax.type_references.iter_type_references() {
        match node {
            TypeReferenceNode::Named(name)
            | TypeReferenceNode::Generic {
                base_name: name, ..
            } => {
                integers.record_name(name.as_str(syntax));
            }
            TypeReferenceNode::StaticSelection(selection) => {
                integers.record_selection(syntax, selection)
            }
            _ => {}
        }
    }
    for (_, node) in syntax.expressions.iter_expressions() {
        match node {
            ExpressionNode::Integer(literal) => {
                if let Some(landing) = literal.landing() {
                    match landing.landed_type {
                        numeric_literals::LandedIntegerType::Fixed(carrier) => {
                            integers.record_carrier(carrier)
                        }
                        numeric_literals::LandedIntegerType::Unbounded(_) => {
                            integers.family_heads = true
                        }
                        numeric_literals::LandedIntegerType::Addr => {}
                    }
                }
            }
            ExpressionNode::Name {
                members,
                application,
            } => {
                let members = syntax.expressions.identifier_path_members(*members);
                for qualifier in members.split_last().map_or(&[][..], |(_, head)| head) {
                    integers.record_name(qualifier.as_str(syntax));
                }
                if let Some(application) = application {
                    // A type equation can use the applied head itself, as in `T == u::<W>`.
                    if let Some(head) = members.last() {
                        integers.record_name(head.as_str(syntax));
                    }
                    integers.record_application(syntax, application);
                }
            }
            ExpressionNode::Call(call) => {
                for argument in &call.machine_arguments {
                    integers.record_selection(syntax, argument);
                }
            }
            _ => {}
        }
    }
    if integers.carriers.len() > 1 {
        integers.carriers.sort_unstable();
        integers.carriers.dedup();
    }
    integers
}
