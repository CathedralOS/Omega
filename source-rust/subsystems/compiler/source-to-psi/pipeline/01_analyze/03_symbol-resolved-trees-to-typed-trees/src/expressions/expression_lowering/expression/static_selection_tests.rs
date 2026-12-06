use super::*;
use crate::declaration_selection::AuthoredDeclarationSelectionKind as Kind;
use crate::source_selections::{AuthoredDeclarationSelections, CompilerDerivedSelectionPartition};
use crate::source_symbols::SymbolTableBuilder;
use symbols::{SymbolKind, SymbolNameRef};

#[test]
fn a_static_argument_keeps_its_exact_compiler_copy_selection() {
    let mut symbols = SymbolTableBuilder::default();
    let callback = symbols.insert_root(SymbolKind::Machine, SymbolNameRef::Static("callback"));
    let mut target = typed::TypedTrees {
        symbols: symbols.finish(),
        ..Default::default()
    };
    let span = source_text::SourceSpan::new(Default::default(), source_text::Span::new(10, 18));
    let mut ledger = AuthoredDeclarationSelections::default();
    let copies = [1, 2].map(|partition| {
        ledger
            .record_resolved_in_partition(
                span,
                SelectionExposure::PrivateImplementation,
                Kind::StaticArgument,
                Some(CompilerDerivedSelectionPartition::from_compiler_ordinal(
                    partition,
                )),
                callback,
            )
            .unwrap()
    });
    target.retain_authored_declaration_selections(ledger);
    let argument = resolved::expression::StaticMachineArgument {
        symbol: callback,
        path: Box::from([resolved::name::DiagnosticName::from_str("callback", span)]),
        ..Default::default()
    };
    for occurrence in copies {
        let selected = lower_static_machine_argument_with_occurrences(
            None,
            &mut target,
            Some(SelectionExposure::PrivateImplementation),
            &argument,
            &[occurrence],
        )
        .unwrap();
        assert_eq!(selected.authored_selection, Some(occurrence));
    }
    let projected = resolved::expression::StaticMachineArgument {
        authored_selection: Some(copies[0]),
        authored_selection_target: Some(callback),
        ..argument.clone()
    };
    for (attached, expected) in [(copies[0], Some(copies[0])), (copies[1], None)] {
        let selected = lower_static_machine_argument_with_occurrences(
            None,
            &mut target,
            None,
            &projected,
            &[attached],
        )
        .unwrap();
        assert_eq!(selected.authored_selection, expected);
    }
    assert!(
        lower_static_machine_argument(
            None,
            &mut target,
            Some(SelectionExposure::PrivateImplementation),
            &argument,
        )
        .is_err(),
        "source coordinates cannot choose between compiler copies"
    );
    assert!(
        lower_static_machine_argument_with_occurrences(
            None,
            &mut target,
            Some(SelectionExposure::PrivateImplementation),
            &argument,
            &copies,
        )
        .is_err(),
        "two attached owners cannot issue one argument's authority"
    );
}
