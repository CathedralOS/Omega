//! A dependency package records the providers and native bindings chosen by Build,
//! including their exact source declarations and the arguments fixed by each choice.
#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

// We capture Build's provider selections, operator family rosters, native
// binding declarations, and closed static argument graphs using inert
// `RetainedDeclaration` anchors so dependency packages can hand them across
// compilation boundaries without carrying live symbol handles.
//
// `RetainedOperatorFamily::new` enforces that every coordinate roster is
// non-empty, strictly ascending by `requirement_identity`, and restricted to
// callable symbol kinds (`Machine`, `Operator`, `State`).
// `RetainedProductApplication::declaration_spans` walks both spelled path names
// and closed operands so declarations referenced without a written path still
// surface their source spans.

// Scope boundary: this crate stores inert retained declarations and operand
// graphs for re-admission; it does not resolve symbols, validate type
// signatures, or authorize semantic acceptance.

use semantic_vocabulary::source_selections::{CompositionMode, ProductTarget};
use source_admission::RetainedDeclaration;
use source_declarations::declaration_selection::{
    BuildSelectionOrigin, NativeBindingSource, product_operands::ProductStaticOperandGraph,
};
use source_symbol_table::source_inputs::SourceMap;
use std::sync::Arc;

/// The provider Build chose for a declaration or operator family and its optional target.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RetainedProviderSelection {
    pub subject: RetainedProviderSubject,
    pub provider: RetainedDeclaration,
    pub record_constants: Vec<RetainedDeclaration>,
    pub provider_identity: Box<str>,
    pub provider_application: Option<RetainedProductApplication>,
    pub target: Option<ProductTarget>,
    pub composition_mode: CompositionMode,
    pub origin: BuildSelectionOrigin,
}

impl RetainedProviderSelection {
    /// Every source declaration used by the selected record, in operand order.
    pub fn record_declarations(&self) -> impl Iterator<Item = &RetainedDeclaration> {
        self.record_constants
            .iter()
            .chain(std::iter::once(&self.provider))
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RetainedProviderSubject {
    Declaration {
        declaration: RetainedDeclaration,
        identity: Box<str>,
        application: Option<RetainedProductApplication>,
    },
    OperatorFamily(RetainedOperatorFamily),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RetainedOperatorCoordinate {
    pub declaration: RetainedDeclaration,
    pub requirement_identity: Box<str>,
    pub static_parameter_count: usize,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RetainedOperatorFamily {
    pub canonical_path: Box<str>,
    coordinates: Vec<RetainedOperatorCoordinate>, // Non-empty, strictly ascending by requirement_identity, callable kinds only.
}

impl RetainedOperatorFamily {
    pub fn new(
        canonical_path: Box<str>,
        coordinates: Vec<RetainedOperatorCoordinate>,
    ) -> Result<Self, &'static str> {
        if canonical_path.is_empty() || coordinates.is_empty() {
            return Err("retained operator family needs its complete canonical coordinate roster");
        }
        let mut previous_identity: Option<&str> = None;
        for member in &coordinates {
            if member.requirement_identity.is_empty()
                || !matches!(
                    member.declaration.kind(),
                    symbols::SymbolKind::Machine
                        | symbols::SymbolKind::Operator
                        | symbols::SymbolKind::State
                )
                || previous_identity
                    .is_some_and(|prev| prev >= member.requirement_identity.as_ref())
            {
                return Err(
                    "retained operator family needs its complete canonical coordinate roster",
                );
            }
            previous_identity = Some(member.requirement_identity.as_ref());
        }
        Ok(Self {
            canonical_path,
            coordinates,
        })
    }

    pub fn coordinates(&self) -> &[RetainedOperatorCoordinate] {
        &self.coordinates
    }
}

impl RetainedProviderSubject {
    /// All files containing original declarations belong to the selected family.
    pub fn declarations(&self) -> impl Iterator<Item = &RetainedDeclaration> {
        let (single, family): (_, &[RetainedOperatorCoordinate]) = match self {
            Self::Declaration { declaration, .. } => (Some(declaration), &[]),
            Self::OperatorFamily(family) => (None, family.coordinates()),
        };
        single
            .into_iter()
            .chain(family.iter().map(|member| &member.declaration))
    }

    pub fn application(&self) -> Option<&RetainedProductApplication> {
        match self {
            Self::Declaration { application, .. } => application.as_ref(),
            Self::OperatorFamily(_) => None,
        }
    }
}

/// The exact Product requirement named by Build's native binding.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CapturedNativeDeclaration {
    pub application: Option<RetainedProductApplication>,
    pub source: NativeBindingSource,
    pub requirement: RetainedDeclaration,
    pub requirement_identity: Box<str>,
    pub service_declaration: [u8; 32],
    pub dependency_alias: Option<Box<str>>,
}

/// The static arguments and source locations needed to rebuild the same application.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RetainedProductApplication {
    pub graph: ProductStaticOperandGraph,
    pub sources: Arc<SourceMap>,
    pub identity: Box<str>,
}
impl RetainedProductApplication {
    pub fn declaration_spans(&self) -> impl Iterator<Item = source_text::SourceSpan> + '_ {
        self.graph
            .names
            .iter()
            .filter(|(_, name)| name.builtin_type.is_none() && name.builtin_function.is_none())
            .filter_map(|(_, name)| name.declaration)
            .chain(self.graph.operands.iter().filter_map(|(_, operand)| {
                let declaration = operand.declaration?;
                // Written paths already contribute their non-builtin declarations above.
                // A closed operand can also refer to a declaration without spelling its name.
                let written = self
                    .graph
                    .names
                    .span(operand.path)
                    .and_then(|path| path.last());
                (written.and_then(|name| name.declaration) != Some(declaration))
                    .then_some(declaration)
            }))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use source_declarations::declaration_selection::product_operands::{
        ProductOperandName, ProductStaticOperand,
    };
    use source_text::{SourceId, SourceSpan, Span};

    #[test]
    fn mounted_declarations_include_an_operand_with_no_written_name() {
        let anchored = SourceSpan::new(SourceId(23), Span::new(2, 6));
        let mut graph = ProductStaticOperandGraph::default();
        graph.root = graph.operands.insert(ProductStaticOperand {
            declaration: Some(anchored),
            ..Default::default()
        });
        let builtin = SourceSpan::new(SourceId(7), Span::new(0, 4));
        let path = graph.names.insert_many([ProductOperandName {
            text: "bool".into(),
            declaration: Some(builtin),
            builtin_type: Some(symbols::BuiltinTypeAtom::Bool),
            ..Default::default()
        }]);
        graph.operands.insert(ProductStaticOperand {
            path,
            declaration: Some(builtin),
            ..Default::default()
        });
        let application = RetainedProductApplication {
            graph,
            identity: "".into(),
            sources: Arc::default(),
        };
        assert_eq!(
            application.declaration_spans().collect::<Vec<_>>(),
            [anchored]
        );
    }

    fn retained_decl(kind: symbols::SymbolKind, start: usize, end: usize) -> RetainedDeclaration {
        let source = source_admission::SourceFile {
            source_id: SourceId(0),
            path: std::path::Path::new("demo.omg").into(),
            package_root: std::path::Path::new(".").into(),
            package_identity: None,
            dependency_scope: Default::default(),
            origin: source_admission::SourceOrigin::User,
            resolution_stratum: source_admission::SourceResolutionStratum::Base,
            source: source_admission::SlabStr::from(
                "0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ",
            ),
        };
        RetainedDeclaration::from_retained_parts(source, Span::new(start, end), kind)
            .expect("valid retained declaration")
    }

    #[test]
    fn operator_family_enforces_sorted_valid_roster() {
        let coords = vec![
            RetainedOperatorCoordinate {
                declaration: retained_decl(symbols::SymbolKind::Machine, 1, 10),
                requirement_identity: "req::a".into(),
                static_parameter_count: 1,
            },
            RetainedOperatorCoordinate {
                declaration: retained_decl(symbols::SymbolKind::Operator, 11, 20),
                requirement_identity: "req::b".into(),
                static_parameter_count: 2,
            },
            RetainedOperatorCoordinate {
                declaration: retained_decl(symbols::SymbolKind::State, 21, 30),
                requirement_identity: "req::c".into(),
                static_parameter_count: 0,
            },
        ];
        let family = RetainedOperatorFamily::new("core::ops::Add".into(), coords.clone())
            .expect("valid sorted operator family");
        assert_eq!(family.coordinates().len(), 3);

        assert!(RetainedOperatorFamily::new("".into(), coords.clone()).is_err());
        assert!(RetainedOperatorFamily::new("core::ops::Add".into(), Vec::new()).is_err());

        // Reject non-callable symbol kind.
        assert!(
            RetainedOperatorFamily::new(
                "core::ops::Add".into(),
                vec![RetainedOperatorCoordinate {
                    declaration: retained_decl(symbols::SymbolKind::Data, 1, 10),
                    requirement_identity: "req::a".into(),
                    static_parameter_count: 0,
                }],
            )
            .is_err()
        );

        // Reject duplicate and descending identities.
        assert!(
            RetainedOperatorFamily::new(
                "core::ops::Add".into(),
                vec![coords[1].clone(), coords[1].clone()],
            )
            .is_err()
        );
        assert!(
            RetainedOperatorFamily::new(
                "core::ops::Add".into(),
                vec![coords[1].clone(), coords[0].clone()],
            )
            .is_err()
        );
    }

    #[test]
    fn provider_selection_and_subject_preserve_declaration_order() {
        let provider = retained_decl(symbols::SymbolKind::Machine, 40, 55);
        let first_constant = retained_decl(symbols::SymbolKind::Const, 2, 8);
        let second_constant = retained_decl(symbols::SymbolKind::Const, 9, 15);
        let family = RetainedOperatorFamily::new(
            "core::ops::Add".into(),
            vec![RetainedOperatorCoordinate {
                declaration: retained_decl(symbols::SymbolKind::Operator, 11, 20),
                requirement_identity: "req::b".into(),
                static_parameter_count: 1,
            }],
        )
        .expect("valid family");
        let subject = RetainedProviderSubject::OperatorFamily(family);
        assert!(subject.application().is_none());
        assert_eq!(subject.declarations().count(), 1);

        let origin = BuildSelectionOrigin::from_retained_parts(
            provider.clone(),
            provider.clone(),
            Span::new(40, 50),
            None,
        )
        .expect("valid origin");
        let selection = RetainedProviderSelection {
            subject,
            provider: provider.clone(),
            record_constants: vec![first_constant.clone(), second_constant.clone()],
            provider_identity: "core::ops::Add".into(),
            provider_application: None,
            target: Some(ProductTarget::LinuxX86_64),
            composition_mode: CompositionMode::Fused,
            origin,
        };
        let starts: Vec<_> = selection
            .record_declarations()
            .map(|decl| decl.span().start)
            .collect();
        assert_eq!(starts, [2, 9, 40]);
    }
}
