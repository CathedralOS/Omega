use super::super::{declaration_lookup, member_identities};

/// Package review needs the exact declaration bindings used during lowering,
/// including declarations with no executable body. Keep them only for review.
pub struct PackageDeclarations {
    pub syntax: symbol_resolved_trees_to_typed_trees::TypedSyntaxProgram,
    pub bodies: Vec<(u32, semantic_vocabulary::MachineId)>,
    pub indexed_helpers:
        Vec<prepared_typed_trees_to_lowered_program::side_table_lowering::IndexedHelper>,
    pub erased_private_machines: Vec<u32>,
    pub service_owners: Vec<Option<u32>>,
}

impl PackageDeclarations {
    /// Use the same resolved declaration identities as contract lowering in Stage 05.
    fn intrinsic(
        &self,
        expression: syntax_trees::expression::ExpressionHandle,
    ) -> Option<symbol_resolved_trees::side_table::IntrinsicDeclaration> {
        let syntax = &self.syntax;
        let symbol = syntax
            .resolved
            .expression_symbol(&syntax.dense_index, expression)?;
        syntax.resolved.intrinsic(symbol.raw())
    }

    pub fn is_integer_embed(&self, expression: syntax_trees::expression::ExpressionHandle) -> bool {
        self.intrinsic(expression)
            == Some(symbol_resolved_trees::side_table::IntrinsicDeclaration::Embed)
    }

    pub fn is_address_bound(&self, expression: syntax_trees::expression::ExpressionHandle) -> bool {
        self.intrinsic(expression)
            == Some(symbol_resolved_trees::side_table::IntrinsicDeclaration::AddressBound)
    }

    pub fn is_old(&self, expression: syntax_trees::expression::ExpressionHandle) -> bool {
        self.intrinsic(expression)
            == Some(symbol_resolved_trees::side_table::IntrinsicDeclaration::Old)
    }

    /// Match a resolved built-in `size_of::<T>()` or `align_of::<T>()` call route.
    pub fn data_layout_query(
        &self,
        expression: syntax_trees::expression::ExpressionHandle,
    ) -> Option<language_core::data_layout_queries::DataLayoutQueryKind> {
        let syntax = &self.syntax;
        match syntax
            .resolved
            .call_route_for_expression(&syntax.dense_index, expression)
            .map(|route| route.kind)
        {
            Some(symbol_resolved_trees::side_table::CallRouteKind::DataLayout(query)) => {
                Some(query)
            }
            _ => None,
        }
    }

    pub fn is_representation_trait(
        &self,
        files: &crate::source_inputs::SourceMap,
        schema: &syntax_trees::item::TraitDefinition,
    ) -> bool {
        declaration_lookup::opaque_representations::is_representation_trait(
            &self.syntax.ast,
            files,
            schema,
        )
    }
    pub fn signature_type(
        &self,
        files: &crate::source_inputs::SourceMap,
        reference: syntax_trees::types::TypeReferenceHandle,
    ) -> Result<String, String> {
        member_identities::review_type(&self.syntax, files, reference)
    }

    pub fn authenticated_layout_subject(
        &self,
        files: &crate::source_inputs::SourceMap,
        carrier: typed_trees::side_table::TypeId,
    ) -> Option<typed_trees::side_table::TypeId> {
        member_identities::authenticated_layout_subject(&self.syntax, files, carrier)
    }

    pub fn builtin_generic_constructor(
        &self,
        reference: syntax_trees::types::TypeReferenceHandle,
    ) -> Option<&'static str> {
        let symbol = self
            .syntax
            .resolved
            .type_symbol(&self.syntax.dense_index, reference)?;
        match self.syntax.resolved.intrinsic(symbol.raw()) {
            Some(symbol_resolved_trees::side_table::IntrinsicDeclaration::Atomic) => Some("Atomic"),
            Some(symbol_resolved_trees::side_table::IntrinsicDeclaration::TypeWitness) => {
                Some("Type")
            }
            Some(symbol_resolved_trees::side_table::IntrinsicDeclaration::Unsigned) => Some("u"),
            Some(symbol_resolved_trees::side_table::IntrinsicDeclaration::Signed) => Some("i"),
            _ => None,
        }
    }
}

pub(in super::super) fn in_contract(
    ast: &syntax_trees::SyntaxTrees,
    span: source_text::SourceSpan,
) -> bool {
    use syntax_trees::item::{Item, ProofFact};
    ast.root_items().any(|item| {
        let Item::Machine(machine) = item else {
            return false;
        };
        ast.items
            .capability_contracts(machine.contracts)
            .iter()
            .chain(
                ast.items
                    .state_handles(machine.states)
                    .iter()
                    .flat_map(|&handle| {
                        ast.items
                            .capability_contracts(ast.items.state(handle).contracts)
                    }),
            )
            .flat_map(|clause| ast.items.proof_facts(clause.facts))
            .any(|fact| {
                let ProofFact::Expression(expression) = fact else {
                    return false;
                };
                let clause = ast.expressions.source_span(*expression);
                clause.source_id == span.source_id
                    && clause.span.start <= span.span.start
                    && span.span.end <= clause.span.end
            })
    })
}
