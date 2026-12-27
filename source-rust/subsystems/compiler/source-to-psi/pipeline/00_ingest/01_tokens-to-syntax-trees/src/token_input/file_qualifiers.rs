// Tracks every written `|alias|::` file qualifier while parsing one file, tagging each occurrence with its enclosing declaration and Host/Product/Description role once declarations close.

use language_core::build_operations::BuildOperation;
use source_text::Span;
use std::cell::RefCell;
use syntax_trees::expression::{ExpressionHandle, ExpressionNode, StaticMachineArgument};
use syntax_trees::identifier::Identifier;
use syntax_trees::item::{GenericConformanceBound, Item, TypeParameter, TypeParameterKind};
use syntax_trees::types::{TypeReferenceHandle, TypeReferenceNode};
use syntax_trees::{ParsedRootItems, SyntaxTrees};

#[derive(Default)]
pub(crate) struct FileQualifiers<'source> {
    uses: RefCell<Vec<Occurrence<'source>>>, // Sorted by opening byte offset; parser lookahead can revisit a name, so its opening bar deduplicates occurrences.
    has_uses: std::cell::Cell<bool>, // Fast non-borrowing guard skipping `RefCell` + `partition_point` on files without `|alias|::`.
    packed_instruction: std::cell::Cell<Option<source_text::SourceSpan>>, // First `asm` instruction needing core's packed-integer contracts, if any.
}

struct Occurrence<'source> {
    offset: usize, // Byte offset of the opening `|` in the source file.
    alias: &'source str,
    role: QualifierUse<'source>,
    declaration: Span, // Empty until `close_declaration` assigns the innermost enclosing declaration's nonempty span.
    in_machine_body: bool, // True only when `offset` falls inside that declaration's body span.
}

#[derive(Clone, Copy)]
enum QualifierUse<'source> {
    Host,
    Product,
    RootOperand(TypeReferenceHandle),
    Description(&'source str),
    /// `Build::service`'s operand: an ordinary Build reference when the Build
    /// is supplied that file, otherwise a Product reference resolved once the
    /// product's dependencies are admitted.
    Service,
}

fn schema_name(trees: &SyntaxTrees, schema: TypeReferenceHandle) -> Option<&str> {
    if !schema.is_valid() {
        return None;
    }
    match trees.type_references.type_reference(schema) {
        TypeReferenceNode::Named(name)
        | TypeReferenceNode::Generic {
            base_name: name, ..
        } => Some(name.as_str(trees)),
        TypeReferenceNode::Reference { .. }
        | TypeReferenceNode::Constrained { .. }
        | TypeReferenceNode::FixedArray { .. }
        | TypeReferenceNode::Slice { .. }
        | TypeReferenceNode::StaticSelection(_)
        | TypeReferenceNode::ConstructorCarrier(_)
        | TypeReferenceNode::Callable { .. }
        | TypeReferenceNode::ConstExpression(_)
        | TypeReferenceNode::SomeOpening(_)
        | TypeReferenceNode::Unit => None,
    }
}

impl<'source> FileQualifiers<'source> {
    pub(crate) fn record_packed_instruction(&self, site: source_text::SourceSpan) {
        if self.packed_instruction.get().is_none() {
            self.packed_instruction.set(Some(site));
        }
        // The desugared instruction names its contract through this alias.
        self.record(
            site.span.start,
            language_core::inline_assembly::PACKED_INTEGER_CONTRACTS_ALIAS,
        );
    }

    pub(crate) fn packed_instruction(&self) -> Option<source_text::SourceSpan> {
        self.packed_instruction.get()
    }

    #[inline(always)]
    pub(crate) fn has_uses(&self) -> bool {
        self.has_uses.get()
    }

    pub(crate) fn record(&self, offset: usize, alias: &'source str) {
        let mut uses = self.uses.borrow_mut();
        let usage = Occurrence {
            offset,
            alias,
            role: QualifierUse::Host,
            declaration: Span::default(),
            in_machine_body: false,
        };
        if uses.last().is_none_or(|last| last.offset < offset) {
            uses.push(usage);
            self.has_uses.set(true);
        } else if let Err(slot) = uses.binary_search_by_key(&offset, |usage| usage.offset) {
            uses.push(usage);
            uses[slot..].rotate_right(1);
            self.has_uses.set(true);
        }
    }

    /// Declarations are closed inside-out. A lexical child's uses already have an owner.
    #[inline]
    pub(crate) fn close_declaration(&self, span: Span, owner: Span, body: Option<Span>) {
        if !self.has_uses.get() {
            return;
        }
        let mut uses = self.uses.borrow_mut();
        let first = uses.partition_point(|usage| usage.offset < span.start);
        for usage in &mut uses[first..] {
            if usage.offset >= span.end {
                break;
            }
            if usage.declaration.is_empty() {
                usage.declaration = owner;
                usage.in_machine_body =
                    body.is_some_and(|body| (body.start..body.end).contains(&usage.offset));
            }
        }
    }

    fn alias_at(&self, offset: usize) -> Option<&'source str> {
        let uses = self.uses.borrow();
        let slot = uses
            .binary_search_by_key(&offset, |usage| usage.offset)
            .ok()?;
        Some(uses[slot].alias)
    }

    fn mark(&self, path: &[Identifier], role: QualifierUse<'source>) {
        let Some(head) = path.first() else {
            return;
        };
        let mut uses = self.uses.borrow_mut();
        if let Ok(slot) =
            uses.binary_search_by_key(&head.source_span().span.start, |usage| usage.offset)
        {
            uses[slot].role = role;
        }
    }

    pub(crate) fn mark_root_operand(&self, path: &[Identifier]) {
        self.mark(
            path,
            QualifierUse::RootOperand(TypeReferenceHandle::invalid()),
        );
    }

    /// After a machine body closes, its inner machines already recorded their own binders.
    pub(crate) fn record_build_binder(
        &self,
        trees: &SyntaxTrees,
        body: Span,
        binders: arena::HandleSpan<TypeParameter>,
        bounds: &[GenericConformanceBound],
    ) {
        if !self.has_uses.get() {
            return;
        }
        let mut uses = self.uses.borrow_mut();
        let first = uses.partition_point(|usage| usage.offset < body.start);
        let mut unresolved = uses[first..]
            .iter_mut()
            .take_while(|usage| usage.offset < body.end)
            .filter(|usage| matches!(usage.role, QualifierUse::RootOperand(schema) if !schema.is_valid()))
            .peekable();
        if unresolved.peek().is_none() {
            return;
        }
        let role = if bounds
            .iter()
            .any(|bound| bound.binder.as_str(trees) == "Build")
        {
            QualifierUse::Host
        } else {
            let Some(schema) = trees
                .items
                .type_parameters(binders)
                .iter()
                .find_map(|parameter| {
                    if let TypeParameterKind::Const { type_reference } = parameter.kind
                        && parameter.name.as_str(trees) == "Build"
                        && schema_name(trees, type_reference).is_some()
                    {
                        Some(type_reference)
                    } else {
                        None
                    }
                })
            else {
                return;
            };
            QualifierUse::RootOperand(schema)
        };
        for usage in unresolved {
            usage.role = role;
        }
    }

    /// A static Build call can select a declaration by filename. Its ordinary
    /// value arguments and any other use of that file still belong to the host.
    #[inline]
    pub(crate) fn mark_build_call(&self, trees: &SyntaxTrees, expression: ExpressionHandle) {
        if !self.has_uses.get() {
            return;
        }
        let ExpressionNode::Call(call) = trees.expressions.expression(expression) else {
            return;
        };
        if call.target_is_static
            && !call.receiver.is_valid()
            && call.machine_arguments.is_empty()
            && let [argument] = trees.expressions.expression_handles(call.arguments)
            && let Some(locator) = call.target.locator(trees)
            && locator.alias.is_some()
            && matches!(locator.declaration, "parameter" | "field" | "case_of")
            && let ExpressionNode::Name {
                members,
                application,
            } = trees.expressions.expression(*argument)
        {
            // Reuse the spelling recorded at the opening bar. The composed
            // call target belongs to the syntax page and can be rewound.
            let Some(alias) = self
                .alias_at(call.target.source_span().span.start)
                .filter(|alias| Some(*alias) == locator.alias)
            else {
                return;
            };
            let role = QualifierUse::Description(alias);
            self.mark(trees.expressions.identifier_path_members(*members), role);
            if let Some(application) = application {
                self.mark_operands(
                    trees,
                    TypeReferenceHandle::invalid(),
                    Some(application),
                    role,
                );
            }
            return;
        }
        if call.machine_arguments.is_empty() || !call.receiver.is_valid() {
            return;
        }
        let Some(operation) = BuildOperation::from_call_target(call.target.as_str(trees)) else {
            return;
        };
        if operation.uses_tests_facet() {
            if !trees
                .expressions
                .expression_handles(call.arguments)
                .is_empty()
            {
                return;
            }
            let is_tests_facet = match trees.expressions.expression(call.receiver) {
                ExpressionNode::Member(member_handle) => {
                    let member = trees.expressions.member(*member_handle);
                    member.case_variant.is_none() && member.member.as_str(trees) == "tests"
                }
                ExpressionNode::Name {
                    members,
                    application: None,
                } => {
                    let parts = trees.expressions.identifier_path_members(*members);
                    parts.len() >= 2
                        && parts
                            .last()
                            .is_some_and(|part| part.as_str(trees) == "tests")
                }
                ExpressionNode::Match(_)
                | ExpressionNode::Block(_)
                | ExpressionNode::SavedSubject(_)
                | ExpressionNode::ArrayLiteral(_)
                | ExpressionNode::Atomic(_)
                | ExpressionNode::Binary(_)
                | ExpressionNode::Boolean(_)
                | ExpressionNode::Cast(_)
                | ExpressionNode::Call(_)
                | ExpressionNode::Float(_)
                | ExpressionNode::UndeterminedNaN(_)
                | ExpressionNode::Indexed(_)
                | ExpressionNode::Integer(_)
                | ExpressionNode::Membership(_)
                | ExpressionNode::Borrow(_)
                | ExpressionNode::Name { .. }
                | ExpressionNode::Range(_)
                | ExpressionNode::RequirementBinding(_)
                | ExpressionNode::StructLiteral(_)
                | ExpressionNode::String(_)
                | ExpressionNode::Unary(_)
                | ExpressionNode::TypeExpression(_)
                | ExpressionNode::ZeroValue(_) => false,
            };
            if !is_tests_facet {
                return;
            }
        } else {
            if !call.target_is_static {
                return;
            }
            let ExpressionNode::Name {
                members,
                application: None,
            } = trees.expressions.expression(call.receiver)
            else {
                return;
            };
            let [owner] = trees.expressions.identifier_path_members(*members) else {
                return;
            };
            if owner.as_str(trees) != "Build" {
                return;
            }
        }
        if operation == BuildOperation::ServiceDescription {
            if let Some(argument) = call.machine_arguments.first() {
                self.mark_argument(trees, argument, QualifierUse::Service);
            }
            return;
        }
        if operation == BuildOperation::ProviderReadiness {
            for argument in call.machine_arguments.iter() {
                self.mark_argument(trees, argument, QualifierUse::Host);
            }
            return;
        }
        for (position, argument) in call.machine_arguments.iter().enumerate() {
            if operation.product_operand_role(position).is_some() {
                self.mark_argument(trees, argument, QualifierUse::Product);
            }
        }
    }

    fn mark_argument(
        &self,
        trees: &SyntaxTrees,
        argument: &StaticMachineArgument,
        role: QualifierUse<'source>,
    ) {
        self.mark(&argument.path, role);
        self.mark_operands(
            trees,
            argument.type_reference,
            argument.application.as_ref(),
            role,
        );
    }

    // Every descendant has the same role. Process type edges and scoped
    // applications in a single worklist so a long chain cannot recurse back
    // and forth between application and type visitors.
    fn mark_operands(
        &self,
        trees: &SyntaxTrees,
        reference: TypeReferenceHandle,
        application: Option<&std::sync::Arc<syntax_trees::expression::StaticSymbolApplication>>,
        role: QualifierUse<'source>,
    ) {
        use syntax_trees::types::FixedArrayLength;
        enum Operand {
            Type(TypeReferenceHandle),
            Application(std::sync::Arc<syntax_trees::expression::StaticSymbolApplication>),
        }
        thread_local! {
            static OPERANDS: RefCell<Vec<Operand>> = const { RefCell::new(Vec::new()) };
        }
        let enqueue = |argument: &StaticMachineArgument, pending: &mut Vec<Operand>| {
            self.mark(&argument.path, role);
            if argument.type_reference.is_valid() {
                pending.push(Operand::Type(argument.type_reference));
            }
            if let Some(application) = &argument.application {
                pending.push(Operand::Application(application.clone()));
            }
        };
        OPERANDS.with_borrow_mut(|pending| {
            debug_assert!(pending.is_empty());
            if reference.is_valid() {
                pending.push(Operand::Type(reference));
            }
            if let Some(application) = application {
                pending.push(Operand::Application(application.clone()));
            }
            while let Some(operand) = pending.pop() {
                let reference = match operand {
                    Operand::Application(application) => {
                        for argument in application.arguments.iter() {
                            enqueue(argument, pending);
                        }
                        if let Some(member) = trees.expressions.static_member(application.member) {
                            enqueue(member, pending);
                        }
                        continue;
                    }
                    Operand::Type(reference) if !reference.is_valid() => continue,
                    Operand::Type(reference) => reference,
                };
                match trees.type_references.type_reference(reference) {
                    TypeReferenceNode::Named(name) | TypeReferenceNode::SomeOpening(name) => {
                        self.mark(std::slice::from_ref(name), role);
                    }
                    TypeReferenceNode::Generic {
                        base_name,
                        arguments,
                        ..
                    } => {
                        self.mark(std::slice::from_ref(base_name), role);
                        for &argument in trees.type_references.type_reference_handles(*arguments) {
                            pending.push(Operand::Type(argument));
                        }
                    }
                    TypeReferenceNode::FixedArray {
                        element_type,
                        length,
                    } => {
                        pending.push(Operand::Type(*element_type));
                        if let FixedArrayLength::ConstParameter(name)
                        | FixedArrayLength::ConstCall(name) = length
                        {
                            self.mark(std::slice::from_ref(name), role);
                        }
                    }
                    TypeReferenceNode::Slice { element_type } => {
                        pending.push(Operand::Type(*element_type));
                    }
                    TypeReferenceNode::Reference { referee, .. } => {
                        pending.push(Operand::Type(*referee));
                    }
                    TypeReferenceNode::Constrained {
                        base_type,
                        constraints,
                    } => {
                        pending.push(Operand::Type(*base_type));
                        for domain in trees.type_references.constraints(*constraints) {
                            self.mark(std::slice::from_ref(&domain.name), role);
                            for &argument in trees
                                .type_references
                                .type_reference_handles(domain.arguments)
                            {
                                pending.push(Operand::Type(argument));
                            }
                        }
                    }
                    TypeReferenceNode::StaticSelection(argument)
                    | TypeReferenceNode::ConstructorCarrier(argument) => {
                        enqueue(argument, pending);
                    }
                    TypeReferenceNode::Callable { signature } => {
                        let signature = trees.items.state_signature(*signature);
                        for &parameter in trees.items.state_parameters(signature.parameters) {
                            let parameter = trees.items.state_parameter(parameter);
                            pending.push(Operand::Type(parameter.type_reference));
                        }
                        pending.push(Operand::Type(signature.return_type));
                        for &reach in trees
                            .type_references
                            .type_reference_handles(signature.service_reaches)
                        {
                            pending.push(Operand::Type(reach));
                        }
                        for &invoke in trees
                            .type_references
                            .type_reference_handles(signature.invokes)
                        {
                            pending.push(Operand::Type(invoke));
                        }
                    }
                    TypeReferenceNode::ConstExpression(_) | TypeReferenceNode::Unit => continue,
                }
            }
        });
    }

    pub(crate) fn take_occurrences(
        &self,
        trees: &SyntaxTrees,
        roots: &ParsedRootItems,
    ) -> Vec<(&'source str, syntax_trees::item::FileQualifier)> {
        let uses = self.uses.take();
        if uses.is_empty() {
            return Vec::new();
        }
        let mut needs_description_apis = false;
        let mut needs_root_operand_traits = false;
        for usage in uses.iter() {
            match usage.role {
                QualifierUse::Description(_) => needs_description_apis = true,
                QualifierUse::RootOperand(_) => needs_root_operand_traits = true,
                QualifierUse::Host | QualifierUse::Product | QualifierUse::Service => {}
            }
            if needs_description_apis && needs_root_operand_traits {
                break;
            }
        }
        let mut traits: Vec<&str> = Vec::new();
        let mut named_record = false;
        let mut description_apis: Vec<&str> = Vec::new();
        if needs_description_apis || needs_root_operand_traits {
            for root in &roots.items {
                match trees.root_item(*root) {
                    Item::Use(syntax_trees::item::UseItem {
                        root: Some(root),
                        components,
                        alias,
                        ..
                    }) if needs_description_apis
                        && root.as_str(trees) == "omega"
                        && trees
                            .items
                            .identifier_path_members(*components)
                            .iter()
                            .map(|part| part.as_str(trees))
                            .eq(["language", "core", "types", "reflect"]) =>
                    {
                        description_apis.push(alias.as_str(trees));
                    }
                    Item::Trait(schema) if needs_root_operand_traits => {
                        let name = schema.name.as_str(trees);
                        traits.push(name);
                        named_record |= name == "Build";
                    }
                    Item::Conformance(record) if needs_root_operand_traits => {
                        named_record |= record
                            .alias
                            .as_ref()
                            .is_some_and(|name| name.as_str(trees) == "Build");
                    }
                    Item::Capability(_)
                    | Item::Conformance(_)
                    | Item::Const(_)
                    | Item::Data(_)
                    | Item::Domain(_)
                    | Item::Measure(_)
                    | Item::Package(_)
                    | Item::Use(_)
                    | Item::Machine(_)
                    | Item::Trait(_)
                    | Item::TypeAlias(_) => {}
                }
            }
            if !description_apis.is_sorted() {
                description_apis.sort_unstable();
            }
            description_apis.dedup();
            if !traits.is_sorted() {
                traits.sort_unstable();
            }
            traits.dedup();
        }
        let mut rows: Vec<_> = uses
            .into_iter()
            .map(|usage| {
                use syntax_trees::item::FileQualifierRole;
                let role = match usage.role {
                    QualifierUse::Product => FileQualifierRole::Product,
                    QualifierUse::Host => FileQualifierRole::Code,
                    QualifierUse::Description(api)
                        if description_apis.binary_search(&api).is_ok() =>
                    {
                        FileQualifierRole::Description
                    }
                    QualifierUse::Description(_) => FileQualifierRole::Code,
                    QualifierUse::Service => FileQualifierRole::Description,
                    QualifierUse::RootOperand(schema) => {
                        if !named_record
                            && !schema_name(trees, schema)
                                .is_some_and(|name| traits.binary_search(&name).is_ok())
                        {
                            FileQualifierRole::Product
                        } else {
                            FileQualifierRole::Code
                        }
                    }
                };
                assert!(
                    !usage.declaration.is_empty(),
                    "a parsed file qualifier belongs to a declaration"
                );
                let qualifier = syntax_trees::item::FileQualifier {
                    declaration: usage.declaration,
                    in_machine_body: usage.in_machine_body,
                    offset: usage.offset,
                    role,
                };
                (usage.alias, qualifier)
            })
            .collect();
        // Occurrences are already in source order. Keep that order within each alias.
        if !rows.is_sorted_by_key(|&(alias, _)| alias) {
            rows.sort_unstable_by_key(|(alias, usage)| (*alias, usage.offset));
        }
        rows
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn revisited_qualifiers_keep_their_role_and_owner() {
        let qualifiers = FileQualifiers::default();
        let head = Identifier::new(
            "|data|::Item",
            source_text::SourceSpan::new(source_text::SourceId(1), Span::new(30, 42)),
        );
        qualifiers.record(30, "data");
        qualifiers.mark(&[head], QualifierUse::Product);
        qualifiers.close_declaration(
            Span::new(20, 50),
            Span::new(20, 25),
            Some(Span::new(28, 50)),
        );
        qualifiers.record(0, "describe");
        qualifiers.record(30, "data");
        qualifiers.close_declaration(Span::new(0, 50), Span::new(0, 50), None);

        assert_eq!(qualifiers.alias_at(0), Some("describe"));
        assert_eq!(qualifiers.alias_at(20), None);
        let uses = qualifiers.uses.borrow();
        assert_eq!(uses.len(), 2);
        assert_eq!(uses[1].offset, 30);
        assert_eq!(uses[1].declaration, Span::new(20, 25));
        assert!(uses[1].in_machine_body);
        assert!(matches!(uses[1].role, QualifierUse::Product));
    }
}
