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
    source: &'source str,
    names: std::cell::Cell<QualifierNames>,
    uses: RefCell<Vec<Occurrence>>, // Sorted by opening byte offset; parser lookahead can revisit a name, so its opening bar deduplicates occurrences.
    has_uses: std::cell::Cell<bool>, // Fast non-borrowing guard skipping `RefCell` + `partition_point` on files without `|alias|::`.
    packed_instruction: std::cell::Cell<Option<source_text::SourceSpan>>, // First `asm` instruction needing core's packed-integer contracts, if any.
}

/// Empty alias spans denote the implicit packed instruction import.
/// Written aliases always contain an identifier. No row borrows file text.
#[derive(Default)]
pub(crate) struct QualifierScratch {
    uses: Vec<Occurrence>,
    names: QualifierNames,
}

#[derive(Default)]
struct QualifierNames {
    traits: Vec<syntax_trees::item::ItemHandle>,
    description_apis: Vec<syntax_trees::item::ItemHandle>,
}

struct Occurrence {
    offset: usize, // Byte offset of the opening `|` in the source file.
    alias: Span,
    role: QualifierUse,
    declaration: Span, // Empty until `close_declaration` assigns the innermost enclosing declaration's nonempty span.
    in_machine_body: bool, // True only when `offset` falls inside that declaration's body span.
}

#[derive(Clone, Copy)]
enum QualifierUse {
    Host,
    Product,
    RootOperand(TypeReferenceHandle),
    Description(Span),
    Resolved(syntax_trees::item::FileQualifierRole),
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
    pub(crate) fn new(source: &'source str, scratch: QualifierScratch) -> Self {
        Self {
            source,
            uses: RefCell::new(scratch.uses),
            names: std::cell::Cell::new(scratch.names),
            ..Default::default()
        }
    }

    pub(crate) fn recycle(&self) -> QualifierScratch {
        let mut uses = self.uses.take();
        uses.clear();
        QualifierScratch {
            uses,
            names: self.names.take(),
        }
    }

    fn spelling(&self, alias: Span) -> &'source str {
        if alias.is_empty() {
            language_core::inline_assembly::PACKED_INTEGER_CONTRACTS_ALIAS
        } else {
            &self.source[alias.start..alias.end]
        }
    }

    pub(crate) fn record_packed_instruction(&self, site: source_text::SourceSpan) {
        if self.packed_instruction.get().is_none() {
            self.packed_instruction.set(Some(site));
        }
        // The desugared instruction names its contract through this alias.
        self.record(site.span.start, Span::default());
    }

    pub(crate) fn packed_instruction(&self) -> Option<source_text::SourceSpan> {
        self.packed_instruction.get()
    }

    #[inline(always)]
    pub(crate) fn has_uses(&self) -> bool {
        self.has_uses.get()
    }

    pub(crate) fn record(&self, offset: usize, alias: Span) {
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

    fn alias_at(&self, offset: usize) -> Option<Span> {
        let uses = self.uses.borrow();
        let slot = uses
            .binary_search_by_key(&offset, |usage| usage.offset)
            .ok()?;
        Some(uses[slot].alias)
    }

    fn mark(&self, path: &[Identifier], role: QualifierUse) {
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
                .filter(|alias| Some(self.spelling(*alias)) == locator.alias)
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
        role: QualifierUse,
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
        role: QualifierUse,
    ) {
        use syntax_trees::types::FixedArrayLength;
        type Operand = QualifierOperand;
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

    pub(crate) fn finalize(&self, trees: &SyntaxTrees, roots: &ParsedRootItems) {
        let mut uses = self.uses.borrow_mut();
        let mut needs_description_apis = false;
        let mut needs_root_operand_traits = false;
        for usage in uses.iter() {
            match usage.role {
                QualifierUse::Resolved(_) => unreachable!("already finalized"),
                QualifierUse::Description(_) => needs_description_apis = true,
                QualifierUse::RootOperand(_) => needs_root_operand_traits = true,
                QualifierUse::Host | QualifierUse::Product | QualifierUse::Service => {}
            }
            if needs_description_apis && needs_root_operand_traits {
                break;
            }
        }
        let mut names = self.names.take();
        let name = |handle: &syntax_trees::item::ItemHandle| {
            let item = trees.root_item(*handle);
            if let Item::Trait(schema) = item {
                schema.name.as_str(trees)
            } else if let Item::Use(import) = item {
                import.alias.as_str(trees)
            } else {
                unreachable!("only traits and imports contribute qualifier names")
            }
        };
        let mut named_record = false;
        if needs_description_apis || needs_root_operand_traits {
            for root in &roots.items {
                match trees.root_item(*root) {
                    Item::Use(syntax_trees::item::UseItem {
                        root: Some(package),
                        components,
                        ..
                    }) if needs_description_apis
                        && package.as_str(trees) == "omega"
                        && trees
                            .items
                            .identifier_path_members(*components)
                            .iter()
                            .map(|part| part.as_str(trees))
                            .eq(["language", "core", "types", "reflect"]) =>
                    {
                        names.description_apis.push(*root);
                    }
                    Item::Trait(schema) if needs_root_operand_traits => {
                        names.traits.push(*root);
                        named_record |= schema.name.as_str(trees) == "Build";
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
            for handles in [&mut names.description_apis, &mut names.traits] {
                if !handles.is_sorted_by_key(name) {
                    handles.sort_unstable_by_key(name);
                }
            }
        }
        for usage in uses.iter_mut() {
            use syntax_trees::item::FileQualifierRole;
            let role = match usage.role {
                QualifierUse::Resolved(_) => unreachable!("already finalized"),
                QualifierUse::Product => FileQualifierRole::Product,
                QualifierUse::Host => FileQualifierRole::Code,
                QualifierUse::Description(api)
                    if names
                        .description_apis
                        .binary_search_by_key(&self.spelling(api), name)
                        .is_ok() =>
                {
                    FileQualifierRole::Description
                }
                QualifierUse::Description(_) => FileQualifierRole::Code,
                QualifierUse::Service => FileQualifierRole::Description,
                QualifierUse::RootOperand(schema) => {
                    if !named_record
                        && !schema_name(trees, schema).is_some_and(|schema| {
                            names.traits.binary_search_by_key(&schema, name).is_ok()
                        })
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
            usage.role = QualifierUse::Resolved(role);
        }
        names.description_apis.clear();
        names.traits.clear();
        self.names.set(names);
        // Preserve source order within each alias without a second row column.
        if !uses.is_sorted_by_key(|usage| self.spelling(usage.alias)) {
            uses.sort_unstable_by_key(|usage| (self.spelling(usage.alias), usage.offset));
        }
    }

    pub(crate) fn occurrences(
        &self,
        name: &str,
    ) -> impl ExactSizeIterator<Item = syntax_trees::item::FileQualifier> + '_ {
        let uses = self.uses.borrow();
        let first = uses.partition_point(|usage| self.spelling(usage.alias) < name);
        let count = uses[first..].partition_point(|usage| self.spelling(usage.alias) == name);
        (first..first + count).map(move |index| {
            let usage = &uses[index];
            let QualifierUse::Resolved(role) = usage.role else {
                unreachable!("file import roles are finalized before publication")
            };
            syntax_trees::item::FileQualifier {
                declaration: usage.declaration,
                in_machine_body: usage.in_machine_body,
                offset: usage.offset,
                role,
            }
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn revisited_qualifiers_keep_their_role_and_owner() {
        let qualifiers = FileQualifiers::new("describe data", Default::default());
        let head = Identifier::new(
            "|data|::Item",
            source_text::SourceSpan::new(source_text::SourceId(1), Span::new(30, 42)),
        );
        qualifiers.record(30, Span::new(9, 13));
        qualifiers.mark(&[head], QualifierUse::Product);
        qualifiers.close_declaration(
            Span::new(20, 50),
            Span::new(20, 25),
            Some(Span::new(28, 50)),
        );
        qualifiers.record(0, Span::new(0, 8));
        qualifiers.record(30, Span::new(9, 13));
        qualifiers.close_declaration(Span::new(0, 50), Span::new(0, 50), None);

        assert_eq!(qualifiers.alias_at(0), Some(Span::new(0, 8)));
        assert_eq!(qualifiers.alias_at(20), None);
        let uses = qualifiers.uses.borrow();
        assert_eq!(uses.len(), 2);
        assert_eq!(uses[1].offset, 30);
        assert_eq!(uses[1].declaration, Span::new(20, 25));
        assert!(uses[1].in_machine_body);
        assert!(matches!(uses[1].role, QualifierUse::Product));
        let storage = uses.as_ptr();
        drop(uses);
        let next = FileQualifiers::new("next", qualifiers.recycle());
        assert!(!next.has_uses());
        next.record(0, Span::new(0, 4));
        assert_eq!(next.uses.borrow().as_ptr(), storage);
        assert_eq!(next.alias_at(30), None);
        assert!(matches!(next.uses.borrow()[0].role, QualifierUse::Host));
    }
}

enum QualifierOperand {
    Type(TypeReferenceHandle),
    Application(std::sync::Arc<syntax_trees::expression::StaticSymbolApplication>),
}

thread_local! {
    static OPERANDS: RefCell<Vec<QualifierOperand>> = const { RefCell::new(Vec::new()) };
}

pub(crate) fn purge_thread_local_scratch() {
    let _ = OPERANDS.try_with(|cell| {
        *cell.borrow_mut() = Vec::new();
    });
}
