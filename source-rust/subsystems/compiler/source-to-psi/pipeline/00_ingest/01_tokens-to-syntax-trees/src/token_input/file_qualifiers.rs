//! Track the context of each written file qualifier while parsing one file.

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
    // Parsing can visit a name more than once. Its opening bar identifies one occurrence.
    // Kept sorted by opening byte offset.
    uses: RefCell<Vec<Occurrence<'source>>>,
    // The first `asm` instruction that needs core's packed-integer contracts.
    packed_instruction: std::cell::Cell<Option<source_text::SourceSpan>>,
}

struct Occurrence<'source> {
    offset: usize,
    alias: &'source str,
    role: QualifierUse<'source>,
    // Written declaration names and root regions always have nonempty spans.
    declaration: Span,
    in_machine_body: bool,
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
        _ => None,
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
        } else if let Err(slot) = uses.binary_search_by_key(&offset, |usage| usage.offset) {
            uses.insert(slot, usage);
        }
    }

    /// Declarations are closed inside-out. A lexical child's uses already have an owner.
    pub(crate) fn close_declaration(&self, span: Span, owner: Span, body: Option<Span>) {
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
    pub(crate) fn mark_build_call(&self, trees: &SyntaxTrees, expression: ExpressionHandle) {
        if self.uses.borrow().is_empty() {
            return;
        }
        let ExpressionNode::Call(call) = trees.expressions.expression(expression) else {
            return;
        };
        if let Some((_, member)) = call
            .target
            .as_str(trees)
            .strip_prefix('|')
            .and_then(|path| path.split_once("|::"))
            && matches!(member, "parameter" | "field" | "case_of")
            && call.target_is_static
            && !call.receiver.is_valid()
            && call.machine_arguments.is_empty()
            && let [argument] = trees.expressions.expression_handles(call.arguments)
            && let ExpressionNode::Name {
                members,
                application,
            } = trees.expressions.expression(*argument)
        {
            // Reuse the spelling recorded at the opening bar. The composed
            // call target belongs to the syntax page and can be rewound.
            let Some(alias) = self.alias_at(call.target.source_span().span.start) else {
                return;
            };
            let role = QualifierUse::Description(alias);
            self.mark(trees.expressions.identifier_path_members(*members), role);
            if let Some(application) = application {
                self.mark_application(trees, application, role);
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
                ExpressionNode::Member(member) => {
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
                _ => false,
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
        for (position, argument) in call.machine_arguments.iter().enumerate() {
            if operation.product_operand_role(position).is_some() {
                self.mark_argument(trees, argument, QualifierUse::Product);
            }
        }
    }

    fn mark_application(
        &self,
        trees: &SyntaxTrees,
        application: &syntax_trees::expression::StaticSymbolApplication,
        role: QualifierUse<'source>,
    ) {
        for argument in &application.arguments {
            self.mark_argument(trees, argument, role);
        }
        if let Some(member) = trees.expressions.static_member(application.member) {
            self.mark_argument(trees, member, role);
        }
    }

    fn mark_argument(
        &self,
        trees: &SyntaxTrees,
        argument: &StaticMachineArgument,
        role: QualifierUse<'source>,
    ) {
        self.mark(&argument.path, role);
        if let Some(application) = &argument.application {
            self.mark_application(trees, application, role);
        }
        if argument.type_reference.is_valid() {
            self.mark_type_reference(trees, argument.type_reference, role);
        }
    }

    fn mark_type_reference(
        &self,
        trees: &SyntaxTrees,
        reference: TypeReferenceHandle,
        role: QualifierUse<'source>,
    ) {
        use syntax_trees::types::{FixedArrayLength, TypeConstraintNode};
        if !reference.is_valid() {
            return;
        }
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
                    self.mark_type_reference(trees, argument, role);
                }
            }
            TypeReferenceNode::FixedArray {
                element_type,
                length,
            } => {
                self.mark_type_reference(trees, *element_type, role);
                if let FixedArrayLength::ConstParameter(name) | FixedArrayLength::ConstCall(name) =
                    length
                {
                    self.mark(std::slice::from_ref(name), role);
                }
            }
            TypeReferenceNode::Slice { element_type } => {
                self.mark_type_reference(trees, *element_type, role);
            }
            TypeReferenceNode::Reference { referee, .. } => {
                self.mark_type_reference(trees, *referee, role);
            }
            TypeReferenceNode::Constrained {
                base_type,
                constraints,
            } => {
                self.mark_type_reference(trees, *base_type, role);
                for constraint in trees.type_references.constraints(*constraints) {
                    match constraint {
                        TypeConstraintNode::Named(name) => {
                            self.mark(std::slice::from_ref(name), role);
                        }
                        TypeConstraintNode::Domain(domain) => {
                            self.mark(std::slice::from_ref(&domain.name), role);
                            for &argument in trees
                                .type_references
                                .type_reference_handles(domain.arguments)
                            {
                                self.mark_type_reference(trees, argument, role);
                            }
                        }
                        TypeConstraintNode::ArithmeticDomain(_) => {}
                    }
                }
            }
            TypeReferenceNode::StaticSelection(argument)
            | TypeReferenceNode::ConstructorCarrier(argument) => {
                self.mark_argument(trees, argument, role);
            }
            TypeReferenceNode::Callable { signature } => {
                let signature = trees.items.state_signature(*signature);
                for &parameter in trees.items.state_parameters(signature.parameters) {
                    let parameter = trees.items.state_parameter(parameter);
                    self.mark_type_reference(trees, parameter.type_reference, role);
                }
                self.mark_type_reference(trees, signature.return_type, role);
                for &reach in trees
                    .type_references
                    .type_reference_handles(signature.service_reaches)
                {
                    self.mark_type_reference(trees, reach, role);
                }
                for &invoke in trees
                    .type_references
                    .type_reference_handles(signature.invokes)
                {
                    self.mark_type_reference(trees, invoke, role);
                }
            }
            TypeReferenceNode::ConstExpression(_) | TypeReferenceNode::Unit => {}
        }
    }

    pub(crate) fn occurrences(
        &self,
        trees: &SyntaxTrees,
        roots: &ParsedRootItems,
    ) -> Vec<(&'source str, Vec<syntax_trees::item::FileQualifier>)> {
        let uses = self.uses.borrow();
        if uses.is_empty() {
            return Vec::new();
        }
        let mut needs_description_apis = false;
        let mut needs_root_operand_traits = false;
        for usage in uses.iter() {
            match usage.role {
                QualifierUse::Description(_) => needs_description_apis = true,
                QualifierUse::RootOperand(_) => needs_root_operand_traits = true,
                _ => {}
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
                    _ => {}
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
        let mut alias_groups = FlatAliasQualifiers::new();
        for usage in uses.iter() {
            use syntax_trees::item::FileQualifierRole;
            let role = match usage.role {
                QualifierUse::Product => FileQualifierRole::Product,
                QualifierUse::Host => FileQualifierRole::Code,
                QualifierUse::Description(api) if description_apis.binary_search(&api).is_ok() => {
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
            alias_groups.push(usage.alias, qualifier);
        }
        alias_groups.into_sorted_vec()
    }
}

const FLAT_ALIAS_HASH_THRESHOLD: usize = 16;

struct FlatAliasQualifiers<'source> {
    entries: Vec<(&'source str, Vec<syntax_trees::item::FileQualifier>)>,
    buckets: Vec<usize>,
    last_slot: usize,
}

impl<'source> FlatAliasQualifiers<'source> {
    fn new() -> Self {
        Self {
            entries: Vec::new(),
            buckets: Vec::new(),
            last_slot: usize::MAX,
        }
    }

    fn hash_alias(alias: &str) -> usize {
        let mut hash: u64 = 0xcbf2_9ce4_8422_2325;
        for &byte in alias.as_bytes() {
            hash ^= u64::from(byte);
            hash = hash.wrapping_mul(0x0000_0100_0000_01b3);
        }
        (hash ^ (hash >> 32)) as usize
    }

    fn rebuild_buckets(&mut self, min_entries: usize) {
        let bucket_count = (min_entries.saturating_mul(2)).max(32).next_power_of_two();
        self.buckets.clear();
        self.buckets.resize(bucket_count, usize::MAX);
        let mask = bucket_count - 1;
        for (entry_index, &(alias, _)) in self.entries.iter().enumerate() {
            let mut bucket_index = Self::hash_alias(alias) & mask;
            while self.buckets[bucket_index] != usize::MAX {
                bucket_index = (bucket_index + 1) & mask;
            }
            self.buckets[bucket_index] = entry_index;
        }
    }

    fn push(&mut self, alias: &'source str, qualifier: syntax_trees::item::FileQualifier) {
        if self.last_slot < self.entries.len() && self.entries[self.last_slot].0 == alias {
            self.entries[self.last_slot].1.push(qualifier);
            return;
        }
        if self.buckets.is_empty() {
            match self.entries.last() {
                None => {
                    self.entries.push((alias, vec![qualifier]));
                    self.last_slot = 0;
                    return;
                }
                Some(&(last_alias, _)) if alias > last_alias => {
                    let new_slot = self.entries.len();
                    self.entries.push((alias, vec![qualifier]));
                    self.last_slot = new_slot;
                    return;
                }
                Some(&(last_alias, _)) if alias == last_alias => {
                    let last_index = self.entries.len() - 1;
                    self.entries[last_index].1.push(qualifier);
                    self.last_slot = last_index;
                    return;
                }
                Some(_) => {}
            }
            if self.entries.len() < FLAT_ALIAS_HASH_THRESHOLD {
                match self
                    .entries
                    .binary_search_by_key(&alias, |&(existing, _)| existing)
                {
                    Ok(slot) => {
                        self.entries[slot].1.push(qualifier);
                        self.last_slot = slot;
                    }
                    Err(slot) => {
                        self.entries.insert(slot, (alias, vec![qualifier]));
                        self.last_slot = slot;
                    }
                }
                return;
            }
            self.rebuild_buckets(self.entries.len() + 1);
        } else if (self.entries.len() + 1) * 2 > self.buckets.len() {
            self.rebuild_buckets(self.entries.len() + 1);
        }

        let mask = self.buckets.len() - 1;
        let mut bucket_index = Self::hash_alias(alias) & mask;
        loop {
            let entry_index = self.buckets[bucket_index];
            if entry_index == usize::MAX {
                let new_index = self.entries.len();
                self.entries.push((alias, vec![qualifier]));
                self.buckets[bucket_index] = new_index;
                self.last_slot = new_index;
                return;
            }
            if self.entries[entry_index].0 == alias {
                self.entries[entry_index].1.push(qualifier);
                self.last_slot = entry_index;
                return;
            }
            bucket_index = (bucket_index + 1) & mask;
        }
    }

    fn into_sorted_vec(mut self) -> Vec<(&'source str, Vec<syntax_trees::item::FileQualifier>)> {
        if !self.entries.is_sorted_by_key(|&(alias, _)| alias) {
            self.entries.sort_unstable_by_key(|&(alias, _)| alias);
        }
        self.entries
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
