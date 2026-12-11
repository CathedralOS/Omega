//! Track the context of each written file qualifier while parsing one file.

use language_core::build_operations::BuildOperation;
use std::cell::RefCell;
use syntax_trees::expression::{ExpressionHandle, ExpressionNode, StaticMachineArgument};
use syntax_trees::identifier::Identifier;
use syntax_trees::item::{GenericConformanceBound, Item, TypeParameter, TypeParameterKind};
use syntax_trees::types::TypeReferenceNode;
use syntax_trees::{ParsedRootItems, SyntaxTrees};

#[derive(Default)]
pub(crate) struct FileQualifiers<'source> {
    // Parsing can visit a name more than once. Its opening bar identifies one occurrence.
    // Kept sorted by opening byte offset.
    uses: RefCell<Vec<(usize, Occurrence<'source>)>>,
    // The first `asm` instruction that needs core's packed-integer contracts.
    packed_instruction: std::cell::Cell<Option<source_text::SourceSpan>>,
}

struct Occurrence<'source> {
    alias: &'source str,
    role: QualifierUse,
    declaration: Option<source_text::Span>,
    in_machine_body: bool,
}

#[derive(Clone)]
enum QualifierUse {
    Host,
    Product,
    RootOperand(Option<String>),
    Description(String),
    /// `Build::service`'s operand: an ordinary Build reference when the Build
    /// is supplied that file, otherwise a Product reference resolved once the
    /// product's dependencies are admitted.
    Service,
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

    pub(crate) fn record(&self, start: usize, alias: &'source str) {
        let mut uses = self.uses.borrow_mut();
        if uses.last().is_none_or(|&(offset, _)| start > offset) {
            uses.push((
                start,
                Occurrence {
                    alias,
                    role: QualifierUse::Host,
                    declaration: None,
                    in_machine_body: false,
                },
            ));
            return;
        }
        if let Err(slot) = uses.binary_search_by_key(&start, |&(offset, _)| offset) {
            uses.insert(
                slot,
                (
                    start,
                    Occurrence {
                        alias,
                        role: QualifierUse::Host,
                        declaration: None,
                        in_machine_body: false,
                    },
                ),
            );
        }
    }

    /// Declarations are closed inside-out. A lexical child's uses already have an owner.
    pub(crate) fn close_declaration(
        &self,
        span: source_text::Span,
        owner: source_text::Span,
        body: Option<source_text::Span>,
    ) {
        let mut uses = self.uses.borrow_mut();
        if uses.is_empty() {
            return;
        }
        let start_index = uses.partition_point(|&(offset, _)| offset < span.start);
        for (offset, usage) in &mut uses[start_index..] {
            if *offset >= span.end {
                break;
            }
            if usage.declaration.is_none() {
                usage.declaration = Some(owner);
                usage.in_machine_body =
                    body.is_some_and(|body| (body.start..body.end).contains(offset));
            }
        }
    }

    fn mark(&self, path: &[Identifier], role: &QualifierUse) {
        let Some(head) = path.first() else {
            return;
        };
        let mut uses = self.uses.borrow_mut();
        if uses.is_empty() {
            return;
        }
        if let Ok(slot) =
            uses.binary_search_by_key(&head.source_span().span.start, |&(offset, _)| offset)
        {
            uses[slot].1.role = role.clone();
        }
    }

    pub(crate) fn mark_root_operand(&self, path: &[Identifier]) {
        self.mark(path, &QualifierUse::RootOperand(None));
    }

    /// After a machine body closes, its inner machines already recorded their own binders.
    pub(crate) fn record_build_binder(
        &self,
        trees: &SyntaxTrees,
        body: source_text::Span,
        binders: arena::HandleSpan<TypeParameter>,
        bounds: &[GenericConformanceBound],
    ) {
        let has_unresolved_root_operand = {
            let uses = self.uses.borrow();
            if uses.is_empty() {
                false
            } else {
                let start_index = uses.partition_point(|&(offset, _)| offset < body.start);
                uses[start_index..]
                    .iter()
                    .take_while(|&&(offset, _)| offset < body.end)
                    .any(|(_, usage)| matches!(usage.role, QualifierUse::RootOperand(None)))
            }
        };
        if !has_unresolved_root_operand {
            return;
        }
        let explicit = bounds
            .iter()
            .any(|bound| bound.binder.as_str(trees) == "Build");
        let schema = trees
            .items
            .type_parameters(binders)
            .iter()
            .find_map(|parameter| {
                if parameter.name.as_str(trees) == "Build"
                    && let TypeParameterKind::Const { type_reference } = parameter.kind
                {
                    match trees.type_references.type_reference(type_reference) {
                        TypeReferenceNode::Named(name)
                        | TypeReferenceNode::Generic {
                            base_name: name, ..
                        } => Some(name.as_str(trees)),
                        _ => None,
                    }
                } else {
                    None
                }
            });
        if explicit || schema.is_some() {
            let mut uses = self.uses.borrow_mut();
            let start_index = uses.partition_point(|&(offset, _)| offset < body.start);
            for (offset, usage) in &mut uses[start_index..] {
                if *offset >= body.end {
                    break;
                }
                let role = &mut usage.role;
                if matches!(role, QualifierUse::RootOperand(None)) {
                    *role = if explicit {
                        QualifierUse::Host
                    } else {
                        QualifierUse::RootOperand(schema.map(str::to_owned))
                    };
                }
            }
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
        if let Some((alias, member)) = call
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
            let role = QualifierUse::Description(alias.to_owned());
            self.mark(trees.expressions.identifier_path_members(*members), &role);
            if let Some(application) = application {
                self.mark_application(trees, application, &role);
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
                self.mark_argument(trees, argument, &QualifierUse::Service);
            }
            return;
        }
        for (position, argument) in call.machine_arguments.iter().enumerate() {
            if operation.product_operand_role(position).is_some() {
                self.mark_argument(trees, argument, &QualifierUse::Product);
            }
        }
    }

    fn mark_application(
        &self,
        trees: &SyntaxTrees,
        application: &syntax_trees::expression::StaticSymbolApplication,
        role: &QualifierUse,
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
        role: &QualifierUse,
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
        reference: syntax_trees::types::TypeReferenceHandle,
        role: &QualifierUse,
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
        let mut aliases: Vec<(&'source str, Vec<syntax_trees::item::FileQualifier>)> = Vec::new();
        let uses = self.uses.borrow();
        if uses.is_empty() {
            return aliases;
        }
        let mut needs_description_apis = false;
        let mut needs_root_operand_traits = false;
        for (_, usage) in uses.iter() {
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
                        let name = alias.as_str(trees);
                        if let Err(slot) = description_apis.binary_search(&name) {
                            description_apis.insert(slot, name);
                        }
                    }
                    Item::Trait(schema) if needs_root_operand_traits => {
                        let name = schema.name.as_str(trees);
                        if let Err(slot) = traits.binary_search(&name) {
                            traits.insert(slot, name);
                        }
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
        }
        for &(offset, ref usage) in uses.iter() {
            use syntax_trees::item::FileQualifierRole;
            let role = match &usage.role {
                QualifierUse::Product => FileQualifierRole::Product,
                QualifierUse::Host => FileQualifierRole::Code,
                QualifierUse::Description(api)
                    if description_apis.binary_search(&api.as_str()).is_ok() =>
                {
                    FileQualifierRole::Description
                }
                QualifierUse::Description(_) => FileQualifierRole::Code,
                QualifierUse::Service => FileQualifierRole::Description,
                QualifierUse::RootOperand(schema) => {
                    if !named_record
                        && !schema
                            .as_deref()
                            .is_some_and(|name| traits.binary_search(&name).is_ok())
                    {
                        FileQualifierRole::Product
                    } else {
                        FileQualifierRole::Code
                    }
                }
            };
            let qualifier = syntax_trees::item::FileQualifier {
                declaration: usage
                    .declaration
                    .expect("a parsed file qualifier belongs to a declaration"),
                in_machine_body: usage.in_machine_body,
                offset,
                role,
            };
            match aliases.binary_search_by_key(&usage.alias, |&(alias, _)| alias) {
                Ok(slot) => aliases[slot].1.push(qualifier),
                Err(slot) => aliases.insert(slot, (usage.alias, vec![qualifier])),
            }
        }
        aliases
    }
}
