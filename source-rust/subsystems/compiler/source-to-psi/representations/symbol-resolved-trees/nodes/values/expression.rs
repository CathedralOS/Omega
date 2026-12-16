pub(crate) mod display;
pub(crate) mod static_members;
pub(crate) mod symbol_copies;
pub(crate) mod table_copies;
pub(crate) use table_copies::ExpressionSource;
#[cfg(test)]
pub(crate) mod tests;

pub use display::display_name_path;
pub use numeric_literals::FloatLiteral;

use crate::declaration_selection::AuthoredDeclarationSelectionExposure;
use crate::source_resolved::AuthoredDeclarationSelectionOccurrenceId;
use crate::source_resolved::name::DiagnosticName;
use crate::source_selections::CompilerDerivedSelectionPartition;
use arena::{Handle, HandleSpan, RetainedArena};
use numeric_literals::IntegerLiteral;
use source_text::SourceSpan;
use std::sync::Arc;
use symbols::SymbolHandle;

pub type ExpressionHandle = Handle<ExpressionNode>;

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, record_storage::Record)]
struct StoredAuthoredSelectionOccurrenceId(Option<AuthoredDeclarationSelectionOccurrenceId>);

impl StoredAuthoredSelectionOccurrenceId {
    fn new(occurrence: AuthoredDeclarationSelectionOccurrenceId) -> Self {
        Self(Some(occurrence))
    }

    fn occurrence(self) -> AuthoredDeclarationSelectionOccurrenceId {
        self.0
            .expect("expression occurrence spans cannot contain the arena dummy sentinel")
    }
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct ExpressionTable {
    nodes: ExpressionNodeStorage,
    spans: ExpressionSpanStorage,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
struct ExpressionMetadata {
    source_spans: Vec<SourceSpan>,
    unresolved_names: Vec<crate::source_symbols::UnresolvedName>,
    materialization_sources: Vec<ExpressionHandle>,

    authored_expression_exposures: Vec<Option<AuthoredDeclarationSelectionExposure>>,
    compiler_selection_partitions: Vec<Option<CompilerDerivedSelectionPartition>>,
    authored_selection_occurrences: Vec<HandleSpan<StoredAuthoredSelectionOccurrenceId>>,
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
struct ExpressionNodeStorage {
    expressions: RetainedArena<ExpressionNode>,
    metadata: Arc<ExpressionMetadata>,
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
struct ExpressionSpanStorage {
    expression_handles: RetainedArena<ExpressionHandle>,
    name_path_members: RetainedArena<DiagnosticName>,
    name_path_member_symbols: RetainedArena<SymbolHandle>,
    struct_fields: RetainedArena<TableStructLiteralField>,
    match_arms: RetainedArena<TableMatchArm>,
    match_patterns: RetainedArena<MatchPattern>,
    match_capture_handles: RetainedArena<Handle<MatchSubjectCapture>>,
    match_fields: RetainedArena<TableMatchField>,
    match_subjects: RetainedArena<MatchSubjectCapture>,
    static_members: RetainedArena<StaticMachineArgument>,
    match_proof_selectors: RetainedArena<crate::source_resolved::statement::OutcomeProofSelector>,
    authored_selection_occurrence_ids: RetainedArena<StoredAuthoredSelectionOccurrenceId>,
}

pub(crate) struct PreparedStaticArgumentRebase {
    arguments: Box<[StaticMachineArgument]>,
    members: Vec<(Handle<StaticMachineArgument>, StaticMachineArgument)>,
}

pub(crate) struct PreparedExpressionSelectionRebase {
    remapped: Vec<(usize, Vec<AuthoredDeclarationSelectionOccurrenceId>)>,
    arguments: Vec<(
        ExpressionHandle,
        Option<Handle<StaticMachineArgument>>,
        PreparedStaticArgumentRebase,
    )>,
}

macro_rules! expression_node_accessors {
    ($($(#[$doc:meta])* $name:ident($variant:ident) -> $node_type:ty;)*) => {
        $(
            $(#[$doc])*
            pub fn $name(&self, handle: ExpressionHandle) -> Option<&$node_type> {
                match self.expression(handle) {
                    ExpressionNode::$variant(node) => Some(node),
                    _ => None,
                }
            }
        )*
    };
}

impl ExpressionTable {
    /// Pre-size the expression arena and its aligned metadata vectors before
    /// bulk lowering so resolution avoids repeated early `Vec` growth.
    pub fn reserve(&mut self, expressions: usize) {
        self.nodes.expressions.reserve(expressions);
        let metadata = Arc::make_mut(&mut self.nodes.metadata);
        metadata.source_spans.reserve(expressions);
        metadata.unresolved_names.reserve(expressions);
        metadata.materialization_sources.reserve(expressions);
        metadata.authored_expression_exposures.reserve(expressions);
        metadata.compiler_selection_partitions.reserve(expressions);
        metadata.authored_selection_occurrences.reserve(expressions);
        self.spans.expression_handles.reserve(expressions / 2);
        self.spans.name_path_members.reserve(expressions / 2);
        self.spans.name_path_member_symbols.reserve(expressions / 2);
    }

    pub fn insert_static_member(
        &mut self,
        member: StaticMachineArgument,
    ) -> Handle<StaticMachineArgument> {
        self.spans.static_members.insert(member)
    }

    pub fn static_member(
        &self,
        member: Handle<StaticMachineArgument>,
    ) -> Option<&StaticMachineArgument> {
        self.spans
            .static_members
            .is_valid(member)
            .then(|| self.spans.static_members.get(member))
    }

    pub fn static_member_mut(
        &mut self,
        member: Handle<StaticMachineArgument>,
    ) -> Option<&mut StaticMachineArgument> {
        if self.spans.static_members.is_valid(member) {
            Some(self.spans.static_members.get_mut(member))
        } else {
            None
        }
    }

    pub fn insert_match_patterns(
        &mut self,
        patterns: impl IntoIterator<Item = MatchPattern>,
    ) -> HandleSpan<MatchPattern> {
        self.spans.match_patterns.insert_many(patterns)
    }

    pub fn match_patterns(&self, patterns: HandleSpan<MatchPattern>) -> &[MatchPattern] {
        self.spans.match_patterns.span_or_empty(patterns)
    }

    pub fn insert_match_captures(
        &mut self,
        captures: impl IntoIterator<Item = Handle<MatchSubjectCapture>>,
    ) -> HandleSpan<Handle<MatchSubjectCapture>> {
        self.spans.match_capture_handles.insert_many(captures)
    }

    pub fn match_captures(&self, dispatch: TableMatchExpression) -> &[Handle<MatchSubjectCapture>] {
        self.spans
            .match_capture_handles
            .span_or_empty(dispatch.subjects)
    }

    pub fn insert_match_arms(
        &mut self,
        arms: impl IntoIterator<Item = TableMatchArm>,
    ) -> HandleSpan<TableMatchArm> {
        self.spans.match_arms.insert_many(arms)
    }

    pub fn match_arms(&self, arms: HandleSpan<TableMatchArm>) -> &[TableMatchArm] {
        self.spans.match_arms.span_or_empty(arms)
    }

    pub fn match_arm_mut(&mut self, arm: Handle<TableMatchArm>) -> &mut TableMatchArm {
        self.spans.match_arms.get_mut(arm)
    }

    pub fn insert_match_fields(
        &mut self,
        fields: impl IntoIterator<Item = TableMatchField>,
    ) -> HandleSpan<TableMatchField> {
        self.spans.match_fields.insert_many(fields)
    }

    pub fn match_fields(&self, fields: HandleSpan<TableMatchField>) -> &[TableMatchField] {
        self.spans.match_fields.span_or_empty(fields)
    }

    pub fn match_subject_values(
        &self,
        dispatch: TableMatchExpression,
    ) -> impl Iterator<Item = ExpressionHandle> + '_ {
        self.match_captures(dispatch)
            .iter()
            .map(|&capture| self.match_subject(capture).subject)
    }

    pub fn match_row_dependencies(
        &self,
        arm: &TableMatchArm,
    ) -> impl Iterator<Item = ExpressionHandle> + '_ {
        self.match_patterns(arm.patterns)
            .iter()
            .flat_map(|&pattern| self.match_pattern_dependencies(pattern))
            .chain(arm.guard.is_valid().then_some(arm.guard))
    }

    pub fn match_pattern_dependencies(
        &self,
        pattern: MatchPattern,
    ) -> impl Iterator<Item = ExpressionHandle> + '_ {
        // Resolution combines field equalities and the authored guard into
        // condition. Traverse that graph once, not its retained source fields too.
        let roots = match pattern {
            MatchPattern::Value(value) => [value, ExpressionHandle::invalid()],
            MatchPattern::Destructure(pattern) => [pattern.head, pattern.condition],
            MatchPattern::Wildcard => [ExpressionHandle::invalid(); 2],
        };
        roots.into_iter().filter(|root| root.is_valid())
    }

    pub fn match_field_mut(&mut self, field: Handle<TableMatchField>) -> &mut TableMatchField {
        self.spans.match_fields.get_mut(field)
    }

    pub fn insert_match_subject(
        &mut self,
        subject: ExpressionHandle,
    ) -> Handle<MatchSubjectCapture> {
        self.spans.match_subjects.insert(MatchSubjectCapture {
            purpose: SubjectCapturePurpose::Match,
            subject,
        })
    }

    pub fn insert_transition_subject(
        &mut self,
        subject: ExpressionHandle,
    ) -> Handle<MatchSubjectCapture> {
        self.spans.match_subjects.insert(MatchSubjectCapture {
            purpose: SubjectCapturePurpose::Transition,
            subject,
        })
    }

    pub fn match_subject(&self, capture: Handle<MatchSubjectCapture>) -> &MatchSubjectCapture {
        self.spans.match_subjects.get(capture)
    }

    pub fn insert_match_proof_selectors(
        &mut self,
        selectors: impl IntoIterator<Item = crate::source_resolved::statement::OutcomeProofSelector>,
    ) -> HandleSpan<crate::source_resolved::statement::OutcomeProofSelector> {
        self.spans.match_proof_selectors.insert_many(selectors)
    }

    pub fn match_proof_selectors(
        &self,
        selectors: HandleSpan<crate::source_resolved::statement::OutcomeProofSelector>,
    ) -> &[crate::source_resolved::statement::OutcomeProofSelector] {
        self.spans.match_proof_selectors.span_or_empty(selectors)
    }

    pub fn new() -> Self {
        Self {
            nodes: ExpressionNodeStorage {
                expressions: RetainedArena::new(),
                metadata: Arc::new(ExpressionMetadata::default()),
            },
            spans: ExpressionSpanStorage {
                expression_handles: RetainedArena::new(),
                name_path_members: RetainedArena::new(),
                name_path_member_symbols: RetainedArena::new(),
                struct_fields: RetainedArena::new(),
                match_arms: RetainedArena::new(),
                match_patterns: RetainedArena::new(),
                match_capture_handles: RetainedArena::new(),
                match_fields: RetainedArena::new(),
                match_subjects: RetainedArena::new(),
                static_members: RetainedArena::new(),
                match_proof_selectors: RetainedArena::new(),
                authored_selection_occurrence_ids: RetainedArena::new(),
            },
        }
    }

    pub fn clear(&mut self) {
        self.nodes.expressions.retire_all_retain_capacity();
        let metadata = Arc::make_mut(&mut self.nodes.metadata);
        metadata.source_spans.clear();
        metadata.unresolved_names.clear();
        metadata.materialization_sources.clear();
        metadata.authored_expression_exposures.clear();
        metadata.compiler_selection_partitions.clear();
        metadata.authored_selection_occurrences.clear();
        self.spans.expression_handles.retire_all_retain_capacity();
        self.spans.name_path_members.retire_all_retain_capacity();
        self.spans
            .name_path_member_symbols
            .retire_all_retain_capacity();
        self.spans.struct_fields.retire_all_retain_capacity();
        self.spans.match_arms.retire_all_retain_capacity();
        self.spans.match_fields.retire_all_retain_capacity();
        self.spans.match_subjects.retire_all_retain_capacity();
        self.spans.static_members.retire_all_retain_capacity();
        self.spans
            .match_proof_selectors
            .retire_all_retain_capacity();
        self.spans
            .authored_selection_occurrence_ids
            .retire_all_retain_capacity();
    }

    pub fn insert(&mut self, expression: ExpressionNode) -> ExpressionHandle {
        let handle = self.nodes.expressions.insert(expression);
        let metadata = Arc::make_mut(&mut self.nodes.metadata);
        metadata.source_spans.push(SourceSpan::default());
        metadata.unresolved_names.push(Default::default());
        metadata
            .materialization_sources
            .push(ExpressionHandle::invalid());
        metadata.authored_expression_exposures.push(None);
        metadata.compiler_selection_partitions.push(None);
        metadata
            .authored_selection_occurrences
            .push(HandleSpan::empty());
        debug_assert_eq!(source_span_index(handle), metadata.source_spans.len() - 1);
        debug_assert_eq!(
            source_span_index(handle),
            metadata.authored_expression_exposures.len() - 1
        );
        debug_assert_eq!(
            source_span_index(handle),
            metadata.compiler_selection_partitions.len() - 1
        );
        debug_assert_eq!(
            source_span_index(handle),
            metadata.authored_selection_occurrences.len() - 1
        );
        handle
    }

    pub fn materialization_source(&self, handle: ExpressionHandle) -> ExpressionHandle {
        self.nodes
            .metadata
            .materialization_sources
            .get(source_span_index(handle))
            .copied()
            .unwrap_or_default()
    }

    pub fn retain_materialization_source(
        &mut self,
        value: ExpressionHandle,
        authored: ExpressionHandle,
    ) {
        assert!(value.is_valid() && authored.is_valid() && value != authored);
        assert!(!self.materialization_source(value).is_valid());
        Arc::make_mut(&mut self.nodes.metadata).materialization_sources[source_span_index(value)] =
            authored;
    }

    pub fn source_span(&self, handle: ExpressionHandle) -> SourceSpan {
        self.nodes.metadata.source_spans[source_span_index(handle)]
    }

    /// Resolution's outcome for this exact occurrence, not another source's name.
    pub fn unresolved_name(
        &self,
        handle: ExpressionHandle,
    ) -> crate::source_symbols::UnresolvedName {
        if !self.nodes.expressions.is_valid(handle) {
            return Default::default();
        }
        self.nodes.metadata.unresolved_names[source_span_index(handle)]
    }

    pub fn set_unresolved_name(
        &mut self,
        handle: ExpressionHandle,
        outcome: crate::source_symbols::UnresolvedName,
    ) {
        Arc::make_mut(&mut self.nodes.metadata).unresolved_names[source_span_index(handle)] =
            outcome;
    }

    pub fn set_source_span(&mut self, handle: ExpressionHandle, source_span: SourceSpan) {
        Arc::make_mut(&mut self.nodes.metadata).source_spans[source_span_index(handle)] =
            source_span;
    }

    pub fn authored_expression_exposure(
        &self,
        handle: ExpressionHandle,
    ) -> Option<AuthoredDeclarationSelectionExposure> {
        self.nodes.metadata.authored_expression_exposures[source_span_index(handle)]
    }

    pub fn set_authored_expression_exposure(
        &mut self,
        handle: ExpressionHandle,
        exposure: AuthoredDeclarationSelectionExposure,
    ) {
        let slot = &mut Arc::make_mut(&mut self.nodes.metadata).authored_expression_exposures
            [source_span_index(handle)];
        if let Some(existing) = *slot {
            assert_eq!(
                existing, exposure,
                "one expression handle cannot represent two authored visibility positions"
            );
        }
        *slot = Some(exposure);
    }

    pub fn compiler_selection_partition(
        &self,
        handle: ExpressionHandle,
    ) -> Option<CompilerDerivedSelectionPartition> {
        self.nodes.metadata.compiler_selection_partitions[source_span_index(handle)]
    }

    pub fn set_compiler_selection_partition(
        &mut self,
        handle: ExpressionHandle,
        partition: CompilerDerivedSelectionPartition,
    ) {
        let slot = &mut Arc::make_mut(&mut self.nodes.metadata).compiler_selection_partitions
            [source_span_index(handle)];
        if let Some(existing) = *slot {
            assert_eq!(
                existing, partition,
                "one expression handle cannot belong to two compiler selection partitions"
            );
        }
        *slot = Some(partition);
    }

    pub fn attach_authored_selection_occurrences(
        &mut self,
        handle: ExpressionHandle,
        occurrences: impl IntoIterator<Item = AuthoredDeclarationSelectionOccurrenceId>,
    ) {
        let mut combined: Option<Vec<AuthoredDeclarationSelectionOccurrenceId>> = None;
        let mut existing_slots: Option<Box<[Option<usize>]>> = None;
        let mut combined_slots: Option<Box<[Option<usize>]>> = None;
        let existing_span =
            self.nodes.metadata.authored_selection_occurrences[source_span_index(handle)];
        for occurrence in occurrences {
            if let Some(combined) = &mut combined {
                push_unique_occurrence(combined, &mut combined_slots, occurrence);
            } else {
                let existing = self
                    .spans
                    .authored_selection_occurrence_ids
                    .span_or_empty(existing_span);
                let already_present = if existing.len() > EXPRESSION_INLINE_DEDUP_LIMIT {
                    let slots = existing_slots
                        .get_or_insert_with(|| build_stored_occurrence_slots(existing));
                    stored_occurrence_slots_contains(existing, slots, occurrence)
                } else {
                    existing
                        .iter()
                        .any(|stored| stored.occurrence() == occurrence)
                };
                if already_present {
                    continue;
                }
                let mut next = Vec::with_capacity(existing.len() + 1);
                next.extend(existing.iter().map(|stored| stored.occurrence()));
                next.push(occurrence);
                if next.len() > EXPRESSION_INLINE_DEDUP_LIMIT {
                    combined_slots = Some(build_occurrence_slots(&next));
                }
                combined = Some(next);
            }
        }
        let Some(combined) = combined else {
            return;
        };

        Arc::make_mut(&mut self.nodes.metadata).authored_selection_occurrences
            [source_span_index(handle)] = self.spans.authored_selection_occurrence_ids.insert_many(
            combined
                .into_iter()
                .map(StoredAuthoredSelectionOccurrenceId::new),
        );
    }

    pub fn replace_authored_selection_occurrences(
        &mut self,
        handle: ExpressionHandle,
        occurrences: impl IntoIterator<Item = AuthoredDeclarationSelectionOccurrenceId>,
    ) {
        let mut unique = Vec::new();
        let mut slots: Option<Box<[Option<usize>]>> = None;
        for occurrence in occurrences {
            push_unique_occurrence(&mut unique, &mut slots, occurrence);
        }
        Arc::make_mut(&mut self.nodes.metadata).authored_selection_occurrences
            [source_span_index(handle)] = self.spans.authored_selection_occurrence_ids.insert_many(
            unique
                .into_iter()
                .map(StoredAuthoredSelectionOccurrenceId::new),
        );
    }

    pub fn authored_selection_occurrences(
        &self,
        handle: ExpressionHandle,
    ) -> impl ExactSizeIterator<Item = AuthoredDeclarationSelectionOccurrenceId> + '_ {
        self.spans
            .authored_selection_occurrence_ids
            .span_or_empty(
                self.nodes.metadata.authored_selection_occurrences[source_span_index(handle)],
            )
            .iter()
            .copied()
            .map(StoredAuthoredSelectionOccurrenceId::occurrence)
    }

    /// Validates static arguments without allocating or cloning, returning
    /// `Ok(true)` if any occurrence shifts under `remap` and `Ok(false)` if
    /// every occurrence stays identical.
    pub(crate) fn validate_static_argument_remap(
        &self,
        arguments: &[StaticMachineArgument],
        remap: impl Fn(
            AuthoredDeclarationSelectionOccurrenceId,
        ) -> Option<AuthoredDeclarationSelectionOccurrenceId>,
    ) -> Result<bool, ()> {
        fn visit_argument(
            table: &ExpressionTable,
            value: &StaticMachineArgument,
            remap: &impl Fn(
                AuthoredDeclarationSelectionOccurrenceId,
            ) -> Option<AuthoredDeclarationSelectionOccurrenceId>,
            visited: &mut arena::HandleSet<StaticMachineArgument>,
            active: &mut Vec<Handle<StaticMachineArgument>>,
        ) -> Result<bool, ()> {
            let mut changed = false;
            if let Some(occurrence) = value.authored_selection {
                let rebased = remap(occurrence).ok_or(())?;
                if rebased != occurrence {
                    changed = true;
                }
            }
            if let Some(application) = &value.application {
                for child in &application.arguments {
                    if visit_argument(table, child, remap, visited, active)? {
                        changed = true;
                    }
                }
                let handle = application.member;
                if handle.is_valid() && !visited.contains(&handle) {
                    if active.contains(&handle) {
                        return Err(());
                    }
                    active.push(handle);
                    let child = table.static_member(handle).ok_or(())?;
                    if visit_argument(table, child, remap, visited, active)? {
                        changed = true;
                    }
                    active.pop();
                    visited.insert(handle);
                }
            }
            Ok(changed)
        }
        let mut visited = arena::HandleSet::new();
        let mut active = Vec::new();
        let mut changed = false;
        for value in arguments {
            if visit_argument(self, value, &remap, &mut visited, &mut active)? {
                changed = true;
            }
        }
        Ok(changed)
    }

    pub(crate) fn prepare_static_argument_remap(
        &self,
        arguments: &[StaticMachineArgument],
        remap: impl Fn(
            AuthoredDeclarationSelectionOccurrenceId,
        ) -> Option<AuthoredDeclarationSelectionOccurrenceId>,
    ) -> Result<PreparedStaticArgumentRebase, ()> {
        fn argument(
            table: &ExpressionTable,
            value: &mut StaticMachineArgument,
            remap: &impl Fn(
                AuthoredDeclarationSelectionOccurrenceId,
            ) -> Option<AuthoredDeclarationSelectionOccurrenceId>,
            members: &mut Vec<(Handle<StaticMachineArgument>, StaticMachineArgument)>,
            active: &mut Vec<Handle<StaticMachineArgument>>,
        ) -> Result<(), ()> {
            if let Some(occurrence) = value.authored_selection {
                value.authored_selection = Some(remap(occurrence).ok_or(())?);
            }
            if let Some(application) = &mut value.application {
                for child in &mut application.arguments {
                    argument(table, child, remap, members, active)?;
                }
                let handle = application.member;
                if handle.is_valid() {
                    let key = |handle: Handle<StaticMachineArgument>| {
                        (handle.arena_index(), handle.generation())
                    };
                    if members
                        .binary_search_by_key(&key(handle), |(handle, _)| key(*handle))
                        .is_err()
                    {
                        if active.contains(&handle) {
                            return Err(());
                        }
                        active.push(handle);
                        let mut child = table.static_member(handle).ok_or(())?.clone();
                        argument(table, &mut child, remap, members, active)?;
                        active.pop();
                        let at =
                            members.partition_point(|(current, _)| key(*current) < key(handle));
                        members.insert(at, (handle, child));
                    }
                }
            }
            Ok(())
        }
        let mut values = arguments.to_vec().into_boxed_slice();
        let mut members = Vec::new();
        for value in &mut values {
            argument(self, value, &remap, &mut members, &mut Vec::new())?;
        }
        Ok(PreparedStaticArgumentRebase {
            arguments: values,
            members,
        })
    }

    pub(crate) fn apply_static_argument_remap(
        &mut self,
        prepared: PreparedStaticArgumentRebase,
    ) -> Box<[StaticMachineArgument]> {
        for (handle, member) in prepared.members {
            *self
                .static_member_mut(handle)
                .expect("prepared static member remains current") = member;
        }
        prepared.arguments
    }

    pub(crate) fn prepare_selection_occurrence_remap(
        &self,
        expression_frontier: usize,
        rebase: crate::source_selections::AuthoredDeclarationSelectionSuffixRebase,
    ) -> Result<PreparedExpressionSelectionRebase, ()> {
        if expression_frontier > self.expression_count() {
            return Err(());
        }
        let occurrence_spans = &self.nodes.metadata.authored_selection_occurrences;
        let occurrence_ids = &self.spans.authored_selection_occurrence_ids;
        for span in &occurrence_spans[..expression_frontier] {
            if span.is_empty() {
                continue;
            }
            for stored in occurrence_ids.span_or_empty(*span) {
                rebase.retain_base(stored.occurrence()).ok_or(())?;
            }
        }
        let identity_rebase = rebase.is_identity();
        let mut remapped = Vec::new();
        for (offset, span) in occurrence_spans[expression_frontier..].iter().enumerate() {
            if span.is_empty() {
                continue;
            }
            let stored_slice = occurrence_ids.span_or_empty(*span);
            let mut any_changed = false;
            for stored in stored_slice {
                let occurrence = stored.occurrence();
                let rebased = rebase.rebase_appended(occurrence).ok_or(())?;
                if !identity_rebase && rebased != occurrence {
                    any_changed = true;
                }
            }
            if any_changed {
                let occurrences = stored_slice
                    .iter()
                    .map(|stored| {
                        rebase
                            .rebase_appended(stored.occurrence())
                            .expect("validated occurrence remains valid")
                    })
                    .collect();
                remapped.push((expression_frontier + offset, occurrences));
            }
        }

        let mut arguments = Vec::new();
        for (index, (handle, node)) in self.iter_expressions().enumerate() {
            let (members, values) = match node {
                ExpressionNode::Call(call) if !call.machine_arguments.is_empty() => {
                    (None, call.machine_arguments.as_ref())
                }
                ExpressionNode::Name(name) if name.static_application.is_valid() => (
                    Some(name.static_application),
                    std::slice::from_ref(self.static_member(name.static_application).ok_or(())?),
                ),
                _ => continue,
            };
            if index < expression_frontier {
                self.validate_static_argument_remap(values, |occurrence| {
                    rebase.retain_base(occurrence)
                })?;
            } else if self.validate_static_argument_remap(values, |occurrence| {
                rebase.rebase_appended(occurrence)
            })? {
                let prepared = self.prepare_static_argument_remap(values, |occurrence| {
                    rebase.rebase_appended(occurrence)
                })?;
                arguments.push((handle, members, prepared));
            }
        }
        Ok(PreparedExpressionSelectionRebase {
            remapped,
            arguments,
        })
    }

    pub(crate) fn apply_selection_occurrence_remap(
        &mut self,
        prepared: PreparedExpressionSelectionRebase,
    ) {
        let PreparedExpressionSelectionRebase {
            remapped,
            arguments,
        } = prepared;
        for (handle, member, prepared) in arguments {
            let mut arguments = self.apply_static_argument_remap(prepared);
            if let Some(member) = member {
                *self
                    .static_member_mut(member)
                    .expect("prepared applied name remains current") = arguments[0].clone();
            } else {
                let ExpressionNode::Call(call) = self.expression_mut(handle) else {
                    unreachable!("prepared call remains current")
                };
                call.machine_arguments = std::mem::take(&mut arguments);
            }
        }
        if !remapped.is_empty() {
            let occurrences_slots =
                &mut Arc::make_mut(&mut self.nodes.metadata).authored_selection_occurrences;
            for (index, occurrences) in remapped {
                occurrences_slots[index] =
                    self.spans.authored_selection_occurrence_ids.insert_many(
                        occurrences
                            .into_iter()
                            .map(StoredAuthoredSelectionOccurrenceId::new),
                    );
            }
        }
    }

    pub fn insert_expression_handles(
        &mut self,
        expressions: impl IntoIterator<Item = ExpressionHandle>,
    ) -> HandleSpan<ExpressionHandle> {
        self.spans.expression_handles.insert_many(expressions)
    }

    pub fn reserve_expression_handles(&mut self, count: u32) -> HandleSpan<ExpressionHandle> {
        self.spans.expression_handles.insert_many(
            std::iter::repeat_with(ExpressionHandle::invalid)
                .take(usize::try_from(count).expect("expression handle span count overflow")),
        )
    }

    pub fn set_expression_handle_at_offset(
        &mut self,
        expressions: HandleSpan<ExpressionHandle>,
        offset: u32,
        expression: ExpressionHandle,
    ) {
        *self
            .spans
            .expression_handles
            .get_mut(expressions.handle_at(offset)) = expression;
    }

    pub fn push_expression_handle(
        &mut self,
        span: &mut HandleSpan<ExpressionHandle>,
        expression: ExpressionHandle,
    ) {
        self.spans
            .expression_handles
            .append_to_span(span, expression);
    }

    pub fn insert_struct_fields(
        &mut self,
        fields: impl IntoIterator<Item = TableStructLiteralField>,
    ) -> HandleSpan<TableStructLiteralField> {
        self.spans.struct_fields.insert_many(fields)
    }

    pub fn reserve_struct_fields(&mut self, count: u32) -> HandleSpan<TableStructLiteralField> {
        self.spans.struct_fields.insert_many(
            std::iter::repeat_with(TableStructLiteralField::default)
                .take(usize::try_from(count).expect("struct literal field span count overflow")),
        )
    }

    pub fn set_struct_field_at_offset(
        &mut self,
        fields: HandleSpan<TableStructLiteralField>,
        offset: u32,
        field: TableStructLiteralField,
    ) {
        *self.spans.struct_fields.get_mut(fields.handle_at(offset)) = field;
    }

    pub fn push_struct_field(
        &mut self,
        span: &mut HandleSpan<TableStructLiteralField>,
        field: TableStructLiteralField,
    ) {
        self.spans.struct_fields.append_to_span(span, field);
    }

    pub fn push_name_path_member(
        &mut self,
        span: &mut HandleSpan<DiagnosticName>,
        member: DiagnosticName,
    ) {
        self.spans.name_path_members.append_to_span(span, member);
    }

    pub fn reserve_name_path_members(&mut self, count: u32) -> HandleSpan<DiagnosticName> {
        self.spans.name_path_members.insert_many(
            std::iter::repeat_with(DiagnosticName::default)
                .take(usize::try_from(count).expect("name path member span count overflow")),
        )
    }

    pub fn set_name_path_member_at_offset(
        &mut self,
        members: HandleSpan<DiagnosticName>,
        offset: u32,
        member: DiagnosticName,
    ) {
        *self
            .spans
            .name_path_members
            .get_mut(members.handle_at(offset)) = member;
    }

    pub fn reserve_name_path_member_symbols(&mut self, count: u32) -> HandleSpan<SymbolHandle> {
        self.spans.name_path_member_symbols.insert_many(
            std::iter::repeat_with(SymbolHandle::invalid)
                .take(usize::try_from(count).expect("name path member symbol span count overflow")),
        )
    }

    pub fn set_name_path_member_symbol_at_offset(
        &mut self,
        member_symbols: HandleSpan<SymbolHandle>,
        offset: u32,
        member_symbol: SymbolHandle,
    ) {
        *self
            .spans
            .name_path_member_symbols
            .get_mut(member_symbols.handle_at(offset)) = member_symbol;
    }

    pub fn expression(&self, handle: ExpressionHandle) -> &ExpressionNode {
        self.nodes.expressions.get(handle)
    }

    expression_node_accessors! {
        name_path_node(Name) -> TableNamePath;

        member_node(Member) -> TableMemberExpression;

        indexed_node(Indexed) -> TableIndexedExpression;

        cast_node(Cast) -> TableCastExpression;

        binary_node(Binary) -> TableBinaryExpression;

        call_node(Call) -> TableCallExpression;

        unary_node(Unary) -> TableUnaryExpression;

        integer_node(Integer) -> IntegerLiteral;

    }

    pub fn expression_is_valid(&self, handle: ExpressionHandle) -> bool {
        self.nodes.expressions.is_valid(handle)
    }

    pub fn expression_mut(&mut self, handle: ExpressionHandle) -> &mut ExpressionNode {
        self.nodes.expressions.get_mut(handle)
    }

    /// Append the block values `expression` evaluates without entering
    /// another block: each found block is reported once and not entered.
    pub fn direct_blocks(&self, expression: ExpressionHandle, blocks: &mut Vec<ExpressionHandle>) {
        let mut seen_slots: Option<Box<[Option<usize>]>> = None;
        let mut pending = vec![expression];
        while let Some(expression) = pending.pop() {
            if !expression.is_valid() {
                continue;
            }
            match self.expression(expression) {
                ExpressionNode::Block(_) => {
                    push_unique_expression_handle(blocks, &mut seen_slots, expression);
                }
                node => self.visit_children(node, |child| pending.push(child)),
            }
        }
    }

    /// Visit the immediate value operands of a resolved expression in their stored order.
    pub fn visit_children(&self, node: &ExpressionNode, mut visit: impl FnMut(ExpressionHandle)) {
        match node {
            ExpressionNode::Call(call) => {
                if call.receiver.is_valid() {
                    visit(call.receiver);
                }
                self.expression_handles(call.arguments)
                    .iter()
                    .copied()
                    .for_each(visit);
            }
            ExpressionNode::Binary(binary) => {
                [binary.left, binary.right].into_iter().for_each(visit)
            }
            ExpressionNode::Unary(unary) => visit(unary.operand),
            ExpressionNode::Cast(cast) => visit(cast.value),
            ExpressionNode::Member(member) => visit(member.receiver),
            ExpressionNode::RequirementBinding(binding) => visit(binding.machine),
            ExpressionNode::Borrow(borrow) => visit(borrow.target),
            ExpressionNode::Indexed(indexed) => [indexed.collection, indexed.index]
                .into_iter()
                .for_each(visit),
            ExpressionNode::Membership(membership) => visit(membership.value),
            ExpressionNode::Atomic(atomic) => {
                [atomic.value, atomic.result].into_iter().for_each(visit)
            }
            ExpressionNode::Range(range) => [range.start, range.end]
                .into_iter()
                .filter(|h| h.is_valid())
                .for_each(visit),
            ExpressionNode::ArrayLiteral(elements) => self
                .expression_handles(*elements)
                .iter()
                .copied()
                .for_each(visit),
            ExpressionNode::StructLiteral(literal) => self
                .struct_fields(literal.fields)
                .iter()
                .map(|field| field.value)
                .for_each(visit),
            ExpressionNode::Match(dispatch) => {
                self.match_subject_values(*dispatch).for_each(&mut visit);
                for arm in self.match_arms(dispatch.arms) {
                    self.match_row_dependencies(arm).for_each(&mut visit);
                    visit(arm.value);
                }
            }
            // The statements are visited by whoever walks the body's
            // statements; the final value is an operand here.
            ExpressionNode::Block(block) => visit(block.tail),
            ExpressionNode::SavedSubject(saved) => {
                visit(self.match_subject(saved.capture).subject);
                visit(saved.pattern_head);
            }
            ExpressionNode::Boolean(_)
            | ExpressionNode::Float(_)
            | ExpressionNode::UndeterminedNaN(_)
            | ExpressionNode::Integer(_)
            | ExpressionNode::Name(_)
            | ExpressionNode::String(_)
            | ExpressionNode::TypeExpression(_)
            | ExpressionNode::ZeroValue(_) => {}
        }
    }

    pub fn iter_expressions(&self) -> impl Iterator<Item = (ExpressionHandle, &ExpressionNode)> {
        self.nodes.expressions.iter()
    }

    pub fn iter_expressions_from(
        &self,
        start: usize,
    ) -> impl Iterator<Item = (ExpressionHandle, &ExpressionNode)> {
        self.nodes.expressions.iter_from(start)
    }

    pub fn expression_handles(&self, span: HandleSpan<ExpressionHandle>) -> &[ExpressionHandle] {
        self.spans.expression_handles.span_or_empty(span)
    }

    pub fn expression_handle_at_offset(
        &self,
        expressions: HandleSpan<ExpressionHandle>,
        offset: u32,
    ) -> &ExpressionHandle {
        self.spans
            .expression_handles
            .get(expressions.handle_at(offset))
    }

    pub fn struct_fields(
        &self,
        span: HandleSpan<TableStructLiteralField>,
    ) -> &[TableStructLiteralField] {
        self.spans.struct_fields.span_or_empty(span)
    }

    pub fn name_path_members(&self, span: HandleSpan<DiagnosticName>) -> &[DiagnosticName] {
        self.spans.name_path_members.span_or_empty(span)
    }

    pub fn name_path_member_symbols(&self, span: HandleSpan<SymbolHandle>) -> &[SymbolHandle] {
        self.spans.name_path_member_symbols.span_or_empty(span)
    }

    pub fn expression_count(&self) -> usize {
        self.nodes.expressions.len()
    }

    pub fn expression_slot_count(&self) -> usize {
        self.nodes.metadata.source_spans.len()
    }

    pub fn display_name(&self, handle: ExpressionHandle) -> String {
        self.expression(handle).display_name(self)
    }
}

fn source_span_index(handle: ExpressionHandle) -> usize {
    usize::try_from(handle.arena_index())
        .expect("expression index overflow")
        .checked_sub(1)
        .expect("invalid expression handle has no source span")
}

impl Default for ExpressionTable {
    fn default() -> Self {
        Self::new()
    }
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub enum ExpressionNode {
    Match(TableMatchExpression),
    Block(TableBlockExpression),
    SavedSubject(TableSavedSubject),
    ArrayLiteral(HandleSpan<ExpressionHandle>),
    Atomic(TableAtomicExpression),
    Binary(TableBinaryExpression),
    Boolean(bool),
    Cast(TableCastExpression),
    Call(Box<TableCallExpression>),
    Float(FloatLiteral),
    UndeterminedNaN(numeric_literals::FloatFormat),
    Indexed(TableIndexedExpression),
    Integer(IntegerLiteral),
    Membership(TableMembershipExpression),
    Member(TableMemberExpression),
    Borrow(TableBorrowExpression),
    Name(TableNamePath),
    Range(TableRangeExpression),
    RequirementBinding(Box<TableRequirementBinding>),
    StructLiteral(Box<TableStructLiteral>),
    String(source_text::SourceBytes),
    Unary(TableUnaryExpression),
    TypeExpression(arena::Handle<crate::source_resolved::types::TypeReference>),
    ZeroValue(arena::Handle<crate::source_resolved::types::TypeReference>),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub struct TableBorrowExpression {
    pub target: ExpressionHandle,
    pub access: language_core::ReferenceAccess,
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct TableRequirementBinding {
    pub machine: ExpressionHandle,
    pub trait_name: DiagnosticName,
    pub trait_symbol: SymbolHandle,
    pub declaring_trait_symbol: SymbolHandle,
    pub trait_lifetime_arguments: Vec<DiagnosticName>,
    pub trait_arguments: HandleSpan<crate::source_resolved::types::TypeReference>,
    pub requirement: DiagnosticName,
    pub requirement_symbol: SymbolHandle,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub struct TableAtomicExpression {
    pub value: ExpressionHandle,
    pub result: ExpressionHandle,
    pub ordering: language_core::atomic::AtomicOrderingPlan,
    pub result_custody: language_core::atomic::AtomicExpressionResultCustody,
}

impl Default for ExpressionNode {
    fn default() -> Self {
        Self::Integer(IntegerLiteral::zero())
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub struct TableBinaryExpression {
    pub left: ExpressionHandle,
    pub operator: BinaryOperator,
    pub right: ExpressionHandle,
    /// The policy an operator suffix chose for this one operation
    /// (`+%`, `+|`, `+!`); `Exact` for the bare operator.
    pub policy: numerics::arithmetic::ArithmeticDomain,
    /// `true` when the parser formed this subtraction from prefix negation
    /// `-right`; `left` is then the implied zero. Operator selection reads
    /// it to select a declared one-operand `-` (expressions.md, "Operator
    /// families"); with no such declaration the meaning stays `0 - right`.
    pub negation: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub struct TableUnaryExpression {
    pub operator: UnaryOperator,
    pub operand: ExpressionHandle,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub struct TableCastExpression {
    pub value: ExpressionHandle,
    pub target_type: arena::Handle<crate::source_resolved::types::TypeReference>,
    pub target_label: HandleSpan<DiagnosticName>,
    pub domain: numerics::arithmetic::ArithmeticDomain,
    pub semantic_domain: HandleSpan<DiagnosticName>,
    pub semantic_domain_arguments: HandleSpan<crate::source_resolved::types::TypeReference>,
    pub semantic_domain_symbol: SymbolHandle,
    pub form: language_core::cast_form::CastForm,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub struct TableIndexedExpression {
    pub collection: ExpressionHandle,
    pub index: ExpressionHandle,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub struct TableRangeExpression {
    pub start: ExpressionHandle,
    pub end: ExpressionHandle,
    pub end_inclusive: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub struct TableMembershipExpression {
    pub is_pattern: bool,
    pub value: ExpressionHandle,
    pub domain: HandleSpan<DiagnosticName>,
    pub domain_arguments: HandleSpan<crate::source_resolved::types::TypeReference>,
    pub domain_symbol: SymbolHandle,
    pub case_type_symbol: SymbolHandle,
    pub case_symbol: SymbolHandle,
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct TableMemberExpression {
    pub receiver: ExpressionHandle,
    pub member_symbol: SymbolHandle,
    pub qualifier: Option<Box<DiagnosticName>>,
    pub qualifier_symbol: SymbolHandle,
    pub member: DiagnosticName,
    /// The read of a positional pattern's binding: the field at this
    /// place in the receiver's declaration order. `member` is empty.
    pub position: Option<u32>,
    pub case_variant: Option<Box<DiagnosticName>>,
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct TableCallExpression {
    pub callee: ExpressionHandle,
    /// Keep static qualification until lexical binding can distinguish a
    /// namespace from a parameter or local with the same name.
    pub target_is_static: bool,
    pub authored_call_binding:
        Option<source_declarations::declaration_selection::ResolvedAuthoredCallBinding>,
    pub receiver: ExpressionHandle,
    pub target_symbol: SymbolHandle,
    /// Static callback binder for a proof-only `F::ensures(args, result)` projection.
    pub callback_result_relation: SymbolHandle,
    pub target: DiagnosticName,
    pub requirement_application: arena::Handle<crate::source_resolved::types::TypeReference>,
    pub lifetime_arguments: Box<[DiagnosticName]>,
    pub machine_arguments: Box<[StaticMachineArgument]>,
    pub arguments: HandleSpan<ExpressionHandle>,
    pub evidence_arguments: Box<[DiagnosticName]>,
    pub operational_acknowledgement: language_core::CallOperationalAcknowledgement,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub enum SignatureFreeRequirementResolutionError {
    InvalidPath,
    TraitNotUnique,
    RequirementNotUnique,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub struct ResolvedSignatureFreeRequirement {
    pub trait_definition: SymbolHandle,
    pub declaring_trait: SymbolHandle,
    pub requirement: SymbolHandle,
}

/// A reference row binds an existing machine only at the projected operand.
/// The entry symbol alone cannot distinguish two routes to the same machine.
#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub struct ProjectedRequirement {
    pub conformance: SymbolHandle,
    pub requirement: SymbolHandle,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct StaticMachineArgument {
    /// Exact ledger occurrence attached when resolution mints this input.
    pub authored_selection:
        Option<crate::source_selections::AuthoredDeclarationSelectionOccurrenceId>,
    pub authored_selection_target: Option<SymbolHandle>,
    pub type_reference: arena::Handle<crate::source_resolved::types::TypeReference>,
    pub path: Box<[DiagnosticName]>,
    pub application: Option<Box<StaticSymbolApplication>>,
    pub const_literal: Option<numeric_literals::IntegerLiteral>,
    pub evidence_projection: Option<Box<EvidenceProjection>>,
    pub symbol: SymbolHandle,
    pub projected_requirement: Option<Box<ProjectedRequirement>>,
    /// Resolution records the whole qualified operand's requirement lookup.
    /// A refusal is retained too: typing must not retry with a call signature.
    pub signature_free_requirement: Option<
        Box<Result<ResolvedSignatureFreeRequirement, SignatureFreeRequirementResolutionError>>,
    >,
}

impl record_storage::Record for StaticMachineArgument {
    fn write(
        &self,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        b"ARGSEL3".write(output)?;
        self.authored_selection.write(output)?;
        self.authored_selection_target.write(output)?;
        self.type_reference.write(output)?;
        self.path.write(output)?;
        self.application.write(output)?;
        self.const_literal.write(output)?;
        self.evidence_projection.write(output)?;
        self.symbol.write(output)?;
        self.projected_requirement.write(output)?;
        self.signature_free_requirement.write(output)
    }

    fn read<Context>(
        input: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        if <[u8; 7]>::read(input)? != *b"ARGSEL3" {
            return Err(input.error("static input selection storage has another version"));
        }
        Ok(Self {
            authored_selection: Option::read(input)?,
            authored_selection_target: Option::read(input)?,
            type_reference: Handle::read(input)?,
            path: Box::read(input)?,
            application: Option::read(input)?,
            const_literal: Option::read(input)?,
            evidence_projection: Option::read(input)?,
            symbol: SymbolHandle::read(input)?,
            projected_requirement: Option::read(input)?,
            signature_free_requirement: Option::read(input)?,
        })
    }
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct StaticSymbolApplication {
    pub member: Handle<StaticMachineArgument>,
    pub lifetime_arguments: Box<[DiagnosticName]>,
    pub arguments: Box<[StaticMachineArgument]>,
}

pub type EvidenceProjection = crate::source_symbols::EvidenceMemberReference<DiagnosticName>;

pub type TableNamePath =
    crate::source_symbols::ExpressionNameResolution<DiagnosticName, StaticMachineArgument>;

#[derive(Debug, Clone, PartialEq, Eq, Default, record_storage::Record)]
pub struct TableStructLiteral {
    /// A final source `..` requests ordinary zero values for missing runtime fields.
    pub zero_omitted_fields: bool,
    pub application_type: Handle<crate::source_resolved::types::TypeReference>,
    pub type_name: DiagnosticName,
    pub type_symbol: SymbolHandle,
    pub case_name: Option<DiagnosticName>,
    pub case_symbol: Option<SymbolHandle>,
    pub fields: HandleSpan<TableStructLiteralField>,
}

#[derive(Debug, Clone, PartialEq, Eq, Default, record_storage::Record)]
pub struct TableStructLiteralField {
    pub qualifier: Option<DiagnosticName>,
    pub qualifier_symbol: SymbolHandle,
    pub name: DiagnosticName,
    pub field_symbol: SymbolHandle,
    pub value: ExpressionHandle,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub enum BinaryOperator {
    Add,
    And,
    BitwiseAnd,
    BitwiseOr,
    BitwiseXor,
    Divide,
    Equal,
    Greater,
    GreaterOrEqual,
    Less,
    LessOrEqual,
    Modulo,
    Multiply,
    NotEqual,
    Or,
    ShiftLeft,
    ShiftRight,
    Subtract,
}

impl BinaryOperator {
    pub fn is_comparison(self) -> bool {
        matches!(
            self,
            BinaryOperator::Equal
                | BinaryOperator::NotEqual
                | BinaryOperator::Less
                | BinaryOperator::LessOrEqual
                | BinaryOperator::Greater
                | BinaryOperator::GreaterOrEqual
        )
    }

    pub fn result_is_boolean(self) -> bool {
        self.is_comparison() || matches!(self, BinaryOperator::And | BinaryOperator::Or)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub enum UnaryOperator {
    BitwiseNot,
    LogicalNot,
    Dereference,
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, record_storage::Record)]
pub struct TableMatchExpression {
    pub subjects: HandleSpan<Handle<MatchSubjectCapture>>,
    pub arms: HandleSpan<TableMatchArm>,
}

/// A block-valued dispatch arm: its statements run in the block's own
/// scope, then `tail` supplies the arm's value (Unit without a tail).
/// Resolution lowers the statements into the declaration statement
/// arena (`statements`) as it does an assembly block's instructions;
/// table publication then normalizes them into the body statement
/// table (`statement_nodes`) for typing.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, record_storage::Record)]
pub struct TableBlockExpression {
    pub statements: HandleSpan<crate::source_resolved::statement::Statement>,
    pub statement_nodes: HandleSpan<crate::source_resolved::statement::StatementNode>,
    pub tail: ExpressionHandle,
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, record_storage::Record)]
pub enum SubjectCapturePurpose {
    #[default]
    Match,
    Transition,
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, record_storage::Record)]
pub struct MatchSubjectCapture {
    pub purpose: SubjectCapturePurpose,
    pub subject: ExpressionHandle,
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, record_storage::Record)]
pub struct TableSavedSubject {
    pub component: language_core::PatternComponent,
    pub capture: Handle<MatchSubjectCapture>,
    pub pattern_head: ExpressionHandle,
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, record_storage::Record)]
pub struct TableMatchArm {
    pub patterns: HandleSpan<MatchPattern>,
    pub guard: ExpressionHandle,
    pub value: ExpressionHandle,
    pub source_span: SourceSpan,
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, record_storage::Record)]
/// A component tests one captured subject. The row owns its guard.
pub enum MatchPattern {
    Value(ExpressionHandle),
    Destructure(TableDestructurePattern),
    #[default]
    Wildcard,
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, record_storage::Record)]
pub struct TableDestructurePattern {
    /// The authored identifier binding the whole subject of an irrefutable arm.
    pub subject_binding: ExpressionHandle,
    pub application_type: Handle<crate::source_resolved::types::TypeReference>,
    pub head: ExpressionHandle,
    pub fields: HandleSpan<TableMatchField>,
    pub has_rest: bool,
    pub guard: ExpressionHandle,
    pub condition: ExpressionHandle,
    pub proof_selectors: HandleSpan<crate::source_resolved::statement::OutcomeProofSelector>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct TableMatchField {
    pub component: language_core::PatternComponent,
    /// How the row picks its field. Typing gives a positional row and a
    /// final `..` the fields they select, so only this representation
    /// and the syntax trees hold anything but `Name`.
    pub selector: language_core::PatternSelector,
    pub member: DiagnosticName,
    pub field_symbol: SymbolHandle,
    pub action: MatchFieldAction,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub enum MatchFieldAction {
    Bind(DiagnosticName),
    Equal(ExpressionHandle),
    #[default]
    Waive,
}

const EXPRESSION_INLINE_DEDUP_LIMIT: usize = 16;

fn dedup_hash_u64(value: u64) -> usize {
    use std::hash::BuildHasher;
    arena::BuildIndexHasher.hash_one(value) as usize
}

fn dedup_slot_capacity(entry_count: usize) -> usize {
    entry_count
        .saturating_mul(2)
        .max(EXPRESSION_INLINE_DEDUP_LIMIT * 2)
        .next_power_of_two()
}

fn insert_dedup_slot(slots: &mut [Option<usize>], hash: usize, entry_index: usize) {
    let mask = slots.len() - 1;
    let mut slot_position = hash & mask;
    while slots[slot_position].is_some() {
        slot_position = (slot_position + 1) & mask;
    }
    slots[slot_position] = Some(entry_index);
}

fn build_stored_occurrence_slots(
    existing: &[StoredAuthoredSelectionOccurrenceId],
) -> Box<[Option<usize>]> {
    let mut slots = vec![None; dedup_slot_capacity(existing.len())].into_boxed_slice();
    for (entry_index, stored) in existing.iter().enumerate() {
        insert_dedup_slot(
            &mut slots,
            dedup_hash_u64(stored.occurrence().ordinal()),
            entry_index,
        );
    }
    slots
}

fn stored_occurrence_slots_contains(
    existing: &[StoredAuthoredSelectionOccurrenceId],
    slots: &[Option<usize>],
    occurrence: AuthoredDeclarationSelectionOccurrenceId,
) -> bool {
    let mask = slots.len() - 1;
    let mut slot_position = dedup_hash_u64(occurrence.ordinal()) & mask;
    while let Some(entry_index) = slots[slot_position] {
        if existing[entry_index].occurrence() == occurrence {
            return true;
        }
        slot_position = (slot_position + 1) & mask;
    }
    false
}

fn build_occurrence_slots(
    items: &[AuthoredDeclarationSelectionOccurrenceId],
) -> Box<[Option<usize>]> {
    let mut slots = vec![None; dedup_slot_capacity(items.len())].into_boxed_slice();
    for (entry_index, item) in items.iter().enumerate() {
        insert_dedup_slot(&mut slots, dedup_hash_u64(item.ordinal()), entry_index);
    }
    slots
}

fn push_unique_occurrence(
    items: &mut Vec<AuthoredDeclarationSelectionOccurrenceId>,
    slots: &mut Option<Box<[Option<usize>]>>,
    occurrence: AuthoredDeclarationSelectionOccurrenceId,
) {
    if slots.is_none() && items.len() > EXPRESSION_INLINE_DEDUP_LIMIT {
        *slots = Some(build_occurrence_slots(items));
    }
    if let Some(table) = slots.as_mut() {
        let hash = dedup_hash_u64(occurrence.ordinal());
        let mask = table.len() - 1;
        let mut slot_position = hash & mask;
        while let Some(entry_index) = table[slot_position] {
            if items[entry_index] == occurrence {
                return;
            }
            slot_position = (slot_position + 1) & mask;
        }
        let entry_index = items.len();
        items.push(occurrence);
        if items.len() * 2 >= table.len() {
            *table = build_occurrence_slots(items);
        } else {
            insert_dedup_slot(table, hash, entry_index);
        }
    } else if !items.contains(&occurrence) {
        items.push(occurrence);
        if items.len() > EXPRESSION_INLINE_DEDUP_LIMIT {
            *slots = Some(build_occurrence_slots(items));
        }
    }
}

fn expression_handle_key(handle: ExpressionHandle) -> u64 {
    ((handle.arena_index() as u64) << 32) | (handle.generation() as u64)
}

fn build_expression_handle_slots(items: &[ExpressionHandle]) -> Box<[Option<usize>]> {
    let mut slots = vec![None; dedup_slot_capacity(items.len())].into_boxed_slice();
    for (entry_index, &item) in items.iter().enumerate() {
        insert_dedup_slot(
            &mut slots,
            dedup_hash_u64(expression_handle_key(item)),
            entry_index,
        );
    }
    slots
}

fn push_unique_expression_handle(
    items: &mut Vec<ExpressionHandle>,
    slots: &mut Option<Box<[Option<usize>]>>,
    handle: ExpressionHandle,
) {
    if slots.is_none() && items.len() > EXPRESSION_INLINE_DEDUP_LIMIT {
        *slots = Some(build_expression_handle_slots(items));
    }
    if let Some(table) = slots.as_mut() {
        let hash = dedup_hash_u64(expression_handle_key(handle));
        let mask = table.len() - 1;
        let mut slot_position = hash & mask;
        while let Some(entry_index) = table[slot_position] {
            if items[entry_index] == handle {
                return;
            }
            slot_position = (slot_position + 1) & mask;
        }
        let entry_index = items.len();
        items.push(handle);
        if items.len() * 2 >= table.len() {
            *table = build_expression_handle_slots(items);
        } else {
            insert_dedup_slot(table, hash, entry_index);
        }
    } else if !items.contains(&handle) {
        items.push(handle);
        if items.len() > EXPRESSION_INLINE_DEDUP_LIMIT {
            *slots = Some(build_expression_handle_slots(items));
        }
    }
}

#[cfg(test)]
mod layout_size_tests {
    use super::*;
    use std::mem::size_of;

    #[test]
    fn symbol_resolved_nodes_stay_compact() {
        assert!(
            size_of::<DiagnosticName>() <= 48,
            "DiagnosticName grew to {} bytes",
            size_of::<DiagnosticName>()
        );
        assert!(
            size_of::<crate::source_resolved::types::TypeReference>() <= 72,
            "TypeReference grew to {} bytes",
            size_of::<crate::source_resolved::types::TypeReference>()
        );
        assert!(
            size_of::<ExpressionNode>() <= 96,
            "ExpressionNode grew to {} bytes",
            size_of::<ExpressionNode>()
        );
        assert!(
            size_of::<crate::source_resolved::statement::StatementNode>() <= 104,
            "StatementNode grew to {} bytes",
            size_of::<crate::source_resolved::statement::StatementNode>()
        );
        assert!(
            size_of::<StaticMachineArgument>() <= 144,
            "StaticMachineArgument grew to {} bytes",
            size_of::<StaticMachineArgument>()
        );
        assert!(
            size_of::<crate::source_resolved::data::DataDefinition>() <= 392,
            "DataDefinition grew to {} bytes",
            size_of::<crate::source_resolved::data::DataDefinition>()
        );
        assert!(
            size_of::<crate::source_resolved::domain::DomainDefinition>() <= 304,
            "DomainDefinition grew to {} bytes",
            size_of::<crate::source_resolved::domain::DomainDefinition>()
        );
        assert!(
            size_of::<crate::source_resolved::data::TypeParameter>() <= 200,
            "TypeParameter grew to {} bytes",
            size_of::<crate::source_resolved::data::TypeParameter>()
        );
    }

    #[test]
    fn identity_rebase_shares_metadata_arc_and_rejects_out_of_range_occurrences() {
        use super::*;
        use crate::declaration_selection::{
            AuthoredDeclarationSelectionExposure, AuthoredDeclarationSelectionKind,
        };
        use crate::source_selections::AuthoredDeclarationSelections;
        use source_text::{SourceId, Span};

        let mut ledger = AuthoredDeclarationSelections::default();
        let base_occ = ledger
            .record_resolved(
                SourceSpan::new(SourceId(1), Span::new(0, 1)),
                AuthoredDeclarationSelectionExposure::PrivateImplementation,
                AuthoredDeclarationSelectionKind::Call,
                SymbolHandle::from_arena_index(1),
            )
            .unwrap();
        let base_len = ledger.len();
        let ext_occ = ledger
            .record_resolved(
                SourceSpan::new(SourceId(1), Span::new(2, 3)),
                AuthoredDeclarationSelectionExposure::PrivateImplementation,
                AuthoredDeclarationSelectionKind::Call,
                SymbolHandle::from_arena_index(2),
            )
            .unwrap();

        let mut table = ExpressionTable::default();
        let base_expr = table.insert(ExpressionNode::default());
        table.attach_authored_selection_occurrences(base_expr, [base_occ]);
        let frontier = table.expression_count();
        let ext_expr = table.insert(ExpressionNode::default());
        table.attach_authored_selection_occurrences(ext_expr, [ext_occ]);

        // Identity rebase (`destination_base.len() == source_frontier`):
        // must keep the shared `ExpressionMetadata` Arc intact without cloning.
        let mut destination = AuthoredDeclarationSelections::default();
        destination
            .record_resolved(
                SourceSpan::new(SourceId(1), Span::new(0, 1)),
                AuthoredDeclarationSelectionExposure::PrivateImplementation,
                AuthoredDeclarationSelectionKind::Call,
                SymbolHandle::from_arena_index(1),
            )
            .unwrap();
        let (_, identity_rebase) = ledger
            .replace_prefix_and_rebase_suffix(base_len, &destination)
            .unwrap();
        assert!(identity_rebase.is_identity());
        let shared_before = Arc::clone(&table.nodes.metadata);
        let prepared = table
            .prepare_selection_occurrence_remap(frontier, identity_rebase)
            .unwrap();
        table.apply_selection_occurrence_remap(prepared);
        assert!(Arc::ptr_eq(&shared_before, &table.nodes.metadata));

        // Negative twin: a base expression referencing an extension occurrence
        // outside the base frontier must still be refused.
        let mut corrupt = table.clone();
        corrupt.attach_authored_selection_occurrences(base_expr, [ext_occ]);
        assert!(
            corrupt
                .prepare_selection_occurrence_remap(frontier, identity_rebase)
                .is_err()
        );
    }
}
