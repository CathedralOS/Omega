// Source-selection validation and Build/Product dependency-edge admission for published
// `TerminalModule` artifacts.
//
// `validate_selection_questions` verifies a private source-issued `SelectionQuestions`
// companion against the emitted `TerminalModule`: it checks declaration uniqueness, validates
// every question's lexical owner and reference shape, and enforces 1:1 physical coverage
// between the module's emitted calls, owned cleanup actions, descriptor constructions, and
// folded-call head edges against `packet.joins`. `admit_selection_questions` and
// `admit_selection_questions_with_consent` then enforce package-edge dependency policy
// (`SelectionAuthorities`) per question's `Build` or `Product` purpose, admitting exact
// `InvocationSelectionConsent` only for unowned user Build source within an invocation-scoped
// module. `ProductSchemaCustody` indexes Product schema declaration owners for calling-policy
// and entry-contract lookups.
//
// Scope: this module checks a private source-issued companion and dependency edges; it does
// not authenticate untrusted decoded bytes or synthesize missing package custody. Compiler-
// generated access-view accessor boundaries are excluded from source-call coverage.

use declaration_scope::DeclarationSelectionAuthority;
use semantic_vocabulary::compiler_evaluation::DeclarationCustody;
use semantic_vocabulary::source_selections::*;
use semantic_vocabulary::{
    CallableInvocationSite, MachineId, SelectionDeclarationId, SelectionQuestionId,
    TargetMachineCallable,
};
use terminal_psi::{OperationKind, TerminalModule};

#[cfg(test)]
mod tests;

/// Consent captured for exact questions by the source-issued companion of one
/// Build invocation. This grants no package edge or selected declaration custody.
pub trait InvocationSelectionConsent {
    fn allows_question(
        &self,
        artifact: terminal_codec::TerminalExecutionView<'_>,
        question: SelectionQuestionId,
    ) -> bool;

    /// Ordinary capture consent covers no foreign package declaration.
    fn allows_supplied_library(
        &self,
        _artifact: terminal_codec::TerminalExecutionView<'_>,
        _packet: &SelectionQuestions,
        _question: SelectionQuestionId,
    ) -> bool {
        false
    }
}

/// The Product declaration that owns each requested entry or calling policy.
#[derive(Debug)]
pub struct ProductSchemaCustody {
    artifact: terminal_codec::TerminalExecutionIdentity,
    declarations: Vec<SchemaDeclaration>,
}

#[derive(Debug)]
struct SchemaDeclaration {
    identity: terminal_psi::TerminalIdentityIndex,
    calling_policy: bool,
    entry: bool,
    owner: Option<DeclarationCustody>,
    conflicting: bool,
}

impl ProductSchemaCustody {
    pub fn from_selections(
        artifact: terminal_codec::TerminalExecutionView<'_>,
        questions: &SelectionQuestions,
    ) -> Self {
        let mut requests: Vec<(&str, SchemaDeclaration)> =
            if let Some(facts) = artifact.closed_module().publication_facts() {
                if facts.calling_policy_requests.is_empty() && facts.entry_declarations.is_empty() {
                    return Self {
                        artifact: artifact.custody_identity(),
                        declarations: Vec::new(),
                    };
                }
                let mut rows = Vec::with_capacity(
                    facts.calling_policy_requests.len() + facts.entry_declarations.len(),
                );
                for request in facts.calling_policy_requests.iter().flatten() {
                    if let Some(name) = request.1.as_deref() {
                        let mut declaration = SchemaDeclaration::new(request.0);
                        declaration.calling_policy = true;
                        rows.push((name, declaration));
                    }
                }
                for (identity, name) in facts.entry_declarations.iter() {
                    if let Some(name) = name.as_deref() {
                        let mut declaration = SchemaDeclaration::new(*identity);
                        declaration.entry = true;
                        rows.push((name, declaration));
                    }
                }
                rows
            } else {
                let module = artifact.module();
                let policy_requests = &module.interfaces.calling_policy_requests;
                let entry_contracts = &module.interfaces.program_entry_contracts;
                if policy_requests.is_empty() && entry_contracts.is_empty() {
                    return Self {
                        artifact: artifact.custody_identity(),
                        declarations: Vec::new(),
                    };
                }
                let mut rows = Vec::with_capacity(policy_requests.len() + entry_contracts.len());
                for request in policy_requests {
                    if let Ok(identity) = request.declaration.as_ref()
                        && let Some(name) = module.identities.text(*identity)
                    {
                        let mut declaration = SchemaDeclaration::new(*identity);
                        declaration.calling_policy = true;
                        rows.push((name, declaration));
                    }
                }
                for contract in entry_contracts {
                    let identity = contract.schema_declaration;
                    if let Some(name) = module.identities.text(identity) {
                        let mut declaration = SchemaDeclaration::new(identity);
                        declaration.entry = true;
                        rows.push((name, declaration));
                    }
                }
                rows
            };
        if requests.len() > 1 && !requests.windows(2).all(|rows| rows[0].0 < rows[1].0) {
            if !requests.is_sorted_by_key(|(name, _)| *name) {
                // Stable sort preserves the first-seen `identity` per `name`.
                requests.sort_by_key(|(name, _)| *name);
            }
            let mut write = 0usize;
            for read in 1..requests.len() {
                if requests[write].0 == requests[read].0 {
                    requests[write].1.calling_policy |= requests[read].1.calling_policy;
                    requests[write].1.entry |= requests[read].1.entry;
                } else {
                    write += 1;
                    if write != read {
                        requests.swap(write, read);
                    }
                }
            }
            requests.truncate(write + 1);
        }
        if !requests.is_empty() {
            for (_, row) in questions.declarations.iter() {
                if row.purpose == SelectionPurpose::Product
                    && let Some(index) = lookup_request_index(&requests, row.identity.as_ref())
                {
                    let schema = &mut requests[index].1;
                    if let Some(previous) = schema.owner {
                        schema.conflicting |= previous != row.custody;
                    } else {
                        schema.owner = Some(row.custody);
                    }
                }
            }
        }
        let mut declarations: Vec<SchemaDeclaration> =
            requests.into_iter().map(|(_, decl)| decl).collect();
        if declarations.len() > 1 && !declarations.is_sorted_by_key(|row| row.identity) {
            declarations.sort_unstable_by_key(|row| row.identity);
        }
        Self {
            artifact: artifact.custody_identity(),
            declarations,
        }
    }

    pub fn requester(
        &self,
        artifact: terminal_codec::TerminalExecutionView<'_>,
        schema: terminal_psi::TerminalIdentityIndex,
    ) -> Result<DeclarationCustody, String> {
        self.owner(artifact, schema, |row| row.calling_policy)
    }

    pub fn entry_requester(
        &self,
        artifact: terminal_codec::TerminalExecutionView<'_>,
        schema: terminal_psi::TerminalIdentityIndex,
    ) -> Result<DeclarationCustody, String> {
        self.owner(artifact, schema, |row| row.entry)
    }

    fn find_declaration(
        &self,
        identity: terminal_psi::TerminalIdentityIndex,
    ) -> Option<&SchemaDeclaration> {
        let first = self.declarations.first()?;
        if identity < first.identity {
            return None;
        }
        if identity == first.identity {
            return Some(first);
        }
        let last_index = self.declarations.len() - 1;
        let last = &self.declarations[last_index];
        if identity > last.identity {
            return None;
        }
        if identity == last.identity {
            return Some(last);
        }
        if last_index <= 1 {
            return None;
        }
        let offset = (identity.0 - first.identity.0) as usize;
        if let Some(candidate) = self.declarations.get(offset)
            && candidate.identity == identity
        {
            return Some(candidate);
        }
        self.declarations[1..last_index]
            .binary_search_by_key(&identity, |row| row.identity)
            .ok()
            .map(|offset| &self.declarations[1 + offset])
    }

    fn owner(
        &self,
        artifact: terminal_codec::TerminalExecutionView<'_>,
        identity: terminal_psi::TerminalIdentityIndex,
        requested: impl FnOnce(&SchemaDeclaration) -> bool,
    ) -> Result<DeclarationCustody, String> {
        if artifact.custody_identity() != self.artifact {
            return Err(
                "source declaration custody belongs to another program or invocation".into(),
            );
        }
        let declaration = self
            .find_declaration(identity)
            .filter(|row| requested(row))
            .ok_or("selected declaration has no authenticated source custody")?;
        if declaration.conflicting {
            return Err("selected declaration has conflicting source package custody".into());
        }
        declaration
            .owner
            .ok_or_else(|| "selected declaration has no authenticated source custody".into())
    }
}

fn lookup_request_index(requests: &[(&str, SchemaDeclaration)], name: &str) -> Option<usize> {
    let first = requests.first()?;
    match name.cmp(first.0) {
        std::cmp::Ordering::Less => return None,
        std::cmp::Ordering::Equal => return Some(0),
        std::cmp::Ordering::Greater => {}
    }
    let last_index = requests.len() - 1;
    match name.cmp(requests[last_index].0) {
        std::cmp::Ordering::Greater => return None,
        std::cmp::Ordering::Equal => return Some(last_index),
        std::cmp::Ordering::Less => {}
    }
    if last_index <= 1 {
        return None;
    }
    requests[1..last_index]
        .binary_search_by_key(&name, |(candidate, _)| *candidate)
        .ok()
        .map(|offset| 1 + offset)
}

impl SchemaDeclaration {
    fn new(identity: terminal_psi::TerminalIdentityIndex) -> Self {
        Self {
            identity,
            calling_policy: false,
            entry: false,
            owner: None,
            conflicting: false,
        }
    }
}

pub struct SelectionAuthorities<
    'a,
    A: DeclarationSelectionAuthority + ?Sized = declaration_scope::PackageDeclarationScope,
> {
    pub build: Option<&'a A>,
    pub product: Option<&'a A>,
}

impl<'a, A: DeclarationSelectionAuthority + ?Sized> SelectionAuthorities<'a, A> {
    fn for_purpose(&self, purpose: SelectionPurpose) -> Option<&'a A> {
        match purpose {
            SelectionPurpose::Build => self.build,
            SelectionPurpose::Product => self.product,
        }
    }
}

fn declaration(
    packet: &SelectionQuestions,
    id: SelectionDeclarationId,
) -> Result<&SelectionDeclaration, String> {
    packet
        .declarations
        .get(id)
        .ok_or_else(|| format!("source selection names absent declaration {id}"))
}

fn question(
    packet: &SelectionQuestions,
    id: SelectionQuestionId,
) -> Result<&SelectionQuestion, String> {
    packet
        .questions
        .get(id)
        .ok_or_else(|| format!("source selection join names absent question {id}"))
}

fn question_failure(
    packet: &SelectionQuestions,
    id: SelectionQuestionId,
    row: &SelectionQuestion,
    reason: impl std::fmt::Display,
) -> String {
    let describe = |owner| match packet.declarations.get(owner) {
        Some(declaration) => format!(
            "declaration {owner}, identity {:?}, name {:?}, source purpose {:?}, custody {:?}",
            declaration.identity, declaration.name, declaration.purpose, declaration.custody
        ),
        None => format!("absent declaration {owner}"),
    };
    let selected = match &row.selected {
        SelectionReference::Declaration(owner) => describe(*owner),
        selected @ (SelectionReference::RuntimeContract { .. }
        | SelectionReference::ProductInput { .. }
        | SelectionReference::Intrinsic { .. }
        | SelectionReference::LocalBinding { .. }) => format!("{selected:?}"),
    };
    format!(
        "source selection question {id}: requester [{}], purpose {:?}, node {:?}, role {:?}, selected [{}]: {reason}",
        describe(row.occurrence.lexical_owner),
        row.purpose,
        row.occurrence.node,
        row.role,
        selected
    )
}

fn published_question(
    packet: &SelectionQuestions,
    id: SelectionQuestionId,
) -> Result<&SelectionQuestion, String> {
    let row = question(packet, id)?;
    if row.form != SelectionForm::Published {
        return Err(format!(
            "semantic form question {id} was joined to the published module"
        ));
    }
    Ok(row)
}

struct ActualCall<'module> {
    target: SelectionCallTarget,
    cleanup: Option<&'module terminal_psi::OwnedCleanupInvocation>,
}

type CallCoordinate = (MachineId, CallableInvocationSite);
type CarrierSource<'module> = (
    (
        semantic_vocabulary::StructuralTypeId,
        SelectionDeclarationId,
    ),
    &'module terminal_psi::StructuralTypeDeclaration,
);

fn generated_accessor_boundaries(
    module: &TerminalModule,
) -> Vec<semantic_vocabulary::BoundaryMachineId> {
    if module.access.access_view_plans.is_empty() {
        return Vec::new();
    }
    let mut boundaries = Vec::new();
    for plan in &module.access.access_view_plans {
        for field in &plan.fields {
            for operation in &field.operations {
                boundaries.push(operation.boundary);
            }
        }
    }
    if boundaries.len() > 1 && !boundaries.windows(2).all(|pair| pair[0] < pair[1]) {
        if !boundaries.is_sorted() {
            boundaries.sort_unstable();
        }
        boundaries.dedup();
    }
    boundaries
}

fn is_generated_accessor(
    generated_accessors: &[semantic_vocabulary::BoundaryMachineId],
    boundary: semantic_vocabulary::BoundaryMachineId,
) -> bool {
    let Some(&first) = generated_accessors.first() else {
        return false;
    };
    if boundary < first {
        return false;
    }
    if boundary == first {
        return true;
    }
    let last_index = generated_accessors.len() - 1;
    let last = generated_accessors[last_index];
    if boundary > last {
        return false;
    }
    if boundary == last {
        return true;
    }
    if last_index <= 1 {
        return false;
    }
    if let Some(slot) = boundary
        .get()
        .checked_sub(1)
        .and_then(|raw| usize::try_from(raw).ok())
        && generated_accessors.get(slot) == Some(&boundary)
    {
        return true;
    }
    generated_accessors[1..last_index]
        .binary_search(&boundary)
        .is_ok()
}

fn actual_calls<'module>(
    module: &'module TerminalModule,
    generated_accessors: &[semantic_vocabulary::BoundaryMachineId],
) -> Result<Vec<(CallCoordinate, ActualCall<'module>)>, String> {
    let mut calls = Vec::new();
    for machine in &module.machines {
        for call in machine.module_invocations() {
            // The roster below retains each cleanup's subject as well as its
            // callable coordinate. Do not also register it as an ordinary call.
            if matches!(
                call.site,
                semantic_vocabulary::InvocationSite::Cleanup { .. }
            ) {
                continue;
            }
            calls.push((
                (machine.id, CallableInvocationSite::Invocation(call.site)),
                ActualCall {
                    target: SelectionCallTarget::Declared(TargetMachineCallable::Machine(
                        call.inputs.callee,
                    )),
                    cleanup: None,
                },
            ));
        }
        for call in machine.callable_invocations() {
            calls.push((
                (machine.id, CallableInvocationSite::Invocation(call.site)),
                ActualCall {
                    target: SelectionCallTarget::Selected {
                        contract: call.inputs.contract,
                        selector: call.inputs.callee,
                    },
                    cleanup: None,
                },
            ));
        }
        for call in machine.boundary_invocations() {
            if is_generated_accessor(generated_accessors, call.boundary) {
                continue;
            }
            calls.push((
                (machine.id, CallableInvocationSite::Invocation(call.site)),
                ActualCall {
                    target: SelectionCallTarget::Declared(TargetMachineCallable::Boundary(
                        call.boundary,
                    )),
                    cleanup: None,
                },
            ));
        }
        for block in &machine.blocks {
            for (edge, actions) in block.terminator.cleanup_rosters() {
                for (ordinal, action) in actions.iter().enumerate() {
                    if let terminal_psi::TerminalAffineCleanupAction::InvokeOwned(cleanup) = action
                    {
                        calls.push((
                            (
                                machine.id,
                                CallableInvocationSite::CleanupAction {
                                    edge,
                                    action_ordinal: u32::try_from(ordinal).map_err(
                                        |_| "cleanup ordinal exceeds its selection namespace",
                                    )?,
                                },
                            ),
                            ActualCall {
                                target: SelectionCallTarget::Declared(
                                    TargetMachineCallable::Machine(cleanup.cleanup_machine),
                                ),
                                cleanup: Some(cleanup),
                            },
                        ));
                    }
                }
            }
        }
    }
    if calls.len() > 1 && !calls.windows(2).all(|rows| rows[0].0 < rows[1].0) {
        if !calls.windows(2).all(|rows| rows[0].0 <= rows[1].0) {
            calls.sort_unstable_by_key(|(site, _)| *site);
        }
        if calls.windows(2).any(|rows| rows[0].0 == rows[1].0) {
            return Err("published selection has repeated invocation coordinates".into());
        }
    }
    Ok(calls)
}

fn lookup_index<Key: Ord + Copy, Value>(rows: &[(Key, Value)], key: Key) -> Option<usize> {
    let first = rows.first()?;
    if key < first.0 {
        return None;
    }
    if key == first.0 {
        return Some(0);
    }
    let last_index = rows.len() - 1;
    let last = &rows[last_index];
    if key > last.0 {
        return None;
    }
    if key == last.0 {
        return Some(last_index);
    }
    if last_index <= 1 {
        return None;
    }
    rows[1..last_index]
        .binary_search_by_key(&key, |(key, _)| *key)
        .ok()
        .map(|offset| 1 + offset)
}

fn lookup<Key: Ord + Copy, Value>(rows: &[(Key, Value)], key: Key) -> Option<&Value> {
    lookup_index(rows, key).map(|index| &rows[index].1)
}

fn lookup_boundary_origin(
    rows: &[(
        semantic_vocabulary::BoundaryMachineId,
        SelectionDeclarationId,
    )],
    boundary: semantic_vocabulary::BoundaryMachineId,
) -> Option<&SelectionDeclarationId> {
    let &(first_boundary, ref first_decl) = rows.first()?;
    if boundary < first_boundary {
        return None;
    }
    if boundary == first_boundary {
        return Some(first_decl);
    }
    let last_index = rows.len() - 1;
    let &(last_boundary, ref last_decl) = &rows[last_index];
    if boundary > last_boundary {
        return None;
    }
    if boundary == last_boundary {
        return Some(last_decl);
    }
    if last_index <= 1 {
        return None;
    }
    if let Some(dense_idx) = usize::try_from(boundary.get())
        .ok()
        .and_then(|raw| raw.checked_sub(1))
        && let Some((candidate, decl)) = rows.get(dense_idx)
        && *candidate == boundary
    {
        return Some(decl);
    }
    if let Some(offset) = boundary
        .get()
        .checked_sub(first_boundary.get())
        .and_then(|raw| usize::try_from(raw).ok())
        && let Some((candidate, decl)) = rows.get(offset)
        && *candidate == boundary
    {
        return Some(decl);
    }
    rows[1..last_index]
        .binary_search_by_key(&boundary, |(key, _)| *key)
        .ok()
        .map(|offset| &rows[1 + offset].1)
}

type MachineOrigin = (
    (MachineId, SelectionDeclarationId),
    semantic_vocabulary::BlockId,
);

/// Every head at which `machine` begins the source declaration `source`.
/// Rows are sorted by key, so a declaration's heads are adjacent.
fn origin_heads(
    rows: &[MachineOrigin],
    machine: MachineId,
    source: SelectionDeclarationId,
) -> &[MachineOrigin] {
    let Some(first) = rows.first() else {
        return &[];
    };
    let key = (machine, source);
    if key < first.0 {
        return &[];
    }
    let last_index = rows.len() - 1;
    if key > rows[last_index].0 {
        return &[];
    }
    let start = if key == first.0 {
        0
    } else if last_index == 1 {
        1
    } else {
        1 + rows[1..].partition_point(|(row, _)| *row < key)
    };
    let tail = &rows[start..];
    if !tail.first().is_some_and(|(row, _)| *row == key) {
        return &[];
    }
    if !tail.get(1).is_some_and(|(row, _)| *row == key) {
        return &tail[..1];
    }
    let count = tail.iter().take_while(|(row, _)| *row == key).count();
    &tail[..count]
}

fn origin(
    rows: &[MachineOrigin],
    machine: MachineId,
    source: SelectionDeclarationId,
) -> Option<semantic_vocabulary::BlockId> {
    origin_heads(rows, machine, source)
        .first()
        .map(|(_, head)| *head)
}

fn is_machine_entry_origin(
    module: &TerminalModule,
    rows: &[MachineOrigin],
    machine: MachineId,
    source: SelectionDeclarationId,
) -> bool {
    module.machine(machine).is_some_and(|body| {
        origin_heads(rows, machine, source)
            .iter()
            .any(|(_, head)| *head == body.entry)
    })
}

fn cleanup_author(
    module: &TerminalModule,
    packet: &SelectionQuestions,
    call: &ActualCall<'_>,
    structures: &[CarrierSource<'_>],
    question: &SelectionQuestion,
) -> Result<(), String> {
    let cleanup = call
        .cleanup
        .ok_or("cleanup selection names no actual consuming action")?;
    let author = question.occurrence.lexical_owner;
    let owner = declaration(packet, author)?;
    let carrier = lookup(structures, (cleanup.structural_type, author))
        .ok_or("cleanup selection differs from its exact carrier application or author")?;
    let selected = carrier
        .nominal_cleanup
        .as_ref()
        .ok_or("cleanup selection carrier has no selected consumer")?;
    if !matches!(
        question.occurrence.node,
        SelectionNode::AuthoredSelection { .. }
    ) || module.identities.text(carrier.declaration_identity) != Some(owner.identity.as_ref())
        || selected.cleanup_machine != Some(cleanup.cleanup_machine)
        || selected.declaration.identity() != carrier.identity
    {
        return Err(
            "cleanup selection differs from its exact carrier application or author".into(),
        );
    }
    Ok(())
}

/// The caller must supply the private source-issued companion, not decoded data
/// presented as authority. This function validates its data and physical coverage.
pub fn validate_selection_questions(
    module: &TerminalModule,
    packet: &SelectionQuestions,
) -> Result<(), String> {
    let mut identities = Vec::with_capacity(packet.declarations.len());
    for (id, row) in packet.declarations.iter() {
        if row.identity.is_empty() {
            return Err("source selection declaration has no canonical identity".into());
        }
        if row.callable_identity.as_deref() == Some("") {
            return Err("source selection declaration has an empty callable identity".into());
        }
        identities.push((&row.identity, row.purpose, id));
    }
    if identities.len() > 1 && !identities.windows(2).all(|rows| rows[0] <= rows[1]) {
        identities.sort_unstable();
    }
    if let Some(rows) = identities
        .windows(2)
        .find(|rows| rows[0].0 == rows[1].0 && rows[0].1 == rows[1].1)
    {
        return Err(format!(
            "source selection dictionary repeats a declaration in one purpose: {} {:?}; {} {:?}",
            rows[0].2,
            declaration(packet, rows[0].2)?,
            rows[1].2,
            declaration(packet, rows[1].2)?,
        ));
    }
    for (id, row) in packet.questions.iter() {
        (|| -> Result<(), String> {
            declaration(packet, row.occurrence.lexical_owner)?;
            match &row.selected {
                SelectionReference::Declaration(selected) => {
                    declaration(packet, *selected)?;
                }
                SelectionReference::RuntimeContract { identity } => {
                    if identity.is_empty()
                        || !matches!(
                            row.role,
                            SelectionRole::Contract | SelectionRole::Executable
                        )
                    {
                        return Err(format!(
                            "selection question {id} has no actual runtime callable contract"
                        ));
                    }
                }
                SelectionReference::ProductInput { input_selection } => {
                    if !matches!(&row.role, SelectionRole::ProductDesignation(designation)
                        if designation.input_selection == *input_selection)
                    {
                        return Err(format!(
                            "selection question {id} has a deferred Product input outside its designated operand"
                        ));
                    }
                }
                SelectionReference::Intrinsic { identity } if identity.is_empty() => {
                    return Err(format!(
                        "selection question {id} has no exact intrinsic identity"
                    ));
                }
                SelectionReference::Intrinsic { .. } => (),
                SelectionReference::LocalBinding {
                    owner,
                    index,
                    generation,
                    ..
                } => {
                    declaration(packet, *owner)?;
                    if *owner != row.occurrence.lexical_owner || *index == 0 || *generation == 0 {
                        return Err(format!(
                            "selection question {id} has no authenticated local binding context"
                        ));
                    }
                }
            }
            let coordinate = match row.occurrence.node {
                SelectionNode::AuthoredSelection { .. } => None,
                SelectionNode::Declaration { index, generation }
                | SelectionNode::Expression { index, generation }
                | SelectionNode::Statement { index, generation }
                | SelectionNode::TypeReference { index, generation } => Some((index, generation)),
            };
            if coordinate.is_some_and(|(index, generation)| index == 0 || generation == 0) {
                return Err(format!(
                    "selection question {id} has an invalid source node"
                ));
            }
            if let SelectionRole::ProductDesignation(designation) = &row.role {
                if row.purpose != SelectionPurpose::Product
                    || designation.input_selection == [0; 32]
                    || designation.static_application == Some([0; 32])
                {
                    return Err(format!(
                        "selection question {id} has no authenticated Product input association"
                    ));
                }
                // A semantic form has its own machine namespace and no emitted
                // module here, so it cannot name a site in the published one.
                if designation.site.is_some() != (row.form == SelectionForm::Published) {
                    return Err(format!(
                        "selection question {id} has a Build site outside its own form"
                    ));
                }
            } else if declaration(packet, row.occurrence.lexical_owner)?.purpose != row.purpose {
                return Err(format!(
                    "selection question {id} changes its lexical source purpose"
                ));
            }
            Ok(())
        })()
        .map_err(|reason| question_failure(packet, id, row, reason))?;
    }
    let generated_accessors = generated_accessor_boundaries(module);
    let calls = actual_calls(module, &generated_accessors)?;
    let mut origins = Vec::with_capacity(module.machines.len());
    let mut boundary_origins = Vec::with_capacity(module.interfaces.boundary_machines.len());
    let mut structures = Vec::new();
    let mut constructed = Vec::new();
    for machine in &module.machines {
        for operation in machine.operations() {
            if let OperationKind::SelectMachine { descriptor } = operation.kind {
                constructed.push(((machine.id, operation.id), descriptor));
            }
        }
    }
    if constructed.len() > 1 && !constructed.windows(2).all(|rows| rows[0].0 < rows[1].0) {
        if !constructed.windows(2).all(|rows| rows[0].0 <= rows[1].0) {
            constructed.sort_unstable_by_key(|(site, _)| *site);
        }
        if constructed.windows(2).any(|rows| rows[0].0 == rows[1].0) {
            return Err("published selection repeats a descriptor construction coordinate".into());
        }
    }
    // Establish original declarations before checking calls into a folded body.
    for join in &packet.joins {
        match join {
            SelectionJoin::Machine {
                declaration: source,
                machine,
                head,
            } => {
                declaration(packet, *source)?;
                let body = module
                    .machine(*machine)
                    .ok_or("source selection origin has no emitted machine")?;
                if body.block(head).is_none() {
                    return Err("source selection origin has no actual machine head".into());
                }
                origins.push(((*machine, *source), *head));
            }
            SelectionJoin::Boundary {
                declaration: source,
                boundary,
            } => {
                let source_id = *source;
                let source = declaration(packet, source_id)?;
                let row = module
                    .boundary_machine(*boundary)
                    .and_then(|row| row.declaration.as_ref())
                    .ok_or("source selection boundary has no checked declaration")?;
                if module.identities.text(row.source.semantic_declaration)
                    != Some(source.identity.as_ref())
                {
                    return Err(
                        "source selection boundary differs from its checked semantic declaration"
                            .into(),
                    );
                }
                boundary_origins.push((*boundary, source_id));
            }
            SelectionJoin::Structure {
                declaration: source,
                structural_type,
                storage_identity,
            } => {
                declaration(packet, *source)?;
                let row = terminal_psi::find_structural_type(
                    &module.types.structural_types,
                    *structural_type,
                )
                .ok_or("source selection structure has no emitted carrier")?;
                if module.identities.text(row.identity) != Some(storage_identity.as_ref()) {
                    return Err(
                        "source selection structure differs from its applied storage identity"
                            .into(),
                    );
                }
                structures.push(((*structural_type, *source), row));
            }
            SelectionJoin::Invocation { .. }
            | SelectionJoin::Descriptor { .. }
            | SelectionJoin::FoldedCall { .. } => (),
        }
    }
    if structures.len() > 1 && !structures.windows(2).all(|rows| rows[0].0 < rows[1].0) {
        if !structures.windows(2).all(|rows| rows[0].0 <= rows[1].0) {
            structures.sort_unstable_by_key(|(key, _)| *key);
        }
        structures.dedup_by_key(|(key, _)| *key);
    }
    if origins.len() > 1 && !origins.windows(2).all(|rows| rows[0] <= rows[1]) {
        origins.sort_unstable();
    }
    // A declaration starts at one head of an emitted machine, with one
    // exception. When calls that cycle among nested machines are folded into
    // each machine of the cycle, a machine's own declaration starts both at its
    // entry, where outside callers arrive, and at its folded head, where edges
    // inside the cycle arrive. Any other repeated origin is refused.
    let mut last_machine_entry: Option<(MachineId, semantic_vocabulary::BlockId)> = None;
    for rows in origins.chunk_by(|left, right| left.0 == right.0) {
        let ((machine, _), _) = rows[0];
        let entry = match last_machine_entry {
            Some((cached_machine, cached_entry)) if cached_machine == machine => cached_entry,
            _ => {
                let resolved = module
                    .machine(machine)
                    .map(|body| body.entry)
                    .ok_or("source selection origin has no emitted machine")?;
                last_machine_entry = Some((machine, resolved));
                resolved
            }
        };
        let repeated = match rows {
            [_] => false,
            [(_, first), (_, second)] => first == second || (*first != entry && *second != entry),
            [] => true,
            [_, _, _, ..] => true,
        };
        if repeated {
            return Err("source selection repeats a machine origin".into());
        }
    }
    let mut machine_heads: Vec<_> = origins
        .iter()
        .map(|&((machine, _), head)| (machine, head))
        .collect();
    if machine_heads.len() > 1 && !machine_heads.windows(2).all(|pair| pair[0] < pair[1]) {
        machine_heads.sort_unstable();
        if machine_heads.windows(2).any(|pair| pair[0] == pair[1]) {
            return Err(
                "source selection assigns multiple declarations to one machine head".into(),
            );
        }
    }
    if boundary_origins.len() > 1
        && !boundary_origins
            .windows(2)
            .all(|rows| rows[0].0 < rows[1].0)
    {
        if !boundary_origins
            .windows(2)
            .all(|rows| rows[0].0 <= rows[1].0)
        {
            boundary_origins.sort_unstable_by_key(|(key, _)| *key);
        }
        if boundary_origins
            .windows(2)
            .any(|rows| rows[0].0 == rows[1].0)
        {
            return Err("source selection repeats a boundary origin".into());
        }
    }
    let mut origin_cursor = 0usize;
    for machine in &module.machines {
        let checked = machine
            .declaration
            .as_ref()
            .ok_or("source selection machine has no checked semantic declaration")?;
        let start = if origins
            .get(origin_cursor)
            .is_some_and(|((id, _), _)| *id == machine.id)
            && (origin_cursor == 0 || origins[origin_cursor - 1].0.0 != machine.id)
        {
            origin_cursor
        } else if !origins
            .first()
            .is_some_and(|((id, _), _)| machine.id >= *id)
            || origins.last().is_some_and(|((id, _), _)| machine.id > *id)
        {
            origins.len()
        } else if origins[0].0.0 == machine.id {
            0
        } else if origins.len() == 2 {
            1
        } else {
            1 + origins[1..].partition_point(|((id, _), _)| *id < machine.id)
        };
        let mut cursor = start;
        let mut matched_declaration = false;
        while let Some(&((id, decl_id), head)) = origins.get(cursor) {
            if id != machine.id {
                break;
            }
            if !matched_declaration
                && head == machine.entry
                && packet.declarations.get(decl_id).is_some_and(|row| {
                    module.identities.text(checked.semantic_declaration)
                        == Some(row.identity.as_ref())
                })
            {
                matched_declaration = true;
            }
            cursor += 1;
        }
        origin_cursor = cursor;
        if !matched_declaration {
            return Err("published machine origins omit its checked semantic declaration".into());
        }
    }
    if module.interfaces.boundary_machines.iter().any(|row| {
        !is_generated_accessor(&generated_accessors, row.id)
            && lookup_boundary_origin(&boundary_origins, row.id).is_none()
    }) {
        return Err("published boundary has no source selection origin".into());
    }
    let mut covered_calls = vec![false; calls.len()];
    let mut covered_values = vec![false; constructed.len()];
    let mut joined_questions = Vec::with_capacity(calls.len() + constructed.len());
    let mut folded_edges = Vec::new();
    for join in &packet.joins {
        match join {
            SelectionJoin::Invocation {
                question: id,
                original_caller,
                machine,
                site,
                target,
            } => {
                let row = published_question(packet, *id)?;
                let call_index = lookup_index(&calls, (*machine, *site))
                    .ok_or("invocation selection names no actual emitted call")?;
                let actual = &calls[call_index].1;
                match *site {
                    CallableInvocationSite::CleanupAction { .. } => {
                        if row.occurrence.lexical_owner != *original_caller {
                            return Err("cleanup selection differs from its exact carrier application or author".into());
                        }
                        cleanup_author(module, packet, actual, &structures, row)?;
                    }
                    CallableInvocationSite::Invocation(_) => {
                        if row.occurrence.lexical_owner != *original_caller
                            || origin(&origins, *machine, *original_caller).is_none()
                        {
                            return Err(
                                "invocation selection lost its original lexical caller".into()
                            );
                        }
                    }
                }
                if actual.target != *target {
                    return Err(
                        "invocation selection differs from its actual emitted target".into(),
                    );
                }
                if let SelectionReference::Declaration(selected) = &row.selected {
                    let same = match target {
                        SelectionCallTarget::Declared(TargetMachineCallable::Machine(target)) => {
                            is_machine_entry_origin(module, &origins, *target, *selected)
                        }
                        SelectionCallTarget::Declared(TargetMachineCallable::Boundary(target)) => {
                            lookup_boundary_origin(&boundary_origins, *target) == Some(selected)
                        }
                        SelectionCallTarget::Selected { contract, .. } => module
                            .execution
                            .callables
                            .contract(*contract)
                            .is_some_and(|contract| {
                                packet
                                    .declarations
                                    .get(*selected)
                                    .and_then(|row| row.callable_identity.as_deref())
                                    .is_some_and(|identity| {
                                        module.identities.text(contract.identity) == Some(identity)
                                    })
                            }),
                    };
                    if !same {
                        return Err(
                            "invocation selection lost its exact selected source declaration"
                                .into(),
                        );
                    }
                }
                if let SelectionReference::RuntimeContract { identity } = &row.selected {
                    let same = match target {
                        SelectionCallTarget::Selected { contract, .. } => module
                            .execution
                            .callables
                            .contract(*contract)
                            .is_some_and(|contract| {
                                module.identities.text(contract.identity) == Some(identity.as_ref())
                            }),
                        SelectionCallTarget::Declared(_) => false,
                    };
                    if !same {
                        return Err(
                            "runtime call selection differs from its actual callable contract"
                                .into(),
                        );
                    }
                }
                if matches!(
                    &row.selected,
                    SelectionReference::ProductInput { .. } | SelectionReference::Intrinsic { .. }
                ) {
                    return Err("invocation selection has no checked source callable".into());
                }
                if std::mem::replace(&mut covered_calls[call_index], true) {
                    return Err("invocation selection repeats an emitted call".into());
                }
                joined_questions.push(*id);
            }
            SelectionJoin::Descriptor {
                question: id,
                machine,
                operation,
                descriptor,
                selected,
            } => {
                let row = published_question(packet, *id)?;
                declaration(packet, *selected)?;
                let constructed_index = lookup_index(&constructed, (*machine, *operation))
                    .filter(|&index| &constructed[index].1 == descriptor)
                    .filter(|_| {
                        row.selected == SelectionReference::Declaration(*selected)
                            && origin(&origins, *machine, row.occurrence.lexical_owner).is_some()
                    })
                    .ok_or("descriptor selection differs from its actual construction")?;
                let value = module
                    .execution
                    .callables
                    .descriptor(*descriptor)
                    .ok_or("descriptor selection names no descriptor")?;
                if !is_machine_entry_origin(module, &origins, value.machine, *selected) {
                    return Err(
                        "descriptor selection lost its original selected declaration".into(),
                    );
                }
                if std::mem::replace(&mut covered_values[constructed_index], true) {
                    return Err("descriptor selection repeats a construction".into());
                }
                joined_questions.push(*id);
            }
            SelectionJoin::FoldedCall {
                question: id,
                original_caller,
                original_target,
                machine,
                edge,
                head,
            } => {
                let row = published_question(packet, *id)?;
                let selected = match row.selected {
                    SelectionReference::Declaration(selected) => selected == *original_target,
                    SelectionReference::LocalBinding { .. } => true,
                    SelectionReference::RuntimeContract { .. }
                    | SelectionReference::ProductInput { .. }
                    | SelectionReference::Intrinsic { .. } => false,
                };
                if row.occurrence.lexical_owner != *original_caller
                    || !selected
                    || origin(&origins, *machine, *original_caller).is_none()
                    || !origin_heads(&origins, *machine, *original_target)
                        .iter()
                        .any(|(_, target_head)| target_head == head)
                {
                    return Err(
                        "folded selection lost its original caller, target or actual head".into(),
                    );
                }
                let body = module
                    .machine(*machine)
                    .ok_or("folded selection has no emitted body")?;
                if !body
                    .blocks
                    .iter()
                    .any(|block| block.terminator.has_successor_edge(*edge, *head))
                {
                    return Err("folded selection has no actual head edge".into());
                }
                folded_edges.push((*machine, *edge));
                joined_questions.push(*id);
            }
            SelectionJoin::Machine { .. }
            | SelectionJoin::Boundary { .. }
            | SelectionJoin::Structure { .. } => (),
        }
    }
    if folded_edges.len() > 1 && !folded_edges.windows(2).all(|rows| rows[0] < rows[1]) {
        if !folded_edges.windows(2).all(|rows| rows[0] <= rows[1]) {
            folded_edges.sort_unstable();
        }
        if folded_edges.windows(2).any(|rows| rows[0] == rows[1]) {
            return Err("folded selection repeats an emitted head edge".into());
        }
    }
    if let Some(position) = covered_calls.iter().position(|covered| !covered) {
        return Err(format!(
            "published invocation {:?} lacks its exact source selection question",
            calls[position].0,
        ));
    }
    if covered_values.contains(&false) {
        return Err(
            "published descriptor construction lacks its exact source selection question".into(),
        );
    }
    if joined_questions.len() > 1 && !joined_questions.windows(2).all(|pair| pair[0] < pair[1]) {
        if !joined_questions.is_sorted() {
            joined_questions.sort_unstable();
        }
        joined_questions.dedup();
    }
    for (id, row) in packet.questions.iter() {
        if row.form != SelectionForm::Published {
            continue;
        }
        if let SelectionRole::ProductDesignation(designation) = &row.role {
            let Some(emitted) = designation.site else {
                return Err("published Product designation has no emitted Build site".into());
            };
            let site = CallableInvocationSite::Invocation(
                semantic_vocabulary::InvocationSite::Operation(emitted.operation),
            );
            if lookup(&calls, (emitted.machine, site)).map(|call| call.target)
                != Some(SelectionCallTarget::Declared(
                    TargetMachineCallable::Boundary(emitted.boundary),
                ))
            {
                return Err("Product designation has no actual Build boundary occurrence".into());
            }
        } else if matches!(
            row.selected,
            SelectionReference::Declaration(_) | SelectionReference::RuntimeContract { .. }
        ) && matches!(
            row.role,
            SelectionRole::Executable | SelectionRole::MachineValue
        ) && !contains_sorted_question_id(&joined_questions, id)
        {
            return Err(format!(
                "published executable question {id} has no actual emitted association"
            ));
        }
    }
    Ok(())
}

fn contains_sorted_question_id(ids: &[SelectionQuestionId], target: SelectionQuestionId) -> bool {
    let Some(&first) = ids.first() else {
        return false;
    };
    if target < first {
        return false;
    }
    if target == first {
        return true;
    }
    let last_index = ids.len() - 1;
    let last = ids[last_index];
    if target > last {
        return false;
    }
    if target == last {
        return true;
    }
    if last_index <= 1 {
        return false;
    }
    ids[1..last_index].binary_search(&target).is_ok()
}

enum AbsentInvocationConsent {}

impl InvocationSelectionConsent for AbsentInvocationConsent {
    fn allows_question(
        &self,
        _artifact: terminal_codec::TerminalExecutionView<'_>,
        _question: SelectionQuestionId,
    ) -> bool {
        match *self {}
    }
}

pub fn admit_selection_questions<A: DeclarationSelectionAuthority + ?Sized>(
    module: &TerminalModule,
    packet: &SelectionQuestions,
    authorities: &SelectionAuthorities<'_, A>,
) -> Result<(), String> {
    admit_questions(
        module,
        packet,
        authorities,
        None::<(
            terminal_codec::TerminalExecutionView<'_>,
            &AbsentInvocationConsent,
        )>,
    )
}

/// Admit the source-issued companion with exact invocation consent. Package
/// dependency policy remains independently owed for every owned declaration.
pub fn admit_selection_questions_with_consent<A: DeclarationSelectionAuthority + ?Sized>(
    artifact: terminal_codec::TerminalExecutionView<'_>,
    packet: &SelectionQuestions,
    authorities: &SelectionAuthorities<'_, A>,
    consent: Option<&(impl InvocationSelectionConsent + ?Sized)>,
) -> Result<(), String> {
    admit_questions(
        artifact.module(),
        packet,
        authorities,
        consent.map(|consent| (artifact, consent)),
    )
}

fn admit_questions<A: DeclarationSelectionAuthority + ?Sized>(
    module: &TerminalModule,
    packet: &SelectionQuestions,
    authorities: &SelectionAuthorities<'_, A>,
    consent: Option<(
        terminal_codec::TerminalExecutionView<'_>,
        &(impl InvocationSelectionConsent + ?Sized),
    )>,
) -> Result<(), String> {
    validate_selection_questions(module, packet)?;
    for (id, row) in packet.questions.iter() {
        (|| -> Result<(), String> {
            let requester = declaration(packet, row.occurrence.lexical_owner)?;
            let build_question = row.purpose == SelectionPurpose::Build
                && !matches!(row.role, SelectionRole::ProductDesignation(_));
            // An inert designated Product input asks only to retain its exact
            // request. It selects no declaration before Product admission.
            let deferred_product_input = row.purpose == SelectionPurpose::Product
                && matches!(
                    (&row.role, &row.selected),
                    (
                        SelectionRole::ProductDesignation(_),
                        SelectionReference::ProductInput { .. }
                    )
                );
            let requester_consented = requester.custody == DeclarationCustody::UnownedUser
                && requester.purpose == SelectionPurpose::Build
                && module.identities.invocation_scope().is_some()
                && (build_question || deferred_product_input)
                && consent.is_some_and(|(artifact, consent)| consent.allows_question(artifact, id));
            // A local binder or deferred input still needs its exact Build
            // requester's consent; neither creates missing package custody.
            if !requester_consented {
                declaration_scope::require_declaration_selection(
                    requester.custody,
                    requester.custody,
                    None::<&A>,
                )?;
            }
            match &row.selected {
                SelectionReference::ProductInput { .. }
                | SelectionReference::RuntimeContract { .. }
                | SelectionReference::LocalBinding { .. } => (),
                SelectionReference::Intrinsic { .. } => {
                    if !requester_consented {
                        declaration_scope::require_declaration_selection(
                            requester.custody,
                            DeclarationCustody::Toolchain,
                            authorities.for_purpose(row.purpose),
                        )?;
                    }
                }
                SelectionReference::Declaration(selected) => {
                    let owner = declaration(packet, *selected)?;
                    let same_package = matches!((requester.custody, owner.custody),
                        (DeclarationCustody::Package(a), DeclarationCustody::Package(b)) if a == b);
                    // Cross-package selections always target Product declarations; a package's
                    // Build declarations are private to that package.
                    let required_purpose = if same_package {
                        row.purpose
                    } else {
                        SelectionPurpose::Product
                    };
                    if matches!(owner.custody, DeclarationCustody::Package(_))
                        && owner.purpose != required_purpose
                    {
                        return Err(format!(
                            "selection question {id} selects a declaration from the wrong Build/Product source context"
                        ));
                    }
                    let selected_consented = requester_consented
                        && build_question
                        && match owner.custody {
                            DeclarationCustody::UnownedUser => {
                                owner.purpose == SelectionPurpose::Build
                            }
                            DeclarationCustody::Toolchain => true,
                            DeclarationCustody::Package(_) => consent.is_some_and(|(artifact, consent)| {
                                consent.allows_supplied_library(artifact, packet, id)
                            }),
                            DeclarationCustody::Missing
                            | DeclarationCustody::ToolchainContract => false,
                        };
                    if !selected_consented {
                        declaration_scope::require_declaration_selection(
                            requester.custody,
                            owner.custody,
                            authorities.for_purpose(row.purpose),
                        )?;
                    }
                }
            }
            Ok(())
        })()
        .map_err(|reason| question_failure(packet, id, row, reason))?;
    }
    Ok(())
}
