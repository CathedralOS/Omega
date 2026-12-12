/*
How each machine may leave: whether some path completes normally, and the
crash routes it publishes. Both are read from structure, as a fixed point
over the call graph, once every body is read. Nothing here proves a route possible or impossible:
disproving a route is the checker's work, so a route that structure reaches
is kept.

The header selects the published crash ceiling. A closed empty ceiling
publishes no routes. When lowering requests inference, every cause the
body reaches contributes a route with the guard `Truth`. Callers need only
the causes while settling their own rows. The published table retains the
authored guards for the checker.

Published service reach follows the same page: "published reach = authored
ceiling, when a clause is present; published reach = derived body reach,
otherwise", where "derived body reach = normalize(contributions from calls)"
and "Reach derivation computes conservative fixed points over recursive
checked-call components." A call of a machine contributes what that machine
publishes; a boundary call contributes "its requirement's explicit reach
ceiling", never the called trait's own identity. Whether a derived reach fits
a written ceiling is the checker's judgment, made on the published rows; a
row is only published here.

Published synchronous entries (`invokes`) are the same derivation on a second
axis (`Axis`): "the callee's published `invokes` joins the caller's, as its
reach does". A written clause is the published ceiling, an omitted one on a
checked body publishes what its calls contribute, and a boundary call
contributes its requirement's row, where omission is "No synchronous entry".
A call of a requirement is "not itself an entry", so nothing in the subset
this route reads originates an entry: a row is non-empty only where a clause
was written.
*/

use arena::IdTable;
use semantic_vocabulary::{CrashCause, MachineId, ServiceId};
use terminal_check_tables::{Checked, Construct};
use terminal_psi::{CrashRouteBucket, CrashRouteGuard};

use crate::body::{
    Axis, Body, CallTarget, Ceiling, CrashCeiling, Expression, ExpressionKind, Signatures,
    Statement, Target,
};
use crate::canonical;
use crate::components::{Components, index};
use crate::{Unserved, refuse};
use terminal_check_tables::Refusal;

/// Call-visible outcomes in this compilation's fixed source unit.
#[derive(Debug, Clone, PartialEq)]
pub struct Outcome {
    /// Published suspension and blocking, independently bounded by the header.
    pub operational: [bool; 2],
    /// A normal return is possible under what callers may know. A local
    /// checked body can exclude it; an opaque contract cannot borrow the
    /// selected body's stronger outcome.
    pub completes_normally: bool,
    /// The published crash routes in canonical form, over the formals.
    pub crash_routes: Vec<CrashRouteBucket>,
    /// The service reach a caller may rely on, strictly increasing: the
    /// written ceiling, or what the body's calls contribute.
    pub service_reach: Vec<ServiceId>,
    /// The synchronous entries a caller is charged, strictly increasing:
    /// the written `invokes` ceiling, or what the body's calls contribute.
    pub synchronous_entries: Vec<ServiceId>,
}

/// The outcomes of every machine, indexed by `MachineId`.
///
/// Effect rows start empty and grow as bodies contribute their own effects
/// and those of callees. An ordinary call keeps a normal continuation unless
/// the callee's visible contract excludes one. In particular, recursion alone
/// cannot make a following instruction unreachable for source checking.
///
/// The walk follows `components`, the call components of these bodies, with
/// callees' components first, so a body outside a call cycle is walked once,
/// against its callees' final rows, whatever the declaration order. Only a
/// cycle iterates, as effects.md says: "Reach derivation computes
/// conservative fixed points over recursive checked-call components." The
/// component graph holds every call a body names, so it covers every row a
/// walk reads, including a call reached only once an earlier call is found
/// to complete. Its least fixed point is the one whole-program rounds reach.
///
/// When bodies refuse, the refusal of the lowest `MachineId` is returned, so
/// the diagnostic does not depend on the order in which rows settle.
///
/// A machine in `requirements` is a requirement's contract and has no body:
/// its member may return, and it may crash only as its authored ceiling says.
/// Source body summaries are restricted to `local_bodies`; all other rows
/// retain a possible normal return while their actual bodies are still walked
/// for service, crash and operational contributions.
#[allow(clippy::too_many_arguments)]
pub(crate) fn outcomes(
    bodies: &IdTable<MachineId, Body>,
    signatures: Signatures<'_>,
    requirements: &[MachineId],
    non_returning_requirements: &[MachineId],
    callables: &crate::callables::CallableNamespace,
    local_bodies: Option<&[MachineId]>,
    inhabitation: &terminal_semantics::inhabitation::Inhabitation,
    components: &Components,
) -> Checked<IdTable<MachineId, Outcome>> {
    let mut walk = Walk::new(
        bodies,
        signatures,
        requirements,
        non_returning_requirements,
        callables,
        local_bodies,
        inhabitation,
    )?;
    walk.settle(bodies, components)?;
    walk.table()
}

/// `outcomes`, with the number of body walks it took; `by_rounds` instead
/// walks every body in identity order each round until no row changes, the
/// whole-program fixed point the callee-first walk must agree with.
#[cfg(test)]
pub(crate) fn counted_outcomes(
    bodies: &IdTable<MachineId, Body>,
    signatures: Signatures<'_>,
    requirements: &[MachineId],
    local_bodies: Option<&[MachineId]>,
    inhabitation: &terminal_semantics::inhabitation::Inhabitation,
    by_rounds: bool,
) -> Checked<(IdTable<MachineId, Outcome>, usize)> {
    let callables = crate::callables::CallableNamespace::default();
    let mut walk = Walk::new(
        bodies,
        signatures,
        requirements,
        &[],
        &callables,
        local_bodies,
        inhabitation,
    )?;
    if by_rounds {
        loop {
            let mut changed = false;
            for (machine, body) in bodies.iter() {
                changed |= walk.visit(machine, body)?;
            }
            if !changed {
                break;
            }
        }
    } else {
        walk.settle(bodies, &crate::components::discover(bodies)?)?;
    }
    Ok((walk.table()?, walk.visits))
}

/// Compact 2-bit set of `CrashCause` values (Trap / Abort), avoiding heap
/// allocations on every machine's reachability row.
#[derive(Clone, Copy, Default, PartialEq, Eq)]
struct CrashCauseSet(u8);

impl CrashCauseSet {
    const ALL: [CrashCause; 2] = [CrashCause::Trap, CrashCause::Abort];

    fn bit(cause: CrashCause) -> u8 {
        match cause {
            CrashCause::Trap => 1 << 0,
            CrashCause::Abort => 1 << 1,
        }
    }

    fn new() -> Self {
        Self(0)
    }

    fn clear(&mut self) {
        self.0 = 0;
    }

    fn insert(&mut self, cause: CrashCause) {
        self.0 |= Self::bit(cause);
    }

    fn extend(&mut self, causes: impl IntoIterator<Item = CrashCause>) {
        for cause in causes {
            self.insert(cause);
        }
    }

    fn contains(&self, cause: &CrashCause) -> bool {
        (self.0 & Self::bit(*cause)) != 0
    }

    fn union(&mut self, other: Self) {
        self.0 |= other.0;
    }

    // A requirement that defers its routes to its selected member can
    // contribute either cause during generic checking.
    fn inferred(self, requirement: bool) -> Self {
        if requirement {
            Self(Self::bit(CrashCause::Trap) | Self::bit(CrashCause::Abort))
        } else {
            self
        }
    }

    fn iter(&self) -> impl Iterator<Item = &CrashCause> {
        let bits = self.0;
        Self::ALL
            .iter()
            .filter(move |cause| (bits & Self::bit(**cause)) != 0)
    }
}

// Indexed once with the outcome so calls need no requirement roster scan.
#[derive(Clone, Copy, Default, PartialEq)]
enum BodyKind {
    #[default]
    External,
    Local,
    Requirement {
        returns: bool,
    },
}

impl BodyKind {
    fn is_requirement(self) -> bool {
        matches!(self, Self::Requirement { .. })
    }
}

/// What structure reaches in one body, against the table as it stands.
#[derive(Clone, Default, PartialEq)]
struct Reached {
    kind: BodyKind,
    operational: [bool; 2],
    completes_normally: bool,
    /// Every cause a path of the body may crash with, from a `crash`
    /// statement, a Trapping operation or a callee that may.
    causes: CrashCauseSet,
    /// What the body's calls contribute on each ceiling axis, by `Axis`.
    contributed: [Contributed; 2],
}

/// What a body's calls contribute on one ceiling axis.
#[derive(Clone, Default, PartialEq)]
struct Contributed {
    /// Every service a call contributes; strictly increasing once the
    /// body's walk ends.
    services: Vec<ServiceId>,
    /// Some call in the body is of a requirement that omits the clause and
    /// defers the row to its selected member, or of a machine that
    /// publishes such a call.
    open: bool,
}

impl Contributed {
    fn include(&mut self, ceiling: &Ceiling, reached: &Self, requirement: bool) {
        match ceiling {
            Ceiling::Authored(services) => self.services.extend_from_slice(services),
            Ceiling::Inferred => {
                self.services.extend_from_slice(&reached.services);
                self.open |= reached.open || requirement;
            }
        }
    }
}

// Case indices are zero-based. The first 64 fit in the dispatch itself.
// Store only occupied words above that range, even for sparse rosters.
struct CaseProgress {
    closed: u64,
    higher_words: Box<[CaseWord]>,
}

struct CaseWord {
    index: usize,
    closed: u64,
}

struct CaseFlag<'a> {
    word: &'a mut u64,
    bit: u64,
}

impl CaseFlag<'_> {
    fn closed(&self) -> bool {
        *self.word & self.bit != 0
    }

    fn close(self) {
        *self.word |= self.bit;
    }
}

impl CaseProgress {
    const WIDTH: usize = u64::BITS as usize;

    fn new(cases: impl Iterator<Item = usize>) -> Self {
        let mut higher_words: Vec<CaseWord> = Vec::new();
        for case in cases {
            let index = case / Self::WIDTH;
            // Consecutive alternatives commonly share a word.
            if index != 0 && higher_words.last().is_none_or(|word| word.index != index) {
                higher_words.push(CaseWord { index, closed: 0 });
            }
        }
        higher_words.sort_unstable_by_key(|word| word.index);
        higher_words.dedup_by_key(|word| word.index);
        Self {
            closed: 0,
            higher_words: higher_words.into_boxed_slice(),
        }
    }

    // Keep the same word through the guard and body so closing an arm
    // never needs a second search.
    fn flag(&mut self, case: usize) -> CaseFlag<'_> {
        let word = if case < Self::WIDTH {
            &mut self.closed
        } else {
            let position = self
                .higher_words
                .binary_search_by_key(&(case / Self::WIDTH), |word| word.index)
                .expect("an alternative names a case indexed for this dispatch");
            &mut self.higher_words[position].closed
        };
        CaseFlag {
            word,
            bit: 1u64 << (case % Self::WIDTH),
        }
    }
}

struct Walk<'b> {
    signatures: Signatures<'b>,
    callables: &'b crate::callables::CallableNamespace,
    inhabitation: &'b terminal_semantics::inhabitation::Inhabitation,
    reached: IdTable<MachineId, Reached>,
    /// Every cause a path of the body being walked may crash with.
    causes: CrashCauseSet,
    /// What the calls of the body being walked contribute on each axis, in
    /// the order met; sorted when the body's walk ends.
    contributed: [Contributed; 2],
    operational: [bool; 2],
    /// Whether a `transition` inside a block-valued arm can return normally
    /// from the enclosing machine, even though the block itself does not fall
    /// through to its enclosing expression.
    returned_normally: bool,
    #[cfg(test)]
    visits: usize,
}

impl<'b> Walk<'b> {
    #[allow(clippy::too_many_arguments)]
    fn new(
        bodies: &IdTable<MachineId, Body>,
        signatures: Signatures<'b>,
        requirements: &[MachineId],
        non_returning_requirements: &[MachineId],
        callables: &'b crate::callables::CallableNamespace,
        local_bodies: Option<&[MachineId]>,
        inhabitation: &'b terminal_semantics::inhabitation::Inhabitation,
    ) -> Checked<Self> {
        // A closed-body input has no source-unit boundary. Source compilations
        // supply their exact local-body roster, independently of whether result
        // facts can be published as additional clauses of those bodies.
        let mut reached = bodies.map(|_, _| Reached {
            kind: if local_bodies.is_none() {
                BodyKind::Local
            } else {
                BodyKind::External
            },
            ..Reached::default()
        });
        for &machine in local_bodies.unwrap_or_default() {
            reached
                .get_mut(machine)
                .ok_or_else(|| {
                    crate::publication::identity(machine, "local body summary outside the module")
                })?
                .kind = BodyKind::Local;
        }
        for &machine in requirements {
            if let Some(row) = reached.get_mut(machine) {
                row.kind = BodyKind::Requirement { returns: true };
            }
        }
        for &machine in non_returning_requirements {
            if let Some(row) = reached.get_mut(machine)
                && row.kind.is_requirement()
            {
                row.kind = BodyKind::Requirement { returns: false };
            }
        }
        Ok(Walk {
            signatures,
            callables,
            inhabitation,
            reached,
            causes: CrashCauseSet::new(),
            contributed: Default::default(),
            operational: [false; 2],
            returned_normally: false,
            #[cfg(test)]
            visits: 0,
        })
    }

    /// Settles every row, one call component at a time with callees first.
    /// Inside a cycle a member is walked again only when a callee in the same
    /// component changed its row since the member was last walked.
    fn settle(
        &mut self,
        bodies: &IdTable<MachineId, Body>,
        components: &Components,
    ) -> Checked<()> {
        #[derive(Clone, Copy, PartialEq)]
        enum VisitState {
            Pending,
            Settled,
            Refused,
        }

        // Components partition the machine table. Each cycle starts with
        // every member pending. Acyclic members need only a single visit.
        let mut states: Box<[VisitState]> = Box::default();
        let mut refusal: Option<(MachineId, Refusal)> = None;
        for (members, cyclic) in components.callee_first() {
            if cyclic && states.is_empty() {
                states = vec![VisitState::Pending; bodies.len()].into_boxed_slice();
            }
            let mut pending = members.len();
            while pending > 0 {
                for &machine in members {
                    if pending == 0 {
                        break;
                    }
                    let member = index(machine);
                    if cyclic {
                        if states[member] != VisitState::Pending {
                            continue;
                        }
                        states[member] = VisitState::Settled;
                    }
                    pending -= 1;
                    let body =
                        terminal_check_tables::row(bodies, machine, machine, Construct::Machine)?;
                    match self.visit(machine, body) {
                        Ok(true) if cyclic => {
                            for caller in components.callers(member) {
                                if components.same_component(caller, member)
                                    && states[caller] == VisitState::Settled
                                {
                                    states[caller] = VisitState::Pending;
                                    pending += 1;
                                }
                            }
                        }
                        Ok(_) => {}
                        // Keep the previous row and continue only to select
                        // the lowest refusing machine.
                        Err(error) => {
                            if cyclic {
                                states[member] = VisitState::Refused;
                            }
                            if refusal.as_ref().is_none_or(|(first, _)| machine < *first) {
                                refusal = Some((machine, error));
                            }
                        }
                    }
                }
            }
        }
        match refusal {
            Some((_, error)) => Err(error),
            None => Ok(()),
        }
    }

    /// Walks `machine`'s body against the table as it stands; true when its
    /// row changed.
    fn visit(&mut self, machine: MachineId, body: &Body) -> Checked<bool> {
        #[cfg(test)]
        {
            self.visits += 1;
        }
        self.causes.clear();
        for row in &mut self.contributed {
            row.services.clear();
            row.open = false;
        }
        self.operational = [false; 2];
        self.returned_normally = false;
        let declared_empty = crate::body::inhabitation::excludes_result(
            self.inhabitation,
            self.signatures.get(machine.into(), machine)?.result,
        );
        let kind = self
            .reached
            .get(machine)
            .ok_or_else(|| crate::publication::identity(machine, "callee outside the module"))?
            .kind;
        let completes_normally = match kind {
            BodyKind::Requirement { returns } => !declared_empty && returns,
            BodyKind::Local | BodyKind::External => {
                // Always walk the body for its other effects. Only its
                // normal-completion inference is private to the unit.
                let completes =
                    self.statements(machine, &body.statements, false)? || self.returned_normally;
                !declared_empty && (completes || kind == BodyKind::External)
            }
        };
        for row in &mut self.contributed {
            row.services.sort_unstable();
            row.services.dedup();
        }
        let slot = self
            .reached
            .get_mut(machine)
            .expect("walked machine has a reached row");
        let mut found = Reached {
            kind,
            operational: self.operational,
            completes_normally,
            causes: self.causes,
            contributed: std::mem::take(&mut self.contributed),
        };
        let changed = *slot != found;
        if changed {
            std::mem::swap(slot, &mut found);
        }
        // Keep the displaced or unchanged buffers for the next body walk.
        self.contributed = found.contributed;
        Ok(changed)
    }

    /// Materialize guarded routes only once the effects have settled.
    fn table(&self) -> Checked<IdTable<MachineId, Outcome>> {
        let mut table = IdTable::default();
        for (machine, reached) in self.reached.iter() {
            let signature = self.signatures.get(machine.into(), machine)?;
            let crash_routes = match &signature.crashes {
                CrashCeiling::Authored(routes) => {
                    self.signatures
                        .relax_crash_routes(machine, routes, |cause| {
                            reached.causes.contains(&cause)
                        })
                }
                CrashCeiling::Inferred => {
                    let causes = reached.causes.inferred(reached.kind.is_requirement());
                    canonical::routes(causes.iter().map(|cause| (*cause, CrashRouteGuard::Truth)))
                }
                CrashCeiling::DeclaredNone => Vec::new(),
            };
            // Open callback reach stays deferred to the lowered-form checker.
            // It cannot yet substitute deferred invokes ceilings.
            if matches!(signature.invokes, Ceiling::Authored(_))
                && reached.contributed[Axis::Entries as usize].open
            {
                return Err(refuse(
                    machine,
                    Construct::Machine,
                    Unserved::Machine("invokes ceiling over a requirement that defers its entries"),
                ));
            }
            let published = |axis: Axis| match signature.ceiling(axis) {
                Ceiling::Authored(services) => services.clone(),
                Ceiling::Inferred => reached.contributed[axis as usize].services.clone(),
            };
            table.push(Outcome {
                operational: signature.operational.published(reached.operational),
                completes_normally: reached.completes_normally,
                crash_routes,
                service_reach: published(Axis::Reach),
                synchronous_entries: published(Axis::Entries),
            });
        }
        Ok(table)
    }

    /// Whether the statements can fall through to a normal completion or
    /// complete normally in an arm. Statements after a no-successor exit are
    /// not reached, so they contribute nothing; lowering leaves them out
    /// (`lower`, `body`).
    fn statements(
        &mut self,
        machine: MachineId,
        statements: &[Statement],
        in_block: bool,
    ) -> Checked<bool> {
        let mut normal = false;
        for statement in statements {
            match statement {
                Statement::Observe { value, .. }
                | Statement::Bind { value, .. }
                | Statement::Decompose { subject: value }
                | Statement::ProveCase { subject: value, .. } => {
                    if !self.expression(machine, value)? {
                        return Ok(normal);
                    }
                }
                Statement::RegisterAccess { inputs, .. } => {
                    for input in inputs {
                        if !self.expression(machine, input)? {
                            return Ok(normal);
                        }
                    }
                }
                Statement::GlobalDescriptorTable { operand, .. }
                | Statement::FxState { operand, .. } => {
                    if !self.expression(machine, operand)? {
                        return Ok(normal);
                    }
                }
                Statement::PrivilegeExit {
                    operands,
                    frame,
                    restored_registers,
                    ..
                } => {
                    for operand in operands {
                        if !self.expression(machine, operand)? {
                            return Ok(normal);
                        }
                    }
                    if let Some((frame_expr, _)) = frame
                        && !self.expression(machine, frame_expr)?
                    {
                        return Ok(normal);
                    }
                    if let Some((regs_expr, _)) = restored_registers
                        && !self.expression(machine, regs_expr)?
                    {
                        return Ok(normal);
                    }
                    // Non-local privilege exit never falls through to subsequent statements.
                    return Ok(normal);
                }
                Statement::Store {
                    destination, value, ..
                } => {
                    if !self.expression(machine, destination)? {
                        return Ok(normal);
                    }
                    if !self.expression(machine, value)? {
                        return Ok(normal);
                    }
                }
                Statement::Evaluate { expression, .. } => {
                    if !self.expression(machine, expression)? {
                        return Ok(normal);
                    }
                }
                // These bindings evaluate no value and reach no call.
                Statement::AssemblyRegister { .. }
                | Statement::AssemblyAdjacent { .. }
                | Statement::Declare { .. }
                | Statement::Witness { .. }
                | Statement::CaptureReference { .. } => {}
                Statement::AssemblyGraph { blocks, .. } => {
                    for block in blocks {
                        self.statements(machine, &block.statements, true)?;
                    }
                }
                // Exactly one arm runs and each completes the machine, so
                // the dispatch completes normally when some arm does and
                // nothing follows it.
                Statement::Dispatch {
                    subject,
                    arms,
                    default,
                    ..
                } => {
                    if !self.expression(machine, subject)? {
                        return Ok(normal);
                    }
                    let mut ended_cases =
                        CaseProgress::new(arms.iter().map(|(selector, _, _)| selector.case));
                    for (selector, target, _) in arms {
                        let flag = ended_cases.flag(selector.case);
                        if flag.closed() {
                            continue;
                        }
                        if let Some(condition) = selector.condition.as_deref()
                            && !self.expression(machine, condition)?
                        {
                            flag.close();
                            continue;
                        }
                        normal |= self.target(machine, target)?;
                        if selector.condition.is_none() {
                            flag.close();
                        }
                    }
                    if let Some((target, _)) = default {
                        normal |= self.target(machine, target)?;
                    }
                    if in_block {
                        self.returned_normally |= normal;
                        return Ok(false);
                    }
                    return Ok(normal);
                }
                Statement::Arm { guard, target, .. } => {
                    if let Some(guard) = guard.condition()
                        && !self.expression(machine, guard)?
                    {
                        if in_block {
                            self.returned_normally |= normal;
                            return Ok(false);
                        }
                        return Ok(normal);
                    }
                    normal |= self.target(machine, target)?;
                    if guard.closes_dispatch() {
                        if in_block {
                            self.returned_normally |= normal;
                            return Ok(false);
                        }
                        return Ok(normal);
                    }
                }
            }
        }
        // The last statement fell through: a Unit machine completes here.
        Ok(true)
    }

    fn target(&mut self, machine: MachineId, target: &Target) -> Checked<bool> {
        match target {
            Target::Value(expression) | Target::AssemblyReturn(_, expression) => {
                self.expression(machine, expression)
            }
            Target::Unit => Ok(true),
            Target::Crash(cause) => {
                self.causes.insert(*cause);
                Ok(false)
            }
        }
    }

    /// Records the crash causes of every call in `expression`; false when a
    /// call in it has no normal completion, so evaluation never finishes.
    fn expression(&mut self, machine: MachineId, expression: &Expression) -> Checked<bool> {
        match &expression.kind {
            ExpressionKind::TheoremApplication { .. } | ExpressionKind::Applied { .. } => Ok(true),
            ExpressionKind::Atomic(operation) => {
                for operand in operation.inputs() {
                    if !self.expression(machine, operand)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            ExpressionKind::RegisterAccess { inputs, .. } => {
                for input in inputs {
                    if !self.expression(machine, input)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            ExpressionKind::DescriptorControl(operation) => {
                for (input, _) in operation.inputs() {
                    if !self.expression(machine, input)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            ExpressionKind::SavedSubject(_)
            | ExpressionKind::Integer(_)
            | ExpressionKind::WideInteger(_)
            | ExpressionKind::Float(_)
            | ExpressionKind::ErasedApplication(_)
            | ExpressionKind::ScalarApplication { .. }
            | ExpressionKind::ByteLiteral(_)
            | ExpressionKind::MachineValue { .. }
            | ExpressionKind::NativeCodeLayout { .. }
            | ExpressionKind::MachineAddress { .. }
            | ExpressionKind::CpuSupports(_)
            | ExpressionKind::Boolean(_)
            | ExpressionKind::Slot(_) => Ok(true),
            ExpressionKind::Zero => Ok(!crate::body::inhabitation::excludes_result(
                self.inhabitation,
                expression.result,
            )),
            ExpressionKind::NativeBorrow {
                operand,
                element_count,
                ..
            } => {
                if !self.expression(machine, operand)? {
                    return Ok(false);
                }
                match element_count {
                    Some(count) => self.expression(machine, count),
                    None => Ok(true),
                }
            }
            ExpressionKind::OwnedTemporary { value: operand, .. }
            | ExpressionKind::Not(operand)
            | ExpressionKind::BitwiseNot(operand)
            | ExpressionKind::IntegerBitOp { operand, .. }
            | ExpressionKind::Cast(operand)
            | ExpressionKind::Requalify(operand)
            | ExpressionKind::EstablishActivationClaim {
                committed: operand, ..
            }
            | ExpressionKind::ReleaseActivationClaim { claim: operand }
            | ExpressionKind::Referent(operand)
            | ExpressionKind::Establish { operand, .. }
            | ExpressionKind::RequireValueIndices { operand, .. } => {
                self.expression(machine, operand)
            }
            ExpressionKind::Field { base, .. }
            | ExpressionKind::StorageLocation { place: base, .. }
            | ExpressionKind::CollectionMeasure { base, .. }
            | ExpressionKind::ByteSequencePredicate { base, .. }
            | ExpressionKind::Payload { base, .. }
            | ExpressionKind::IsCase { subject: base, .. }
            | ExpressionKind::EstablishAccessReference { place: base, .. } => {
                self.expression(machine, base)
            }
            ExpressionKind::Borrow { place, window, .. } => {
                if !self.expression(machine, place)? {
                    return Ok(false);
                }
                if let Some(crate::body::BorrowWindow::Runtime { start, end }) = window {
                    return Ok(self.expression(machine, start)? && self.expression(machine, end)?);
                }
                Ok(true)
            }
            ExpressionKind::Block {
                statements, value, ..
            } => {
                if !self.statements(machine, statements, true)? {
                    return Ok(false);
                }
                match value {
                    Some(value) => self.expression(machine, value),
                    None => Ok(true),
                }
            }
            // One arm runs: the match completes when its subject does and
            // some arm does, and every arm's causes are reachable.
            ExpressionKind::Match {
                subjects,
                arms,
                default,
                ..
            } => {
                for subject in subjects {
                    if !self.expression(machine, &subject.value)? {
                        return Ok(false);
                    }
                }
                let mut completes = false;
                let mut ended_cases =
                    CaseProgress::new(arms.iter().filter_map(|(selector, _)| selector.case()));
                let mut reaches_default = true;
                for (selector, arm) in arms {
                    let flag = selector.case().map(|case| ended_cases.flag(case));
                    if flag.as_ref().is_some_and(CaseFlag::closed) {
                        continue;
                    }
                    let test = selector.test();
                    if let Some(condition) = test
                        && !self.expression(machine, condition)?
                    {
                        if let Some(flag) = flag {
                            flag.close();
                            continue;
                        }
                        reaches_default = false;
                        break;
                    }
                    completes |= self.expression(machine, arm)?;
                    if let Some(flag) = flag
                        && test.is_none()
                    {
                        flag.close();
                    }
                }
                if let Some(arm) = default
                    && reaches_default
                {
                    completes |= self.expression(machine, arm)?;
                }
                Ok(completes)
            }
            // Operands in authored order; the establishment itself cannot
            // crash or fail to complete.
            ExpressionKind::Array { elements } => {
                for element in elements {
                    if !self.expression(machine, element)? {
                        return Ok(false);
                    }
                }
                Ok(!crate::body::inhabitation::excludes_result(
                    self.inhabitation,
                    expression.result,
                ))
            }
            ExpressionKind::CpuHint {
                operands: elements, ..
            }
            | ExpressionKind::PackedInteger {
                operands: elements, ..
            } => {
                for element in elements {
                    if !self.expression(machine, element)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            ExpressionKind::CollectionView { base, .. }
            | ExpressionKind::CollectionFixedArray { base, .. } => self.expression(machine, base),
            ExpressionKind::CollectionSubslice {
                base, start, end, ..
            } => {
                for operand in std::iter::once(base.as_ref())
                    .chain(start.as_deref())
                    .chain(end.as_deref())
                {
                    if !self.expression(machine, operand)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            ExpressionKind::Index { base, index, .. }
            | ExpressionKind::ByteElement { base, index, .. }
            | ExpressionKind::ByteWordLoad { base, index, .. } => {
                Ok(self.expression(machine, base)? && self.expression(machine, index)?)
            }
            ExpressionKind::ByteWordStore {
                base, index, value, ..
            } => Ok(self.expression(machine, base)?
                && self.expression(machine, index)?
                && self.expression(machine, value)?),
            ExpressionKind::Record { fields, .. } | ExpressionKind::Case { fields, .. } => {
                for (_, operand) in fields {
                    if !self.expression(machine, operand)? {
                        return Ok(false);
                    }
                }
                Ok(!crate::body::inhabitation::excludes_result(
                    self.inhabitation,
                    expression.result,
                ))
            }
            // A Trapping operation is its own `Trap` site (numeric_values.md,
            // "Policy operators": it "contributes that route to its
            // machine's crash contract like any other Trapping operation").
            ExpressionKind::TestMembership {
                subject, predicate, ..
            } => Ok(self.expression(machine, subject)? && self.expression(machine, predicate)?),
            ExpressionKind::Strict {
                policy,
                left,
                right,
                ..
            } => {
                let completes =
                    self.expression(machine, left)? && self.expression(machine, right)?;
                if *policy == Some(crate::body::Policy::Trapping) {
                    self.causes.insert(CrashCause::Trap);
                }
                Ok(completes)
            }
            // The right operand may be skipped, so the expression completes
            // whenever its left operand does; the right operand's causes are
            // still reachable.
            ExpressionKind::ShortCircuit { left, right, .. } => {
                if !self.expression(machine, left)? {
                    return Ok(false);
                }
                self.expression(machine, right)?;
                Ok(true)
            }
            ExpressionKind::Call {
                callee,
                required_contract,
                arguments,
                ..
            } => {
                if let Some(operand) = callee.operand()
                    && !self.expression(machine, operand)?
                {
                    return Ok(false);
                }
                for argument in arguments {
                    if !self.expression(machine, argument)? {
                        return Ok(false);
                    }
                }
                let callee = match callee {
                    CallTarget::Selected { contract, .. } => {
                        let contract =
                            self.callables.contracts.get(*contract).ok_or_else(|| {
                                crate::publication::identity(
                                    machine,
                                    "selected call has no public contract",
                                )
                            })?;
                        let signature = &contract.signature;
                        for (contributes, published) in self
                            .operational
                            .iter_mut()
                            .zip([contract.envelope.suspends, contract.envelope.blocks])
                        {
                            *contributes |= published;
                        }
                        match &signature.crashes {
                            CrashCeiling::Authored(routes) => {
                                self.causes.extend(routes.iter().map(|bucket| bucket.cause))
                            }
                            CrashCeiling::DeclaredNone => {}
                            CrashCeiling::Inferred => {
                                return Err(crate::publication::identity(
                                    machine,
                                    "selected call has an open crash ceiling",
                                ));
                            }
                        }
                        for axis in Axis::ALL {
                            let Ceiling::Authored(row) = signature.ceiling(axis) else {
                                return Err(crate::publication::identity(
                                    machine,
                                    "selected call has an open operational ceiling",
                                ));
                            };
                            self.contributed[axis as usize]
                                .services
                                .extend_from_slice(row);
                        }
                        return Ok(!crate::body::inhabitation::excludes_result(
                            self.inhabitation,
                            signature.result,
                        ) && !terminal_semantics::inhabitation::predicates_are_false(
                            &signature.ensures,
                        ));
                    }
                    CallTarget::Boundary { boundary, .. } => {
                        let signature = self.signatures.invocation(
                            semantic_vocabulary::TargetMachineCallable::Boundary(*boundary),
                            *required_contract,
                            machine,
                        )?;
                        for (contributes, published) in self
                            .operational
                            .iter_mut()
                            .zip(signature.operational.published([false; 2]))
                        {
                            *contributes |= published;
                        }
                        let routes = signature.declared_crash_routes().ok_or_else(|| {
                            crate::publication::identity(
                                machine,
                                "boundary call has no published crash contract",
                            )
                        })?;
                        self.causes.extend(routes.iter().map(|route| route.cause));
                        for axis in Axis::ALL {
                            let Ceiling::Authored(row) = signature.ceiling(axis) else {
                                return Err(crate::publication::identity(
                                    machine,
                                    "boundary call has an open operational ceiling",
                                ));
                            };
                            self.contributed[axis as usize]
                                .services
                                .extend_from_slice(row);
                        }
                        return Ok(!crate::body::inhabitation::excludes_result(
                            self.inhabitation,
                            signature.result,
                        ) && !terminal_semantics::inhabitation::predicates_are_false(
                            &signature.ensures,
                        ) && (required_contract.is_some()
                            || self.signatures.completion(*boundary, machine)?
                                == semantic_vocabulary::BoundaryCompletion::NormalReturn));
                    }
                    CallTarget::Machine(callee) => callee,
                };
                // The routed contract governs each written axis. An omitted
                // axis falls back to the selected machine's published row.
                let reached = self.reached.get(*callee).ok_or_else(|| {
                    crate::publication::identity(machine, "callee outside the module")
                })?;
                // Every call admits a continuation unless its visible result type,
                // postcondition, or guaranteed `crashes` contract excludes one.
                // The body contributes effects.
                let signature =
                    self.signatures
                        .invocation((*callee).into(), *required_contract, machine)?;
                let completes = !signature.operational.must_crash
                    && !crate::body::inhabitation::excludes_result(
                        self.inhabitation,
                        signature.result,
                    )
                    && !terminal_semantics::inhabitation::predicates_are_false(&signature.ensures);
                let published = signature.operational.published(reached.operational);
                for (contributes, published) in self.operational.iter_mut().zip(published) {
                    *contributes |= published;
                }
                let physical = if required_contract.is_some()
                    && (matches!(signature.reaches, Ceiling::Inferred)
                        || matches!(signature.invokes, Ceiling::Inferred)
                        || matches!(signature.crashes, CrashCeiling::Inferred))
                {
                    self.signatures.get((*callee).into(), machine)?
                } else {
                    signature
                };
                let requirement = reached.kind.is_requirement();
                for axis in Axis::ALL {
                    let ceiling = match signature.ceiling(axis) {
                        Ceiling::Inferred => physical.ceiling(axis),
                        authored => authored,
                    };
                    self.contributed[axis as usize].include(
                        ceiling,
                        &reached.contributed[axis as usize],
                        requirement,
                    );
                }
                if required_contract.is_some()
                    && let Some(routes) = signature.declared_crash_routes()
                {
                    self.causes.extend(routes.iter().map(|route| route.cause));
                } else {
                    match &physical.crashes {
                        CrashCeiling::Authored(routes) => {
                            let retained =
                                self.signatures
                                    .retained_crash_routes(*callee, routes, |cause| {
                                        reached.causes.contains(&cause)
                                    });
                            self.causes.extend(retained.map(|route| route.cause));
                        }
                        CrashCeiling::Inferred => {
                            self.causes.union(reached.causes.inferred(requirement));
                        }
                        CrashCeiling::DeclaredNone => {}
                    }
                }
                Ok(completes)
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Signature;
    use terminal_check_tables::RefusalReason::ForeignIdentity;

    #[test]
    fn dispatch_tracks_only_occupied_case_words() {
        let mut inline = CaseProgress::new([63, 0, 7, 63].into_iter());
        assert!(inline.higher_words.is_empty());
        inline.flag(63).close();
        assert!(inline.flag(63).closed());
        assert!(!inline.flag(0).closed());
        assert!(!inline.flag(7).closed());

        let cases = [usize::MAX, 64, 127, 0, 63, 64, usize::MAX];
        let mut progress = CaseProgress::new(cases.into_iter());
        assert_eq!(progress.higher_words.len(), 2);
        for case in [64, usize::MAX, 64] {
            progress.flag(case).close();
        }
        for case in cases {
            assert_eq!(
                progress.flag(case).closed(),
                case == 64 || case == usize::MAX
            );
        }
    }

    #[test]
    fn guarded_cases_fall_through_until_the_first_unguarded_arm() {
        use crate::body::{ArmGuard, CaseSelector, MatchOperand, Selector};
        use crate::{SourceOrigin, Unpositioned};

        let source = || SourceOrigin::Unpositioned(Unpositioned::SpanAbsent);
        let expression = |kind| Expression {
            call_context: None,
            kind,
            result: None,
            source: source(),
        };
        let crash = |cause| {
            expression(ExpressionKind::Block {
                statements: vec![Statement::Arm {
                    guard: ArmGuard::Always,
                    target: Target::Crash(cause),
                    source: source(),
                }],
                value: None,
            })
        };
        let signatures = Signatures {
            theorems: &[],
            machines: &IdTable::default(),
            declarations: &IdTable::default(),
            declaration_aliases: None,
            binder_crash_relaxations: None,
            boundaries: &crate::declare::boundaries::BoundaryNamespace::default(),
        };
        let callables = crate::callables::CallableNamespace::default();
        let inhabitation = terminal_semantics::inhabitation::Inhabitation::default();
        let machine = MachineId::new(1).unwrap();
        for case in [0, 63, 64, 127, 4096] {
            let mut walk = Walk::new(
                &IdTable::default(),
                signatures,
                &[],
                &[],
                &callables,
                None,
                &inhabitation,
            )
            .unwrap();
            let guarded = CaseSelector {
                case,
                condition: Some(Box::new(expression(ExpressionKind::Boolean(false)))),
            };
            let subject = expression(ExpressionKind::Slot(0));
            let dispatch = Statement::Dispatch {
                subject: subject.clone(),
                arms: vec![
                    (guarded.clone(), Target::Unit, source()),
                    (
                        CaseSelector::tag(case),
                        Target::Crash(CrashCause::Trap),
                        source(),
                    ),
                    (
                        CaseSelector::tag(case),
                        Target::Crash(CrashCause::Abort),
                        source(),
                    ),
                ],
                default: None,
                source: source(),
            };
            assert!(walk.statements(machine, &[dispatch], false).unwrap());
            assert!(walk.causes.contains(&CrashCause::Trap));
            assert!(!walk.causes.contains(&CrashCause::Abort));

            walk.causes.clear();
            let matched = expression(ExpressionKind::Match {
                subjects: vec![MatchOperand {
                    capture: arena::Handle::from_arena_index(1),
                    value: subject,
                }],
                arms: vec![
                    (
                        Selector::Case(guarded),
                        expression(ExpressionKind::Boolean(true)),
                    ),
                    (
                        Selector::Case(CaseSelector::tag(case)),
                        crash(CrashCause::Trap),
                    ),
                    (
                        Selector::Case(CaseSelector::tag(case)),
                        crash(CrashCause::Abort),
                    ),
                ],
                default: None,
            });
            assert!(walk.expression(machine, &matched).unwrap());
            assert!(walk.causes.contains(&CrashCause::Trap));
            assert!(!walk.causes.contains(&CrashCause::Abort));
        }
    }

    #[test]
    fn authored_services_close_a_deferred_axis_without_inheriting_its_contents() {
        let declared = ServiceId::new(3).unwrap();
        let inferred = ServiceId::new(5).unwrap();
        let reached = Contributed {
            services: vec![inferred],
            open: true,
        };
        let mut caller = Contributed::default();
        caller.include(&Ceiling::Authored(vec![declared]), &reached, true);
        assert_eq!(caller.services, [declared]);
        assert!(!caller.open);
        caller.include(&Ceiling::Inferred, &reached, false);
        assert_eq!(caller.services, [declared, inferred]);
        assert!(caller.open);
    }

    #[test]
    fn walk_new_rejects_out_of_module_local_body_as_foreign_identity() {
        let bodies = IdTable::<MachineId, Body>::default();
        let machines = IdTable::<MachineId, Signature>::default();
        let declarations = IdTable::default();
        let boundaries = crate::declare::boundaries::BoundaryNamespace::default();
        let signatures = Signatures {
            theorems: &[],
            machines: &machines,
            declarations: &declarations,
            declaration_aliases: None,
            binder_crash_relaxations: None,
            boundaries: &boundaries,
        };
        let callables = crate::callables::CallableNamespace::default();
        let inhabitation = terminal_semantics::inhabitation::Inhabitation::default();
        let missing = MachineId::new(1).unwrap();

        let refusal = Walk::new(
            &bodies,
            signatures,
            &[],
            &[],
            &callables,
            Some(&[missing]),
            &inhabitation,
        )
        .err()
        .expect("out-of-module local_bodies entry must fail");
        assert_eq!(refusal.reason, ForeignIdentity);
        assert_eq!(refusal.detail, "local body summary outside the module");
    }
}
