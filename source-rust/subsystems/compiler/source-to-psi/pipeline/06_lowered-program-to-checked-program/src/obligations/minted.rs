/*
The discharge decides the rows it is given, so a certificate for every row
says nothing about a row that is missing, names the wrong subject or sits at
the wrong point. This module closes that: before anything is decided it
recomputes, from the lowered form alone, what each machine owes and where,
and refuses tables that differ. The lowered form already carries every
identity needed, so nothing is taken from elaboration's word:

- An operation Terminal semantics gives a safety goal names its obligation
  (`ProofBearingScalarLeafSemantics::obligation`).
- A call names one obligation per `requires` clause of its callee
  (`requirement_obligations`), and the callee's contract says how many there
  are.
- An `ensures` clause names its published identity (`ContractClause`), and
  every normal return owes one guarantee per clause
  (control_flow.md: "All normal returns, including returns after a cycle,
  must establish the published guarantees.").
- A crashing terminator owes coverage for its cause, and a no-normal call or
  a call that may return and crash owes it per cause among its
  continuations (calls_and_outcomes.md, "Crash"). An edge that passes scalar
  or structural arguments owes its destination's predicate (control_flow.md: "one
  obligation for every actual incoming edge").

Each of those rows must have exactly the kind the lowered form owes and be
created at the point of what owes it: before the operation, or on the return
edge. The point decides which knowledge reaches the proof
(fact_validity.md: "A premise must dominate its use and remain valid on every
path to it."), so a row moved past a guard or past its own call would be
proved from facts that do not hold where the obligation sits. A row of these
kinds that nothing in the lowered form owes is refused too: it could only
stand in for one that is owed.

Two tables feed the proofs beside the obligation rows, and are checked the
same way. The invocation table says which callee and which actuals a call
requirement or a callee guarantee is stated over; the edge table says where
each edge goes, which is what dominance is computed from. Both are restated
by the lowered form's own call operations and terminators.

`DataDomain` rows are counted by `Storage::owed_are_minted`, which needs the
place walk to know which clauses a write owes; their point is checked here.
The clauses they are goals of are the `requires` of the module's own type
declarations (`StructuralTypeDeclaration::requires`).

A disagreement is a defect of the route, not of the program, so it is a
`ForeignIdentity` refusal: `judge` returns it as `Err` and nothing is
accepted on it.
*/

use arena::{IdTable, NumericId};
use semantic_vocabulary::{
    BlockId, CrashCause, CycleComponentId, EdgeId, InvocationSite, MachineId, ObligationId,
    ScalarType, StructuralTypeId, ValueId,
};
use terminal_check_tables::edges::{Actual, Destination};
use terminal_check_tables::obligations::{CrashSite, ObligationKind};
use terminal_check_tables::values::ValueOrigin;
use terminal_check_tables::{
    Checked, Construct, InvocationId, MachineTables, ProgramPoint, Refusal, RefusalReason,
};
use terminal_psi::{
    BoundaryParameterKind, CrashRouteBucket, OperationKind, TerminalMachine, TerminalMachineResult,
    Terminator, ValueDeclaration,
};

use crate::{call_contracts, refusal, semantics_refusal};

fn index(raw: u64) -> usize {
    usize::try_from(raw - 1).unwrap_or(usize::MAX)
}

/// Static value binders form a suffix of the authored parameter order. A
/// structural binder occupies a place and contributes no scalar ValueId.
fn first_static_scalar(machine: &TerminalMachine, value_binders: usize) -> Option<usize> {
    let authored = machine.parameter_order.len().checked_sub(value_binders)?;
    let static_scalars = machine.parameter_order[authored..]
        .iter()
        .filter(|kind| **kind == BoundaryParameterKind::Scalar)
        .count();
    machine.parameters.len().checked_sub(static_scalars)
}

/// Inspect only the selected type family. Parameter extents nested below
/// literal dimensions or reference fields still belong to the call equation.
fn contains_parameter_extent(
    module: &terminal_psi::TerminalModule,
    root: StructuralTypeId,
) -> bool {
    use terminal_psi::StructuralTypeShape as Shape;
    let mut pending = vec![root];
    let mut visited = Vec::new();
    while let Some(id) = pending.pop() {
        match visited.binary_search(&id) {
            Ok(_) => continue,
            Err(position) => visited.insert(position, id),
        }
        let Some(declaration) = module.structural_type(id) else {
            // An authenticated abstract referent exposes no storage shape or
            // extent. A missing declaration without that authority refuses.
            if module
                .types
                .structural_referents
                .iter()
                .any(|referent| referent.id == id && referent.abstract_opaque)
            {
                continue;
            }
            return true;
        };
        pending.extend(declaration.quotient_carrier);
        if let Some(restriction) = &declaration.scalar_restriction {
            pending.extend(restriction.as_structural());
        }
        match &declaration.shape {
            Shape::FixedArray {
                length: terminal_psi::ArrayExtent::Parameter { .. },
                ..
            } => return true,
            Shape::FixedArray { element, .. } | Shape::ElementView { element, .. } => {
                pending.push(*element)
            }
            Shape::Reference { referent, .. } => pending.push(*referent),
            shape => {
                for (_, field) in shape.fields_with_case() {
                    pending.extend(field.inline_carrier);
                    pending.extend(field.field_type.as_structural());
                }
            }
        }
    }
    false
}

/// Checks this question family's complete subjects before input or result
/// inference can use the module. A question carries no positivity fact: its
/// goal still goes through the ordinary prover and proof kernel.
pub(crate) fn width_questions_are_minted(
    elaboration: &terminal_check_tables::program::Elaboration,
) -> Checked<()> {
    let extents = terminal_check_tables::obligations::array_extent_parameters(&elaboration.module)
        .map_err(|(machine, detail)| {
            refusal(
                RefusalReason::ForeignIdentity,
                machine,
                Construct::Machine,
                detail,
            )
        })?;
    for (owner, values) in extents {
        let lowered = elaboration.module.machine(owner).ok_or_else(|| {
            refusal(
                RefusalReason::ForeignIdentity,
                owner,
                Construct::Machine,
                "array extent owner is absent",
            )
        })?;
        let count = elaboration
            .value_parameters
            .get(owner)
            .copied()
            .unwrap_or(0);
        let start = first_static_scalar(lowered, count).ok_or_else(|| {
            refusal(
                RefusalReason::ForeignIdentity,
                owner,
                Construct::Machine,
                "array extent static input count exceeds the declaration",
            )
        })?;
        if values.iter().any(|value| {
            !lowered
                .parameters
                .iter()
                .enumerate()
                .any(|(position, formal)| position >= start && formal.id == *value)
        }) {
            return Err(refusal(
                RefusalReason::ForeignIdentity,
                owner,
                Construct::Machine,
                "array extent is not an actual proof-static input",
            ));
        }
    }
    // A dependent structural input is checked under the scalar actuals at
    // this exact call. Local type IDs alone cannot establish that equation.
    for caller in &elaboration.module.machines {
        for operation in caller.operations() {
            let Some(call) = operation.declared_invocation() else {
                continue;
            };
            let semantic_vocabulary::TargetMachineCallable::Machine(callee) = call.callee else {
                continue;
            };
            let Some(callee) = elaboration.module.machine(callee) else {
                continue;
            };
            for (ordinal, (actual, formal)) in call
                .structural_arguments
                .iter()
                .zip(&callee.structural_parameters)
                .enumerate()
            {
                if elaboration
                    .nominal_calls
                    .binary_search_by_key(
                        &(
                            caller.id,
                            terminal_psi::CallSite::Operation(operation.id),
                            terminal_psi::generic_calls::CallTypePosition::Parameter(
                                ordinal as u32,
                            ),
                        ),
                        |row| row.key(),
                    )
                    .is_ok()
                {
                    continue;
                }
                if !contains_parameter_extent(&elaboration.module, formal.structural_type) {
                    continue;
                }
                let selected = caller.structural_place_type(actual.place).and_then(|root| {
                    terminal_semantics::runtime_structural_path_tip(
                        elaboration.module.types.structural_types.iter(),
                        root,
                        &actual.path,
                    )
                });
                if !selected.is_some_and(|selected| {
                    terminal_semantics::calls::const_array_argument_matches(
                        &elaboration.module,
                        caller,
                        callee,
                        call.arguments,
                        selected.id,
                        formal.structural_type,
                    )
                }) {
                    return Err(refusal(
                        RefusalReason::ForeignIdentity,
                        caller.id,
                        Construct::Operation(operation.id),
                        "array call input does not correspond under its actual const inputs",
                    ));
                }
            }
        }
    }
    let inventory = terminal_check_tables::obligations::integer_width_parameters(
        &elaboration.module,
    )
    .map_err(|(machine, detail)| {
        refusal(
            RefusalReason::ForeignIdentity,
            machine,
            Construct::Machine,
            detail,
        )
    })?;
    if inventory.len() != elaboration.module.machines.len() {
        let machine = elaboration
            .module
            .machines
            .first()
            .map(|machine| machine.id)
            .or_else(|| inventory.first().map(|(machine, _)| *machine))
            .unwrap_or_else(|| MachineId::new(1).expect("one is a machine identity"));
        return Err(refusal(
            RefusalReason::ForeignIdentity,
            machine,
            Construct::Machine,
            "width subjects do not cover the module's actual machine roster",
        ));
    }
    let u64_type = ScalarType::Integer(
        semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
            .expect("u64 is a supported carrier"),
    );
    for (lowered, (machine, mut parameters)) in elaboration.module.machines.iter().zip(inventory) {
        if lowered.id != machine {
            return Err(refusal(
                RefusalReason::ForeignIdentity,
                machine,
                Construct::Machine,
                "width subjects do not follow the module's actual machine roster",
            ));
        }
        let foreign =
            |concerns, detail| refusal(RefusalReason::ForeignIdentity, machine, concerns, detail);
        let tables =
            elaboration.tables.machines.get(machine).ok_or_else(|| {
                foreign(Construct::Machine, "width subjects have no machine tables")
            })?;
        let mut questions = tables
            .obligations
            .iter()
            .filter_map(|(obligation, row)| {
                let ObligationKind::IntegerWidthPositive { parameter } = row.kind else {
                    return None;
                };
                Some((parameter, obligation, row.created_at))
            })
            .collect::<Vec<_>>();
        questions.sort_unstable_by_key(|(parameter, _, _)| *parameter);
        parameters.sort_unstable();
        if questions.len() != parameters.len() {
            return Err(foreign(
                Construct::Machine,
                "integer width questions do not match the exact used width parameters",
            ));
        }
        let formals = if questions.is_empty() {
            Vec::new()
        } else {
            scalar_formals_with_origins(machine, lowered, tables)?
        };
        for (parameter, (question_parameter, obligation, point)) in
            parameters.into_iter().zip(questions)
        {
            let concerns = Construct::Obligation(obligation);
            if question_parameter != parameter || point != ProgramPoint::BlockEntry(lowered.entry) {
                return Err(foreign(
                    concerns,
                    "an integer width question has a foreign subject or entry point",
                ));
            }
            let count = elaboration
                .value_parameters
                .get(machine)
                .copied()
                .unwrap_or(0);
            let Some(start) = first_static_scalar(lowered, count) else {
                return Err(foreign(
                    concerns,
                    "static value parameter count exceeds the actual scalar inputs",
                ));
            };
            let mut inputs = lowered
                .parameters
                .iter()
                .enumerate()
                .filter(|(_, input)| input.id == parameter);
            let (Some((position, input)), None) = (inputs.next(), inputs.next()) else {
                return Err(foreign(
                    concerns,
                    "a width does not name one actual machine input",
                ));
            };
            let row = tables.values.get(parameter).ok_or_else(|| {
                foreign(
                    Construct::Value(parameter),
                    "a width parameter has no value row",
                )
            })?;
            if position < start
                || input.scalar_type != u64_type
                || row.scalar_type != u64_type
                || row.rigid.is_some()
                || !matches!(formals.iter().find(|(formal, _)| formal.id == parameter),
                    Some((_, origin)) if *origin == row.origin)
            {
                return Err(foreign(
                    concerns,
                    "a width parameter is not an actual proof-static u64 input",
                ));
            }
        }
    }
    let mut owners = elaboration
        .module
        .machines
        .iter()
        .map(|machine| machine.id)
        .collect::<Vec<_>>();
    owners.sort_unstable();
    // No body outside the actual module may smuggle a question into tables.
    // This visits only machines with this question family, without allocating
    // a table up to the largest raw machine identity.
    for (machine, tables) in elaboration.tables.machines.iter() {
        if tables
            .obligations
            .iter()
            .any(|(_, row)| matches!(row.kind, ObligationKind::IntegerWidthPositive { .. }))
            && owners.binary_search(&machine).is_err()
        {
            return Err(refusal(
                RefusalReason::ForeignIdentity,
                machine,
                Construct::Machine,
                "an integer width question belongs to no actual module machine",
            ));
        }
    }
    Ok(())
}

/// Where each edge of a terminator goes, as the edge table must state it.
fn successors(terminator: &Terminator) -> Vec<(EdgeId, Destination)> {
    match terminator {
        Terminator::Jump { edge, target, .. } => vec![(*edge, Destination::Block(*target))],
        Terminator::Conditional {
            when_true,
            when_false,
            ..
        } => vec![
            (when_true.edge, Destination::Block(when_true.target)),
            (when_false.edge, Destination::Block(when_false.target)),
        ],
        Terminator::StructuralCase { cases, .. } => cases
            .iter()
            .map(|case| (case.edge, Destination::Block(case.target)))
            .collect(),
        Terminator::Return { edge, .. }
        | Terminator::ReturnUnit { edge, .. }
        | Terminator::ReturnStructural { edge, .. } => vec![(*edge, Destination::Return)],
        Terminator::InvokeNoNormal { edge, .. }
        | Terminator::ExternalCompletion { edge, .. }
        | Terminator::EliminateEmpty { edge, .. }
        | Terminator::Crash { edge, .. } => vec![(*edge, Destination::NoNormal)],
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum OwedKey {
    CrashCoverage {
        site: CrashSite,
        cause: CrashCause,
    },
    ArrivalInvariant {
        edge: EdgeId,
    },
    WellFoundedness {
        component: CycleComponentId,
    },
    RankComparison {
        component: CycleComponentId,
        edge: EdgeId,
    },
}

impl OwedKey {
    fn from_kind(kind: ObligationKind) -> Option<Self> {
        match kind {
            ObligationKind::CrashCoverage { site, cause } => {
                Some(Self::CrashCoverage { site, cause })
            }
            ObligationKind::ArrivalInvariant { edge } => Some(Self::ArrivalInvariant { edge }),
            ObligationKind::WellFoundedness { component } => {
                Some(Self::WellFoundedness { component })
            }
            ObligationKind::RankComparison { component, edge } => {
                Some(Self::RankComparison { component, edge })
            }
            _ => None,
        }
    }
}

type ReturnClause = (EdgeId, u32, ObligationId);

#[derive(Default)]
pub(crate) struct NormalGuarantees {
    rows: Vec<(ReturnClause, ObligationId)>,
}

impl NormalGuarantees {
    pub(crate) fn get(
        &self,
        exit: EdgeId,
        clause: u32,
        published: ObligationId,
    ) -> Option<ObligationId> {
        self.rows
            .binary_search_by_key(&(exit, clause, published), |(key, _)| *key)
            .ok()
            .map(|position| self.rows[position].1)
    }
}

struct Minted<'a> {
    machine: MachineId,
    module: &'a terminal_psi::TerminalModule,
    lowered: &'a TerminalMachine,
    cleanup_catalog: &'a crate::owned_cleanup::Catalog<'a>,
    /// `None` for an inference replay (`ClaimRows::Deferred`).
    claims: Option<&'a terminal_semantics::plain_affine::ClaimsPlan>,
    tables: &'a MachineTables,
    /// Whether the lowered form has claimed each obligation row, by position.
    obligations: Vec<bool>,
    /// Whether the lowered form has claimed each collection contract row, by position.
    collection_contracts: Vec<bool>,
    /// The exact invocation row and claim state, sorted by source site once.
    invocations: Vec<(InvocationSite, InvocationId, bool)>,
    /// Owed obligation kinds sorted by key, keeping the first row for duplicates.
    owed_index: Vec<(OwedKey, ObligationId)>,
    normal_guarantees: NormalGuarantees,
}

impl Minted<'_> {
    /// A row the lowered form owes but does not name: found by its exact
    /// kind, and claimed at `point`. A second row of the same kind stays
    /// unclaimed and is refused with the rows nothing owes.
    fn owed(
        &mut self,
        kind: ObligationKind,
        point: ProgramPoint,
        concerns: Construct,
    ) -> Checked<()> {
        let obligation = OwedKey::from_kind(kind)
            .and_then(|key| {
                self.owed_index
                    .binary_search_by_key(&key, |(indexed, _)| *indexed)
                    .ok()
                    .map(|position| self.owed_index[position].1)
            })
            .ok_or_else(|| self.foreign(concerns, "a site owes an obligation with no row"))?;
        self.claim(obligation, kind, point)
    }

    /// The root a place lies beneath, by its parent links.
    fn root_of(
        &self,
        place: terminal_check_tables::ExactPlaceId,
    ) -> Option<semantic_vocabulary::PlaceId> {
        let mut at = place;
        // A parent is minted before its projections, so the chain is no
        // longer than the table.
        for _ in 0..=self.tables.places.len() {
            match self.tables.places.get(at)?.origin {
                terminal_check_tables::bindings::PlaceOrigin::Root(root) => return Some(root),
                terminal_check_tables::bindings::PlaceOrigin::Projection { parent, .. } => {
                    at = parent;
                }
            }
        }
        None
    }

    fn foreign(&self, concerns: Construct, detail: &str) -> Refusal {
        refusal(
            RefusalReason::ForeignIdentity,
            self.machine,
            concerns,
            detail,
        )
    }

    /// The row `obligation` must be exactly `kind`, created at `point`, and
    /// owed by nothing else.
    fn claim(
        &mut self,
        obligation: ObligationId,
        kind: ObligationKind,
        point: ProgramPoint,
    ) -> Checked<()> {
        let concerns = Construct::Obligation(obligation);
        let row = self.tables.obligations.get(obligation).ok_or_else(|| {
            self.foreign(
                concerns,
                "internal compiler error: lowered program has a proof check with no table entry",
            )
        })?;
        if row.kind != kind {
            return Err(self.foreign(
                concerns,
                "an obligation row is not what the lowered form owes under its identity",
            ));
        }
        if row.created_at != point {
            return Err(self.foreign(
                concerns,
                "an obligation is not created at the point of what owes it",
            ));
        }
        let machine = self.machine;
        let claimed = self
            .obligations
            .get_mut(index(obligation.get()))
            .ok_or_else(|| {
                refusal(
                    RefusalReason::ForeignIdentity,
                    machine,
                    concerns,
                    "internal compiler error: lowered program has a proof check with no table entry",
                )
            })?;
        if std::mem::replace(claimed, true) {
            return Err(self.foreign(concerns, "two constructs owe one obligation row"));
        }
        Ok(())
    }

    /// Claim the unique `CollectionOperationContract` backing one Terminal Psi
    /// indexing or range obligation (`terminal_obligation == Some(obligation)`),
    /// and claim every `CollectionRequirement` clause it owes at `point`.
    /// Refuses with `ForeignIdentity` when no authenticated collection contract
    /// backs the operation (no independent bounds-only fallback).
    fn collection_obligation(
        &mut self,
        obligation: ObligationId,
        site: terminal_check_tables::obligations::ExecutionSite,
        point: ProgramPoint,
    ) -> Checked<()> {
        let concerns = Construct::Obligation(obligation);
        let mut matches = self
            .tables
            .collection_contracts
            .iter()
            .filter(|(_, row)| row.terminal_obligation == Some(obligation));
        let (Some((contract_id, row)), None) = (matches.next(), matches.next()) else {
            return Err(self.foreign(
                concerns,
                "an indexing or range operation has no unique collection contract row",
            ));
        };
        if row.site != site
            || row.point != point
            || row.requires.is_empty()
            || row.requirement_obligations.len() != row.requires.len()
            || row.requirement_obligations.first() != Some(&obligation)
        {
            return Err(self.foreign(
                concerns,
                "a collection contract row disagrees with its operation site, point, or clauses",
            ));
        }
        let machine = self.machine;
        let claimed = self
            .collection_contracts
            .get_mut(index(contract_id.get()))
            .ok_or_else(|| {
                refusal(
                    RefusalReason::ForeignIdentity,
                    machine,
                    concerns,
                    "collection contract index out of range",
                )
            })?;
        if std::mem::replace(claimed, true) {
            return Err(self.foreign(concerns, "two operations claim one collection contract row"));
        }
        for (clause, req_obligation) in row.requirement_obligations.iter().enumerate() {
            let clause = crate::position(clause, self.machine)?;
            self.claim(
                *req_obligation,
                ObligationKind::CollectionRequirement {
                    contract: contract_id,
                    clause,
                },
                point,
            )?;
        }
        Ok(())
    }

    /// Claim a `WholeCollection` array-view contract (`view` / `view_mut`)
    /// when one attaches to `operation`.
    fn collection_view_contract(
        &mut self,
        operation: semantic_vocabulary::OperationId,
        point: ProgramPoint,
    ) -> Checked<()> {
        let site = terminal_check_tables::obligations::ExecutionSite::Operation(operation);
        let concerns = Construct::Operation(operation);
        let mut matches = self
            .tables
            .collection_contracts
            .iter()
            .filter(|(_, row)| row.site == site && row.terminal_obligation.is_none());
        let Some((contract_id, row)) = matches.next() else {
            return Ok(());
        };
        if matches.next().is_some() {
            return Err(self.foreign(
                concerns,
                "two collection contract rows attach to one array view formation",
            ));
        }
        if row.point != point || row.requirement_obligations.len() != row.requires.len() {
            return Err(self.foreign(
                concerns,
                "an array view collection contract disagrees with its formation point or clauses",
            ));
        }
        let machine = self.machine;
        let claimed = self
            .collection_contracts
            .get_mut(index(contract_id.get()))
            .ok_or_else(|| {
                refusal(
                    RefusalReason::ForeignIdentity,
                    machine,
                    concerns,
                    "collection contract index out of range",
                )
            })?;
        if std::mem::replace(claimed, true) {
            return Err(self.foreign(concerns, "two operations claim one collection contract row"));
        }
        for (clause, req_obligation) in row.requirement_obligations.iter().enumerate() {
            let clause = crate::position(clause, self.machine)?;
            self.claim(
                *req_obligation,
                ObligationKind::CollectionRequirement {
                    contract: contract_id,
                    clause,
                },
                point,
            )?;
        }
        Ok(())
    }

    /// A call that can crash owes, at `before`, `CrashCoverage` at `crash`
    /// for each cause among its callee's crash routes.
    fn call_owing_crashes(
        &mut self,
        site: InvocationSite,
        inputs: call_contracts::Inputs<'_>,
        before: ProgramPoint,
        concerns: Construct,
        crash: CrashSite,
    ) -> Checked<()> {
        for bucket in self.call(site, inputs, before, concerns)? {
            let kind = ObligationKind::CrashCoverage {
                site: crash,
                cause: bucket.cause,
            };
            self.owed(kind, before, concerns)?;
        }
        Ok(())
    }

    /// One call of the lowered form: its invocation row restates the callee
    /// and the actuals, and it owes one `CallRequirement` per `requires`
    /// clause of the callee, in clause order, at `before`.
    fn call(
        &mut self,
        site: InvocationSite,
        inputs: call_contracts::Inputs<'_>,
        before: ProgramPoint,
        concerns: Construct,
    ) -> Checked<Vec<CrashRouteBucket>> {
        let position = self
            .invocations
            .binary_search_by_key(&site, |(site, _, _)| *site)
            .map_err(|_| {
                self.foreign(concerns, "a call does not have exactly one invocation row")
            })?;
        let (_, invocation, claimed) = self.invocations[position];
        if claimed {
            return Err(self.foreign(concerns, "two constructs claim the same invocation row"));
        }
        let row = terminal_check_tables::row(
            &self.tables.invocations,
            invocation,
            self.machine,
            Construct::Invocation(invocation),
        )?;
        let concerns = Construct::Invocation(invocation);
        if row.callee != inputs.callee || row.required_contract != inputs.required_contract {
            return Err(self.foreign(concerns, "an invocation row names another callee"));
        }
        // The scalar lane and the record lane, each in argument order.
        let mut scalars = inputs.arguments.iter();
        let mut records = inputs.structural_arguments.iter();
        for actual in &row.actuals {
            let restated = match actual {
                Actual::Value(value) => scalars.next() == Some(value),
                // An owned record argument is a root, passed whole. A loan
                // passes a place beneath a root; its full path is checked
                // against the place where loans are judged (`places::loans`).
                Actual::Place(place) => records.next().is_some_and(|argument| {
                    if argument.access == terminal_psi::StructuralAccess::Owned {
                        if matches!(site, InvocationSite::Cleanup { .. }) {
                            crate::owned_cleanup::exact_place(
                                self.module,
                                self.lowered,
                                self.tables,
                                argument,
                            )
                            .ok()
                            .as_ref()
                                == Some(place)
                        } else {
                            argument.path.is_empty()
                                && self.tables.roots.get(argument.place) == Some(place)
                        }
                    } else {
                        self.root_of(*place) == Some(argument.place)
                    }
                }),
            };
            if !restated {
                return Err(self.foreign(
                    concerns,
                    "an invocation row's actuals are not the call's arguments",
                ));
            }
        }
        if scalars.next().is_some() || records.next().is_some() {
            return Err(self.foreign(
                concerns,
                "an invocation row's actuals are not the call's arguments",
            ));
        }
        let call = call_contracts::invocation_with_inputs(
            self.module,
            self.lowered,
            self.tables,
            invocation,
            row,
            inputs,
        )?;
        // The receiving walk reconstructs live identities at the exact call
        // cut. A declaration's original root is not its current storage after
        // construction, extraction, stores or an owned block arrival.
        // An inference replay leaves this to the settled module's check.
        if let Some(claims) = self.claims {
            if let Some(frontier) = claims.call_frontier(site) {
                let held = frontier
                    .iter()
                    .map(|claim| (claim.identity, claim.place, claim.path.as_slice()));
                let boundary = matches!(
                    inputs.callee,
                    terminal_check_tables::edges::Callee::Declared(
                        semantic_vocabulary::TargetMachineCallable::Boundary(_)
                    )
                );
                let matched = if boundary {
                    if !inputs.claim_transfers.is_empty() {
                        return Err(self.foreign(
                            concerns,
                            "a boundary call carries internal claim transfers",
                        ));
                    }
                    terminal_semantics::owned_structure::validate_claim_transfers(
                        inputs.structural_arguments,
                        held,
                        inputs.completion_receipts.iter().map(|receipt| {
                            (
                                receipt.claim,
                                receipt.argument_index,
                                receipt.path.as_slice(),
                            )
                        }),
                    )
                } else {
                    if !inputs.completion_receipts.is_empty() {
                        return Err(self.foreign(
                            concerns,
                            "an internal call carries boundary completion receipts",
                        ));
                    }
                    terminal_semantics::owned_structure::validate_claim_transfers(
                        inputs.structural_arguments,
                        held,
                        inputs.claim_transfers.iter().map(|transfer| {
                            (
                                transfer.claim,
                                transfer.argument_index,
                                transfer.path.as_slice(),
                            )
                        }),
                    )
                };
                matched.map_err(|detail| self.foreign(concerns, detail))?;
            } else if !claims.call_is_unreachable(site) {
                return Err(self.foreign(concerns, "a call has no reconstructed claim frontier"));
            }
        }
        crate::erased_actuals(&call.contract, inputs, self.machine, invocation)?;
        if inputs.arguments.len() != call.contract.scalar_parameters.len()
            || inputs.structural_arguments.len() != call.contract.structural_parameters.len()
            || row.actuals.len() != call.contract.parameter_order.len()
        {
            return Err(self.foreign(
                concerns,
                "call arguments do not cover the complete public signature",
            ));
        }
        for (actual, kind) in row.actuals.iter().zip(call.contract.parameter_order) {
            if !matches!(
                (actual, kind),
                (Actual::Value(_), BoundaryParameterKind::Scalar)
                    | (Actual::Place(_), BoundaryParameterKind::Structural)
            ) {
                return Err(self.foreign(
                    concerns,
                    "invocation actual order differs from its public signature",
                ));
            }
        }
        for (position, actual) in inputs.arguments.iter().enumerate() {
            if self
                .tables
                .values
                .get(*actual)
                .map(|value| value.scalar_type)
                != call.contract.scalar_parameters.scalar_type(position)
            {
                return Err(self.foreign(
                    concerns,
                    "call argument type differs from its public formal",
                ));
            }
        }
        for (actual, formal) in inputs
            .structural_arguments
            .iter()
            .zip(call.contract.structural_parameters)
        {
            if actual.access != formal.access {
                return Err(self.foreign(
                    concerns,
                    "call structural access differs from its public formal",
                ));
            }
        }
        let places = terminal_codec::contract_forms::call_storage(
            &self.module.types.structural_types,
            |place| self.lowered.structural_place_type(place),
            |value| self.tables.values.get(value).map(|row| row.scalar_type),
            inputs.structural_arguments,
        );
        let crash_routes = terminal_codec::contract_forms::substituted_routes(
            call.contract.crash_routes,
            inputs.arguments,
            &places,
        )
        .map_err(|detail| self.foreign(concerns, &detail))?;
        if let Some(retained) = inputs.crash_continuations
            && retained != crash_routes.as_slice()
        {
            return Err(self.foreign(
                concerns,
                "call crash continuations differ from its public contract",
            ));
        }
        // Bodyless declarations keep their routes on the public header.
        // The same substituted routes still owe coverage at this occurrence.
        let clauses = call.contract.requires.len();
        if inputs.requirements.len() != clauses || row.requirements != inputs.requirements {
            return Err(self.foreign(
                concerns,
                "a call does not owe one requirement per requires clause of its callee",
            ));
        }
        for (clause, obligation) in inputs.requirements.iter().enumerate() {
            let clause = crate::position(clause, self.machine)?;
            self.claim(
                *obligation,
                ObligationKind::CallRequirement { invocation, clause },
                before,
            )?;
        }
        self.invocations[position].2 = true;
        Ok(crash_routes)
    }
}

/// What the claim receiver reads for one machine: the claim rows
/// `MachineAffine::verify_claims` reconstructs, or the refusal it states.
pub(crate) type ReceivedClaims = Result<terminal_semantics::plain_affine::ClaimsPlan, Refusal>;

/// The refusal of `machine` that an affine-check error states.
pub(crate) fn affine_refusal(
    machine: MachineId,
    error: terminal_semantics::plain_affine::Error,
) -> Refusal {
    use terminal_semantics::plain_affine::{Error, Site};
    let concerns = match error.site() {
        Some(Site::Operation(operation)) => Construct::Operation(operation),
        Some(Site::Edge(edge)) => Construct::Edge(edge),
        None => Construct::Machine,
    };
    let (reason, detail) = match error {
        Error::Unavailable(unavailable) => (RefusalReason::Unestablished, unavailable.message()),
        Error::LinearReplacement(_) => (
            RefusalReason::Violation,
            Error::linear_replacement_message(),
        ),
        Error::Unconsumed { at_join, .. } => {
            (RefusalReason::Violation, Error::unconsumed_message(at_join))
        }
        Error::MissingActiveCase { .. } => (
            RefusalReason::Unsupported,
            Error::missing_active_case_message(),
        ),
        Error::Unsupported { detail, .. } => (RefusalReason::Unsupported, detail),
        Error::Malformed { detail, .. } => (RefusalReason::ForeignIdentity, detail),
    };
    refusal(reason, machine, concerns, detail)
}

/// Where `follow_the_lowered_form` takes a machine's claim rows from.
#[derive(Clone, Copy)]
pub(crate) enum ClaimRows<'s, 'r, 'm> {
    /// A machine check of the module these replays were built from: the
    /// claims its affine check received, else one walk over the module's
    /// shared analyses.
    Module(&'s crate::ModuleReplays<'r, 'm>),
    /// A preparation of one machine by itself (`crate::prepare`) walks its
    /// claims alone.
    #[cfg(any(test, feature = "test-support"))]
    Alone,
    /// Inference's replay of one machine on a copy of its tables, over a
    /// module inference is still editing. Inference reads no claim row, and
    /// `finish_discharge` follows every machine's rows again on the settled
    /// module with its claims, so the replay walks no claims and leaves each
    /// call's claim transfers to that check.
    Deferred,
}

impl<'s, 'r, 'm> ClaimRows<'s, 'r, 'm> {
    pub(crate) fn replays(self) -> Option<&'s crate::ModuleReplays<'r, 'm>> {
        match self {
            Self::Module(replays) => Some(replays),
            _ => None,
        }
    }
}

/// Refuses `tables` unless its obligation rows, invocation rows and edge
/// rows are the ones `lowered` itself owes and states.
pub(crate) fn follow_the_lowered_form(
    id: MachineId,
    formed: crate::formation::FormedModule<'_>,
    lowered: &TerminalMachine,
    tables: &MachineTables,
    types: &IdTable<ValueId, ScalarType>,
    inhabitation: &terminal_semantics::inhabitation::Inhabitation,
    rows: ClaimRows<'_, '_, '_>,
) -> Checked<NormalGuarantees> {
    let module = formed.source();
    let replays = rows.replays();
    values_are_declared(id, lowered, tables)?;
    let returned =
        terminal_semantics::normal_completion::ReturnSources::new(lowered).map_err(|detail| {
            refusal(
                RefusalReason::ForeignIdentity,
                id,
                Construct::Machine,
                detail,
            )
        })?;
    let mut invocations = tables
        .invocations
        .iter()
        .map(|(invocation, row)| (row.site, invocation, false))
        .collect::<Vec<_>>();
    invocations.sort_unstable_by_key(|(site, _, _)| *site);
    if let Some(repeated) = invocations.windows(2).find(|rows| rows[0].0 == rows[1].0) {
        return Err(refusal(
            RefusalReason::ForeignIdentity,
            id,
            Construct::Invocation(repeated[1].1),
            "a call does not have exactly one invocation row",
        ));
    }
    let mut normal_guarantees = NormalGuarantees::default();
    let mut owed_index = Vec::new();
    for (obligation, row) in tables.obligations.iter() {
        if let ObligationKind::NormalGuarantee {
            exit,
            clause,
            published,
        } = row.kind
        {
            normal_guarantees
                .rows
                .push(((exit, clause, published), obligation));
        } else if let Some(key) = OwedKey::from_kind(row.kind) {
            owed_index.push((key, obligation));
        }
    }
    // Sorting by obligation ID last retains the first matching row. Its
    // creation point is checked by claim; a duplicate stays unclaimed.
    normal_guarantees.rows.sort_unstable();
    normal_guarantees.rows.dedup_by_key(|(key, _)| *key);
    owed_index.sort_by_key(|(key, _)| *key);
    owed_index.dedup_by_key(|(key, _)| *key);
    // The module's machine check shares one catalog and the claim rows its
    // affine check already received; any other caller builds its own.
    let own_catalog;
    let cleanup_catalog = match replays.and_then(|replays| replays.cleanup_catalog(module)) {
        Some(shared) => shared.as_ref(),
        None => {
            own_catalog = crate::owned_cleanup::Catalog::new(module);
            own_catalog.as_ref()
        }
    }
    .map_err(|detail| {
        refusal(
            RefusalReason::ForeignIdentity,
            id,
            Construct::Machine,
            detail,
        )
    })?;
    let own_claims;
    let received = replays.and_then(|replays| replays.received_claims(module, id));
    let claims = match (rows, received) {
        (ClaimRows::Deferred, _) => None,
        (_, Some(received)) => Some(received.as_ref().map_err(Clone::clone)?),
        (_, None) => {
            // A machine check of this module walks the closure the module's
            // analyses share; any other caller's walk builds its own.
            let walks = match replays.and_then(|replays| replays.analyses(module)) {
                Some(analyses) => analyses.affine(id),
                None => terminal_semantics::plain_affine::MachineAffine::new(module, id),
            };
            own_claims = walks
                .and_then(|walks| {
                    walks
                        .with_nominal_calls(formed.nominal_calls())
                        .verify_claims()
                })
                .map_err(|error| affine_refusal(id, error))?;
            Some(&own_claims)
        }
    };
    let mut minted = Minted {
        machine: id,
        module,
        lowered,
        cleanup_catalog,
        claims,
        tables,
        obligations: vec![false; tables.obligations.len()],
        collection_contracts: vec![false; tables.collection_contracts.len()],
        invocations,
        owed_index,
        normal_guarantees,
    };

    // Each logical use owns every premise exactly once, before its successor.
    for application in module
        .proofs
        .theorem_applications
        .iter()
        .filter(|row| row.machine == id)
    {
        let contract = terminal_semantics::theorems::application(module, lowered, application)
            .map_err(|reason| minted.foreign(Construct::Edge(application.edge), reason))?;
        if application.requirements.len() != contract.requires.len() {
            return Err(minted.foreign(
                Construct::Edge(application.edge),
                "logical use lost a premise obligation",
            ));
        }
        for (clause, obligation) in application.requirements.iter().enumerate() {
            minted.claim(
                *obligation,
                ObligationKind::TheoremRequirement {
                    edge: application.edge,
                    clause: u32::try_from(clause).map_err(|_| {
                        minted.foreign(
                            Construct::Edge(application.edge),
                            "logical premise position overflow",
                        )
                    })?,
                },
                ProgramPoint::Edge(application.edge),
            )?;
        }
    }

    // The whole-module prepass already reconstructed this family's exact
    // subjects and static-binder custody before inference. Claim those rows
    // here so the ordinary per-machine site walk cannot move their point.
    for (obligation, row) in tables.obligations.iter() {
        if matches!(row.kind, ObligationKind::IntegerWidthPositive { .. }) {
            minted.claim(
                obligation,
                row.kind,
                ProgramPoint::BlockEntry(lowered.entry),
            )?;
        } else if let ObligationKind::RecordIndexCompatibility { index } = row.kind {
            let concerns = Construct::Obligation(obligation);
            let Some(
                semantic_vocabulary::Proposition::Equal(..)
                | semantic_vocabulary::Proposition::DeclarationIdentity(..),
            ) = tables.record_index_equalities.get(index as usize)
            else {
                return Err(minted.foreign(
                    concerns,
                    "record index compatibility obligation lost its equality proposition",
                ));
            };
            minted.claim(obligation, row.kind, row.created_at)?;
        }
    }

    // Every edge of a terminator has its own row, which goes where the
    // terminator does. A row no terminator owns is left alone: it can only
    // add a way into its destination, which takes dominance away and adds a
    // path to every backward walk, so nothing is proved or established on
    // its account.
    let mut edges = vec![false; tables.edges.len()];
    for block in &lowered.blocks {
        let empty_return = returned
            .is_uninhabited_return(&block.terminator, inhabitation)
            .map_err(|detail| minted.foreign(Construct::Block(block.id), detail))?;
        for (edge, destination) in successors(&block.terminator) {
            let destination = if empty_return {
                Destination::NoNormal
            } else {
                destination
            };
            let concerns = Construct::Edge(edge);
            let row = tables
                .edges
                .get(edge)
                .ok_or_else(|| minted.foreign(concerns, "a terminator's edge has no row"))?;
            if row.source != block.id || row.destination != destination {
                return Err(minted.foreign(
                    concerns,
                    "an edge row does not go where its terminator does",
                ));
            }
            if std::mem::replace(&mut edges[index(edge.get())], true) {
                return Err(minted.foreign(concerns, "two terminators own one edge"));
            }
        }
    }

    for (clause, ensures) in lowered.contract.ensures.iter().enumerate() {
        minted.claim(
            ensures.obligation,
            ObligationKind::PublishedGuarantee {
                clause: crate::position(clause, id)?,
            },
            ProgramPoint::BlockEntry(lowered.entry),
        )?;
    }
    // The point before each operation, by `OperationId - 1`.
    let mut before_operation: Vec<Option<ProgramPoint>> = Vec::new();
    for block in &lowered.blocks {
        let mut before = ProgramPoint::BlockEntry(block.id);
        for operation in &block.operations {
            let slot = index(operation.id.get());
            if before_operation.len() <= slot {
                before_operation.resize(slot + 1, None);
            }
            before_operation[slot] = Some(before);
            if let OperationKind::SelectMachine { descriptor } = operation.kind {
                let descriptor = module
                    .execution
                    .callables
                    .descriptor(descriptor)
                    .ok_or_else(|| {
                        minted.foreign(
                            Construct::Operation(operation.id),
                            "machine construction names no descriptor",
                        )
                    })?;
                if operation
                    .result
                    .as_scalar()
                    .map(|result| result.scalar_type)
                    != Some(ScalarType::Callable(descriptor.contract))
                {
                    return Err(minted.foreign(
                        Construct::Operation(operation.id),
                        "machine construction changes its retained callable type",
                    ));
                }
                if module
                    .execution
                    .callables
                    .contract(descriptor.contract)
                    .is_none()
                    || module.machine(descriptor.machine).is_none()
                {
                    return Err(minted.foreign(
                        Construct::Operation(operation.id),
                        "machine construction lost its contract or selected code",
                    ));
                }
            }
            // Each proof-bearing part of the operation owes its safety before it.
            let safety = ObligationKind::OperationSafety {
                site: terminal_check_tables::obligations::ExecutionSite::Operation(operation.id),
            };
            if let Some(semantics) =
                terminal_semantics::proof_bearing_scalar_leaf_semantics(operation, types)
                    .map_err(semantics_refusal(id, operation.id))?
            {
                minted.claim(semantics.obligation(), safety, before)?;
            }
            let op_site =
                terminal_check_tables::obligations::ExecutionSite::Operation(operation.id);
            for projection in operation.kind.structural_projections() {
                for segment in projection.path {
                    if let terminal_psi::StructuralPathSegment::RuntimeIndex {
                        obligation, ..
                    } = segment
                    {
                        minted.collection_obligation(*obligation, op_site, before)?;
                    }
                }
            }
            // Core collection indexing and ranging owe every `requires` clause
            // of their selected `core::indexing` contract (no bounds-only bypass).
            if let terminal_psi::OperationKind::ByteSequenceRead { obligation, .. }
            | terminal_psi::OperationKind::StructuralByteSequenceFieldRead {
                obligation, ..
            }
            | terminal_psi::OperationKind::ByteSequenceWrite { obligation, .. }
            | terminal_psi::OperationKind::ElementViewRead { obligation, .. }
            | terminal_psi::OperationKind::ByteSequenceSubslice { obligation, .. }
            | terminal_psi::OperationKind::ElementViewSubslice { obligation, .. } =
                &operation.kind
            {
                minted.collection_obligation(*obligation, op_site, before)?;
            }
            if let terminal_psi::OperationKind::ElementViewFixedArray { obligation, .. }
            | terminal_psi::OperationKind::EstablishElementView {
                region: terminal_psi::ElementViewRegion::WholeRepresentation { obligation, .. },
                ..
            }
            | terminal_psi::OperationKind::WriteOnlyPrimitiveStore {
                range_obligation: Some(obligation),
                ..
            } = &operation.kind
            {
                minted.claim(*obligation, safety, before)?;
            }
            if matches!(
                operation.kind,
                terminal_psi::OperationKind::EstablishElementView {
                    region: terminal_psi::ElementViewRegion::WholeCollection,
                    ..
                } | terminal_psi::OperationKind::EstablishMutableElementView {
                    region: terminal_psi::ElementViewRegion::WholeCollection,
                    ..
                }
            ) {
                minted.collection_view_contract(operation.id, before)?;
            }
            // A trapping primitive owes its own Trap coverage independently
            // of the same operation's call-contract processing.
            if matches!(operation.kind, OperationKind::TrappingInteger { .. }) {
                minted.owed(
                    ObligationKind::CrashCoverage {
                        site: CrashSite::Operation(operation.id),
                        cause: CrashCause::Trap,
                    },
                    before,
                    Construct::Operation(operation.id),
                )?;
            }
            let site = InvocationSite::Operation(operation.id);
            if let Some(inputs) = call_contracts::operation_inputs(operation) {
                minted.call_owing_crashes(
                    site,
                    inputs,
                    before,
                    Construct::Operation(operation.id),
                    CrashSite::Operation(operation.id),
                )?;
            }
            before = ProgramPoint::AfterOperation(operation.id);
        }
        for projection in block.terminator.storage_uses() {
            for segment in projection.path {
                if let terminal_psi::StructuralPathSegment::RuntimeIndex { obligation, .. } =
                    segment
                {
                    minted.collection_obligation(
                        *obligation,
                        terminal_check_tables::obligations::ExecutionSite::Block(block.id),
                        before,
                    )?;
                }
            }
        }
        if let Some((site, inputs)) = block.terminator.declared_invocation() {
            minted.call_owing_crashes(
                site,
                call_contracts::Inputs::declared(inputs),
                before,
                Construct::Block(block.id),
                CrashSite::Block(block.id),
            )?;
        }
        for (edge, actions) in block.terminator.cleanup_rosters() {
            for (ordinal, action) in actions.iter().enumerate() {
                if let terminal_psi::TerminalAffineCleanupAction::InvokeOwned(cleanup) = action {
                    let action_ordinal = crate::position(ordinal, id)?;
                    let target = minted
                        .cleanup_catalog
                        .target(cleanup)
                        .map_err(|detail| minted.foreign(Construct::Edge(edge), detail))?;
                    if !target.erased_scalar_formals.is_empty()
                        || !target.erased_proof_formals.is_empty()
                    {
                        return Err(minted.foreign(
                            Construct::Edge(edge),
                            "owned cleanup has no explicit erased argument correspondence",
                        ));
                    }
                    minted.call(
                        InvocationSite::Cleanup {
                            edge,
                            action_ordinal,
                        },
                        call_contracts::Inputs::declared(crate::owned_cleanup::inputs(cleanup)),
                        ProgramPoint::BeforeCleanup {
                            edge,
                            action_ordinal,
                        },
                        Construct::Edge(edge),
                    )?;
                }
            }
        }
        // A crashing terminator owes coverage at the point before it: its one
        // cause, or each cause among a no-normal call's continuations.
        let site = CrashSite::Block(block.id);
        let concerns = Construct::Block(block.id);
        if let Terminator::Crash { cause, .. } = &block.terminator {
            let kind = ObligationKind::CrashCoverage {
                site,
                cause: *cause,
            };
            minted.owed(kind, before, concerns)?;
        }
        // Every argument-passing edge (and every non-dispatch edge entering a
        // declared scalar block invariant) owes its destination's predicate at
        // the edge, where the proof can see the selected incoming values.
        let is_dispatch = matches!(block.terminator, Terminator::StructuralCase { .. });
        for (edge, target) in block.terminator.successor_edges() {
            let has_runtime_args = block
                .terminator
                .successors_with_runtime_arguments()
                .any(|(arg_edge, _)| arg_edge == edge);
            let has_invariant = !is_dispatch
                && module
                    .proofs
                    .scalar_block_invariants
                    .iter()
                    .any(|invariant| invariant.machine == lowered.id && invariant.header == target);
            if !has_runtime_args && !has_invariant {
                continue;
            }
            let kind = ObligationKind::ArrivalInvariant { edge };
            minted.owed(kind, ProgramPoint::Edge(edge), concerns)?;
        }
        if let Terminator::Return { edge, .. }
        | Terminator::ReturnUnit { edge, .. }
        | Terminator::ReturnStructural { edge, .. } = &block.terminator
            && !returned
                .is_uninhabited_return(&block.terminator, inhabitation)
                .map_err(|detail| minted.foreign(Construct::Block(block.id), detail))?
        {
            minted.returns(lowered, block.id, *edge)?;
        }
    }

    // A ranked cycle owes its shared well-foundedness question and one
    // comparison on each of its edges (control_flow.md: "a shared
    // well-foundedness question and comparison obligations for every
    // internal edge").
    for (kind, point, concerns) in crate::rankings::owed(lowered) {
        minted.owed(kind, point, concerns)?;
    }

    for (obligation, row) in tables.obligations.iter() {
        let concerns = Construct::Obligation(obligation);
        match row.kind {
            ObligationKind::DataDomain { operation, .. } => {
                let before = before_operation
                    .get(index(operation.get()))
                    .copied()
                    .flatten()
                    .ok_or_else(|| {
                        minted.foreign(concerns, "a data requires obligation names no operation")
                    })?;
                if row.created_at != before {
                    return Err(minted.foreign(
                        concerns,
                        "an obligation is not created at the point of what owes it",
                    ));
                }
            }
            ObligationKind::OperationSafety { .. }
            | ObligationKind::TheoremRequirement { .. }
            | ObligationKind::CallRequirement { .. }
            | ObligationKind::CollectionRequirement { .. }
            | ObligationKind::NormalGuarantee { .. }
            | ObligationKind::PublishedGuarantee { .. }
            | ObligationKind::ArrivalInvariant { .. }
            | ObligationKind::CrashCoverage { .. }
            | ObligationKind::IntegerWidthPositive { .. }
            | ObligationKind::RecordIndexCompatibility { .. }
            | ObligationKind::WellFoundedness { .. }
            | ObligationKind::RankComparison { .. } => {
                if !minted.obligations[index(obligation.get())] {
                    return Err(minted.foreign(
                        concerns,
                        "an obligation row that nothing in the lowered form owes",
                    ));
                }
            }
            // The source test is itself a question over the completed operand.
            // Its row introduces no premise; the nominal judgment checks its
            // exact place or SSA value at the recorded execution point.
            ObligationKind::ExecutableMembership { .. }
            | ObligationKind::IrrefutableCase { .. } => {}
            // Kinds the route does not serve are refused where they are
            // decided (`goal`).
            ObligationKind::Claim { .. }
            | ObligationKind::Loan { .. }
            | ObligationKind::RestorationWindow { .. }
            | ObligationKind::DomainDebt { .. }
            | ObligationKind::EstablishmentDebt { .. } => {}
        }
    }
    // An invocation row is where a callee's `ensures` becomes knowledge
    // after a call, so one that restates no call would be a premise nothing
    // established.
    if let Some((_, invocation, _)) = minted
        .invocations
        .iter()
        .filter(|(_, _, claimed)| !claimed)
        .min_by_key(|(_, invocation, _)| *invocation)
    {
        let concerns = Construct::Invocation(*invocation);
        return Err(minted.foreign(
            concerns,
            "an invocation row restates no call of this machine",
        ));
    }
    if minted.collection_contracts.iter().any(|claimed| !claimed) {
        return Err(minted.foreign(
            Construct::Machine,
            "a collection contract row restates no indexing, range, or view operation of this machine",
        ));
    }
    Ok(minted.normal_guarantees)
}

/// Refuses a value table that is not the values the lowered form declares:
/// each formal, the scalar result, each block parameter and each scalar
/// operation result, under its own identity, with its declared type and the
/// origin of what declares it.
///
/// The shared logical positions of scalar formals include structural and
/// erased predecessors; widths and ordinary value validation use this owner.
fn scalar_formals_with_origins(
    id: MachineId,
    lowered: &TerminalMachine,
    tables: &MachineTables,
) -> Checked<Vec<(ValueDeclaration, ValueOrigin)>> {
    let foreign = |value: ValueId, detail: &str| {
        refusal(
            RefusalReason::ForeignIdentity,
            id,
            Construct::Value(value),
            detail,
        )
    };
    let mut formals =
        Vec::with_capacity(lowered.parameters.len() + lowered.erased_scalar_formals.len());
    // A formal's position is its place among all the formals, erased ones
    // included. An erased scalar formal has no runtime lane, so the lowered
    // form does not say where among the formals it was written; its row
    // does. Those positions are accepted only when they strictly increase in
    // the contract's order and lie among the formals, and the runtime
    // formals then take the remaining positions in their own order.
    let erased = &lowered.contract.erased_scalar_formals;
    let total = lowered.parameter_order.len() + erased.len();
    let mut erased_positions = Vec::with_capacity(erased.len());
    for formal in erased {
        let position = match tables.values.get(formal.id).map(|row| row.origin) {
            Some(ValueOrigin::MachineParameter { position }) => position,
            _ => return Err(foreign(formal.id, "an erased formal's row is not a formal")),
        };
        let increasing = erased_positions.last().is_none_or(|last| *last < position);
        if !increasing || usize::try_from(position).map_or(true, |position| position >= total) {
            return Err(foreign(
                formal.id,
                "an erased formal's position is out of order or past the formals",
            ));
        }
        erased_positions.push(position);
        formals.push((*formal, ValueOrigin::MachineParameter { position }));
    }
    let mut runtime_positions = (0..total)
        .map(|position| crate::position(position, id))
        .collect::<Checked<Vec<u32>>>()?
        .into_iter()
        .filter(|position| erased_positions.binary_search(position).is_err());
    let mut scalars = lowered.parameters.iter();
    for kind in &lowered.parameter_order {
        let Some(position) = runtime_positions.next() else {
            break;
        };
        if !matches!(kind, BoundaryParameterKind::Scalar) {
            continue;
        }
        let Some(formal) = scalars.next() else {
            break;
        };
        formals.push((*formal, ValueOrigin::MachineParameter { position }));
    }
    if let Some(formal) = scalars.next() {
        return Err(foreign(
            formal.id,
            "a scalar formal has no position among the formals",
        ));
    }
    Ok(formals)
}

/// The type of a value is what Terminal semantics states an operation's goal
/// over and what the kernel bounds the value by, and its origin is what the
/// payload judgment reads to learn which test a condition is the result of.
/// The one kind of row the lowered form does not declare is the content a
/// formal's leaf held at entry, which no operation produces; `places` checks
/// those against the formal's type. A declared value restated as one would
/// make a read of that leaf equal to it.
fn values_are_declared(
    id: MachineId,
    lowered: &TerminalMachine,
    tables: &MachineTables,
) -> Checked<()> {
    let foreign = |value: ValueId, detail: &str| {
        refusal(
            RefusalReason::ForeignIdentity,
            id,
            Construct::Value(value),
            detail,
        )
    };
    let mut seen = vec![0u64; tables.values.len().div_ceil(64)];
    let mut first_mismatch = usize::MAX;
    let mut declare = |value: ValueDeclaration, origin: ValueOrigin| -> Checked<()> {
        let position = index(value.id.get());
        let row = tables
            .values
            .get(value.id)
            .ok_or_else(|| foreign(value.id, "the lowered form declares a value with no row"))?;
        let mask = 1u64 << (position % 64);
        let word = &mut seen[position / 64];
        if *word & mask != 0 {
            return Err(foreign(
                value.id,
                "the lowered form declares one value twice",
            ));
        }
        *word |= mask;
        // Declaration faults take precedence. Report row faults afterwards in
        // table order, including undeclared rows before the first mismatch.
        if row.scalar_type != value.scalar_type || row.origin != origin {
            first_mismatch = first_mismatch.min(position);
        }
        Ok(())
    };
    for (formal, origin) in scalar_formals_with_origins(id, lowered, tables)? {
        declare(formal, origin)?;
    }
    if let TerminalMachineResult::Scalar(result) = &lowered.result {
        declare(*result, ValueOrigin::MachineResult)?;
    }
    for block in &lowered.blocks {
        for (position, parameter) in block
            .parameters
            .iter()
            .chain(&block.erased_scalar_formals)
            .enumerate()
        {
            declare(
                *parameter,
                ValueOrigin::BlockParameter {
                    block: block.id,
                    position: crate::position(position, id)?,
                },
            )?;
        }
        for operation in &block.operations {
            if let Some(result) = operation.result.as_scalar() {
                declare(result, ValueOrigin::Operation(operation.id))?;
            }
        }
    }
    for (position, (value, row)) in tables.values.iter().enumerate() {
        if position == first_mismatch {
            return Err(foreign(
                value,
                "a value row is not the value the lowered form declares under its identity",
            ));
        }
        if seen[position / 64] & (1u64 << (position % 64)) == 0
            && !row.origin.is_storage_observation()
        {
            return Err(foreign(
                value,
                "a value row that nothing in the lowered form declares",
            ));
        }
    }
    Ok(())
}

impl Minted<'_> {
    /// One normal return owes one `NormalGuarantee` per `ensures` clause, on
    /// its edge. The lowered form does not name these rows, so each is found
    /// by its kind; a second row of the same kind stays unclaimed and is
    /// refused with the rows nothing owes.
    fn returns(&mut self, lowered: &TerminalMachine, block: BlockId, exit: EdgeId) -> Checked<()> {
        for (clause, ensures) in lowered.contract.ensures.iter().enumerate() {
            let clause = crate::position(clause, self.machine)?;
            let kind = ObligationKind::NormalGuarantee {
                exit,
                clause,
                published: ensures.obligation,
            };
            let obligation = self
                .normal_guarantees
                .get(exit, clause, ensures.obligation)
                .ok_or_else(|| {
                    self.foreign(
                        Construct::Block(block),
                        "a normal return owes a guarantee with no row",
                    )
                })?;
            self.claim(obligation, kind, ProgramPoint::Edge(exit))?;
        }
        Ok(())
    }
}

#[cfg(test)]
mod opaque_extent_tests {
    use super::*;

    #[test]
    fn only_an_explicit_abstract_referent_excludes_unknown_storage_from_extent_search() {
        let mut module = terminal_psi::TerminalModule::declarations();
        let mut identities = terminal_psi::TerminalIdentityTableBuilder::default();
        let identity = identities.intern("opaque extent search");
        module.identities = identities.build();
        let id = StructuralTypeId::new(1).unwrap();
        assert!(
            contains_parameter_extent(&module, id),
            "a missing declaration cannot bypass the dependent-call check"
        );
        module
            .types
            .structural_referents
            .push(terminal_psi::StructuralReferentIdentity {
                id,
                identity,
                foreign_descriptor: true,
                abstract_opaque: false,
            });
        assert!(
            contains_parameter_extent(&module, id),
            "a referent row alone grants no opacity authority"
        );
        module.types.structural_referents[0].abstract_opaque = true;
        assert!(!contains_parameter_extent(&module, id));
        module
            .types
            .structural_types
            .push(terminal_psi::StructuralTypeDeclaration {
                declaration_identity: Default::default(),
                quotient_carrier: None,
                id,
                identity,
                owns_linear_claim: false,
                multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
                no_code_affine_cleanup: false,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                shape: terminal_psi::StructuralTypeShape::FixedArray {
                    element: StructuralTypeId::new(2).unwrap(),
                    length: terminal_psi::ArrayExtent::Parameter {
                        owner: MachineId::new(1).unwrap(),
                        value: ValueId::new(1).unwrap(),
                    },
                },
                scalar_restriction: None,
                requires: Vec::new(),
            });
        assert!(
            contains_parameter_extent(&module, id),
            "an opaque marker cannot hide a concrete parameter extent"
        );
    }
}
