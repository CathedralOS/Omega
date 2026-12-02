/*
What a rejection states: the condition that was not proved, with the authored
names and arguments needed to locate and repair it. For example a call requirement
reads "cannot prove requires contract for call halve from run: count > 1",
where the lowered form alone could only say "requires clause 1 of the called
machine".

The obligation kind and the lowered form give the identities: the callee and
clause of a `CallRequirement`, the operation of an `OperationSafety` and its
carrier, the machine of a guarantee. Elaboration's names table
(`crate::lowering::MachineNames`) gives what to call them: machine and
state names, each clause's authored text, the binder an operation's value
lands in, and a call's argument text, so a callee clause is stated over the
caller's actuals. Without that table (bodies
lowered without typed trees) a statement names the identities only.

A statement says what was not proved, never that it is false
(`wiki/spec/build/compiler_request.md`, "Outcomes": "Failure to find a proof
is not proof of falsehood"). An unproved condition is not described as
"provably zero" or "structurally false": neither follows from failed search.
*/

use semantic_vocabulary::{
    CrashCause, IntegerCarrier, IntegerSign, InvocationSite, MachineId, ObligationId, OperationId,
    ScalarType,
};
use terminal_check_tables::MachineTables;
use terminal_check_tables::edges::Callee;
use terminal_check_tables::obligations::{CrashSite, ExecutionSite, ObligationKind};
use terminal_check_tables::{
    names::{Binder, MachineNames},
    program::{Elaboration, SourceOrigin},
};
use terminal_psi::{
    ArrayExtent, OperationKind, OperationResult, StructuralTypeShape, TerminalModule,
};

/// The statement of one unproved obligation of `machine`, which arises at
/// `site`.
pub(crate) fn unproved(
    elaboration: &Elaboration,
    machine: MachineId,
    tables: &MachineTables,
    obligation: ObligationId,
    kind: ObligationKind,
    site: SourceOrigin,
) -> String {
    let names = elaboration.names.get(machine);
    match kind {
        ObligationKind::ExecutableMembership { .. } => {
            String::from("the tested value must retain authorized provenance for this domain")
        }
        ObligationKind::IrrefutableCase { .. } => String::from(
            "a case `let` pattern requires live facts that prove the subject holds that case",
        ),
        ObligationKind::IntegerWidthPositive { parameter } => {
            let binder = tables
                .values
                .get(parameter)
                .and_then(|row| match row.origin {
                    terminal_check_tables::values::ValueOrigin::MachineParameter { position } => {
                        names.and_then(|names| names.formals.get(usize::try_from(position).ok()?))
                    }
                    _ => None,
                });
            match binder {
                Some(binder) => format!("cannot prove integer width `{binder}` is positive"),
                None => String::from("cannot prove integer width is positive"),
            }
        }
        ObligationKind::RecordIndexCompatibility { .. } => {
            String::from("cannot prove same-family record indices are equal")
        }
        ObligationKind::TheoremRequirement { clause, .. } => format!(
            "cannot prove premise {} of the supplied theorem",
            u64::from(clause) + 1
        ),
        ObligationKind::CallRequirement { invocation, clause } => {
            let callee = tables
                .invocations
                .get(invocation)
                .and_then(|row| match row.callee {
                    Callee::Declared(semantic_vocabulary::TargetMachineCallable::Machine(
                        callee,
                    )) => Some(callee),
                    Callee::Selected { .. }
                    | Callee::Declared(semantic_vocabulary::TargetMachineCallable::Boundary(_)) => {
                        None
                    }
                });
            let callee_names = callee.and_then(|callee| elaboration.names.get(callee));
            let text = callee_names.and_then(|callee_names| {
                let clause = callee_names.requires.get(usize::try_from(clause).ok()?)?;
                let arguments = site
                    .span()
                    .and_then(|span| names.and_then(|names| names.arguments(span)));
                let over_actuals = clause.render(&|position| {
                    arguments
                        .and_then(|arguments| arguments.get(position))
                        .or_else(|| callee_names.formals.get(position))
                        .cloned()
                        .unwrap_or_else(|| String::from("?"))
                });
                Some((over_actuals, callee_names.authored(clause)))
            });
            match (names, callee_names, text) {
                // Show both the substituted obligation and its authored
                // requirement so the caller can establish the missing fact.
                (Some(names), Some(callee_names), Some((text, _)))
                    if matches!(
                        site,
                        SourceOrigin::Unpositioned(
                            terminal_check_tables::program::Unpositioned::ConformanceWitness
                        )
                    ) =>
                {
                    format!(
                        "cannot prove that requirement `{}` implies `{text}` required by implementation `{}`",
                        names.machine, callee_names.machine
                    )
                }
                (Some(names), Some(callee_names), Some((text, fact))) => format!(
                    "cannot prove requires contract for call {} from {}: {text} (needs fact \
                     `{fact}` here; establish it before the call via a prior contract \
                     guarantee, domain membership, or guard) in state `{}`",
                    callee_names.machine, names.machine, names.state
                ),
                _ => format!(
                    "cannot prove requires clause {} of the called machine",
                    u64::from(clause) + 1
                ),
            }
        }
        ObligationKind::NormalGuarantee { clause, .. }
        | ObligationKind::PublishedGuarantee { clause } => {
            let text = names.and_then(|names| {
                let text = names.ensures.get(usize::try_from(clause).ok()?)?;
                Some((names, names.authored(text)))
            });
            match text {
                Some((names, text)) => match names.exit_statement(site) {
                    Some(statement) => format!(
                        "cannot prove ensures contract for exit from {} at statement {statement}: \
                         {text}",
                        names.machine
                    ),
                    None => format!(
                        "cannot prove ensures contract for exit from {}: {text}",
                        names.machine
                    ),
                },
                None => format!("cannot prove ensures clause {}", u64::from(clause) + 1),
            }
        }
        ObligationKind::OperationSafety { site: execution } => {
            let statement = match execution {
                ExecutionSite::Operation(operation) => {
                    operation_safety(elaboration, machine, names, operation, obligation, site)
                }
                ExecutionSite::Block(_) => format!(
                    "cannot prove storage index bounds in {}",
                    owner(names, site)
                ),
            };
            match indexed_extent(&elaboration.module, machine, execution, obligation) {
                Some(IndexedExtent::Fixed {
                    index: Some(index),
                    extent,
                }) => {
                    format!("{statement}: cannot prove index `{index}` is within length {extent}")
                }
                Some(IndexedExtent::Fixed {
                    index: None,
                    extent,
                }) => {
                    format!("{statement}: cannot prove index is within length {extent}")
                }
                Some(IndexedExtent::Runtime) => {
                    format!(
                        "cannot prove storage index bounds in {}",
                        owner(names, site)
                    )
                }
                Some(IndexedExtent::View) => {
                    format!("{statement}: cannot prove index is within length")
                }
                None => statement,
            }
        }
        ObligationKind::CollectionRequirement { contract, clause } => {
            let Some(row) = tables.collection_contracts.get(contract) else {
                return format!(
                    "cannot prove requires clause {} of collection operation in {}",
                    u64::from(clause) + 1,
                    owner(names, site)
                );
            };
            if row.terminal_obligation == Some(obligation) {
                let statement = match row.site {
                    ExecutionSite::Operation(operation) => {
                        operation_safety(elaboration, machine, names, operation, obligation, site)
                    }
                    ExecutionSite::Block(_) => format!(
                        "cannot prove storage index bounds in {}",
                        owner(names, site)
                    ),
                };
                match indexed_extent(&elaboration.module, machine, row.site, obligation) {
                    Some(IndexedExtent::Fixed {
                        index: Some(index),
                        extent,
                    }) => format!(
                        "{statement}: cannot prove index `{index}` is within length {extent}"
                    ),
                    Some(IndexedExtent::Fixed {
                        index: None,
                        extent,
                    }) => format!("{statement}: cannot prove index is within length {extent}"),
                    Some(IndexedExtent::Runtime) => format!(
                        "cannot prove storage index bounds in {}",
                        owner(names, site)
                    ),
                    Some(IndexedExtent::View) => {
                        format!("{statement}: cannot prove index is within length")
                    }
                    None => statement,
                }
            } else {
                format!(
                    "cannot prove requires clause {} of core indexing operation `{:?}` in {}",
                    u64::from(clause) + 1,
                    row.primitive,
                    owner(names, site)
                )
            }
        }
        ObligationKind::DataDomain { clause, .. } => format!(
            "cannot prove requires clause {} of a data type in {}",
            u64::from(clause) + 1,
            owner(names, site)
        ),
        ObligationKind::ArrivalInvariant { edge } => {
            head_arrival(elaboration, machine, tables, edge, site)
                .or_else(|| {
                    established_predicate_arrival(elaboration, machine, tables, edge, names, site)
                })
                .unwrap_or_else(|| {
                    format!("cannot prove block invariant in {}", owner(names, site))
                })
        }
        ObligationKind::CrashCoverage { site: crash, cause } => {
            crash_coverage(elaboration, tables, names, crash, cause, site)
        }
        // A failed comparison is stated as what the witness needs of the
        // call, never as "the loop does not end": the measure was not
        // shown to go down, which is not a proof that it does not.
        ObligationKind::RankComparison { edge, .. } => {
            let strict = elaboration
                .module
                .machine(machine)
                .and_then(|lowered| crate::rankings::claims_strict(lowered, edge));
            match strict {
                Some(false) => format!(
                    "cannot prove the `terminates by` measure does not grow in {}",
                    owner(names, site)
                ),
                _ => format!(
                    "cannot prove the `terminates by` measure decreases at this call in {} \
                     (each complete cycle requires strict descent; establish it \
                     via a guard or a `requires` of this machine)",
                    owner(names, site)
                ),
            }
        }
        ObligationKind::WellFoundedness { .. } => format!(
            "cannot prove the `terminates by` measure is bounded below in {}",
            owner(names, site)
        ),
        ObligationKind::Claim { .. }
        | ObligationKind::Loan { .. }
        | ObligationKind::RestorationWindow { .. }
        | ObligationKind::DomainDebt { .. }
        | ObligationKind::EstablishmentDebt { .. } => {
            format!(
                "cannot prove conserved obligation in {}",
                owner(names, site)
            )
        }
    }
}

/// Name the authored predicate that an arrival must establish. The same
/// invariant proof checks cast conditions and private ranking intervals.
fn established_predicate_arrival(
    elaboration: &Elaboration,
    machine: MachineId,
    tables: &MachineTables,
    edge: semantic_vocabulary::EdgeId,
    names: Option<&MachineNames>,
    site: SourceOrigin,
) -> Option<String> {
    let terminal_check_tables::edges::Destination::Block(established) =
        tables.edges.get(edge)?.destination
    else {
        return None;
    };
    use terminal_check_tables::program::EstablishedCondition;
    let (claim, stated) = match &elaboration
        .sources
        .get(machine)?
        .predicate_establishments
        .iter()
        .find(|(block, _)| *block == established)?
        .1
    {
        EstablishedCondition::AssemblyBlockEntry(label) => {
            return Some(format!(
                "cannot prove the entry requirement of assembly block `{label}` from the incoming register state in {}",
                owner(names, site)
            ));
        }
        EstablishedCondition::DispatchCoverage => {
            return Some(format!(
                "cannot prove the last guard covers every remaining arrival in {}. Add a `_ ->` arm",
                owner(names, site)
            ));
        }
        EstablishedCondition::FixedRankBound => {
            return Some(format!(
                "cannot prove the fixed bound of `Nat::IncreasingTo` is unchanged on the recursive transfer in {}",
                owner(names, site)
            ));
        }
        EstablishedCondition::RankRange => {
            return Some(format!(
                "cannot prove the normalized `terminates by` measure lies in its declared rank range in {}",
                owner(names, site)
            ));
        }
        EstablishedCondition::RankDecrease => {
            return Some(format!(
                "cannot prove the `terminates by` measure decreases at this call in {}",
                owner(names, site)
            ));
        }
        EstablishedCondition::DomainMembership(stated) => {
            ("the value of this cast is in the domain it adds", stated)
        }
        EstablishedCondition::ExactRepresentation(stated) => {
            ("the required condition of this cast", stated)
        }
    };
    Some(format!(
        "cannot prove {claim} in {}: {stated} (needs that fact about the operand here; \
         establish it before the cast via a guard, a prior contract guarantee or a `requires` \
         of this machine)",
        owner(names, site)
    ))
}

/// An arrival into a loop head is a call of the head's member, and the
/// head's invariant is that member's `requires`
/// (`wiki/spec/language/state_contracts.md`: "Machine `requires` applies at
/// every invocation, including terminal and recursive calls."). It is stated
/// over the call's requirement: the clauses over
/// the call's actuals, then as the member wrote them, and the calling
/// machine's state. The calling machine is the one whose names record a
/// call at the arrival's site. `None` for a join, whose predicate the
/// checker inferred, and for the entry's jump, which no call made.
fn head_arrival(
    elaboration: &Elaboration,
    machine: MachineId,
    tables: &MachineTables,
    edge: semantic_vocabulary::EdgeId,
    site: SourceOrigin,
) -> Option<String> {
    let terminal_check_tables::edges::Destination::Block(head) =
        tables.edges.get(edge)?.destination
    else {
        return None;
    };
    let member = elaboration
        .sources
        .get(machine)?
        .heads
        .iter()
        .find(|(block, _)| *block == head)?
        .1;
    let callee = elaboration.names.get(member)?;
    let span = site.span()?;
    let (caller, arguments) = elaboration
        .names
        .iter()
        .find_map(|(_, names)| Some((names, names.arguments(span)?)))?;
    if callee.requires.is_empty() {
        return None;
    }
    let over_actuals: Vec<String> = callee
        .requires
        .iter()
        .map(|clause| {
            clause.render(&|position| {
                arguments
                    .get(position)
                    .or_else(|| callee.formals.get(position))
                    .cloned()
                    .unwrap_or_else(|| String::from("?"))
            })
        })
        .collect();
    let authored: Vec<String> = callee
        .requires
        .iter()
        .map(|clause| callee.authored(clause))
        .collect();
    Some(format!(
        "cannot prove requires contract for call {} from {}: {} (needs fact `{}` here; \
         establish it before the call via a prior contract guarantee, domain membership, or \
         guard) in state `{}`",
        callee.machine,
        caller.machine,
        over_actuals.join(" && "),
        authored.join(" && "),
        caller.state
    ))
}

/// An uncovered crash names the route the caller must publish: a surviving
/// call route names the
/// caller and callee, a `crash` statement names its machine, and both say
/// what to publish. The diagnostic uses the retained source site rather
/// than inventing a position from lowered operation numbering.
fn crash_coverage(
    elaboration: &Elaboration,
    tables: &MachineTables,
    names: Option<&MachineNames>,
    crash: CrashSite,
    cause: CrashCause,
    site: SourceOrigin,
) -> String {
    let Some(names) = names else {
        return format!("cannot prove crash coverage in {}", owner(names, site));
    };
    // A call site is an operation, or a block that ends in a call with no
    // normal return or in a boundary call's completion; either way the
    // invocation row says it is a call.
    let at_site = |site: InvocationSite| match (crash, site) {
        (CrashSite::Operation(operation), InvocationSite::Operation(called)) => operation == called,
        (
            CrashSite::Block(block),
            InvocationSite::InvokeNoNormal(edge) | InvocationSite::ExternalCompletion(edge),
        ) => tables
            .edges
            .get(edge)
            .is_some_and(|row| row.source == block),
        _ => false,
    };
    let call = tables.invocations.iter().find(|(_, row)| at_site(row.site));
    // A machine callee has names of its own. A boundary requirement has
    // none, so the caller's record of the call at this site names it.
    let callee = call.and_then(|(_, row)| match row.callee {
        Callee::Declared(semantic_vocabulary::TargetMachineCallable::Machine(callee)) => {
            elaboration
                .names
                .get(callee)
                .map(|callee| callee.machine.as_str())
        }
        Callee::Declared(semantic_vocabulary::TargetMachineCallable::Boundary(_)) => {
            names.callee(site.span()?)
        }
        Callee::Selected { .. } => None,
    });
    match callee {
        Some(callee) => format!(
            "call from `{}` to `{callee}` has an uncovered {cause:?} crash route; publish a \
             same-cause route whose guard covers this invocation",
            names.machine
        ),
        None => format!(
            "machine `{}` has an uncovered {cause:?} crash; publish a same-cause `crashes` \
             route whose guard covers this site",
            names.machine
        ),
    }
}

enum IndexedExtent {
    Fixed { index: Option<u64>, extent: u64 },
    Runtime,
    View,
}

/// Name the exact storage projection that owns the failed bound. A single
/// operation can index several arrays, so the operation alone cannot identify
/// the extent. The index comes back too when it is a constant, so the message
/// can say which index fell outside (`values[8]` into `[i32; 8]`).
fn indexed_extent(
    module: &TerminalModule,
    machine: MachineId,
    site: ExecutionSite,
    obligation: ObligationId,
) -> Option<IndexedExtent> {
    let lowered = module.machine(machine)?;
    let projections = match site {
        ExecutionSite::Operation(operation) => {
            lowered.operation(operation)?.kind.structural_projections()
        }
        ExecutionSite::Block(block) => lowered.block(&block)?.terminator.storage_uses(),
    };
    if let Some(found) = projections.into_iter().find_map(|projection| {
        let (position, index) =
            projection
                .path
                .iter()
                .enumerate()
                .find_map(|(position, step)| match step.runtime_index() {
                    Some((index, owner)) if owner == obligation => Some((position, index)),
                    _ => None,
                })?;
        let root = lowered.structural_place_type(projection.root).or_else(|| {
            lowered
                .block_structural_parameters()
                .find(|parameter| parameter.place == projection.root)
                .map(|parameter| parameter.structural_type)
        })?;
        let array = terminal_semantics::runtime_structural_path_tip(
            module.types.structural_types.iter(),
            root,
            &projection.path[..position],
        )?;
        match array.shape {
            StructuralTypeShape::FixedArray {
                length: ArrayExtent::Literal(extent),
                ..
            } => Some(IndexedExtent::Fixed {
                index: terminal_semantics::constant_runtime_index(lowered, index),
                extent,
            }),
            StructuralTypeShape::FixedArray { .. } | StructuralTypeShape::ElementView { .. } => {
                Some(IndexedExtent::Runtime)
            }
            _ if array.shape.is_borrowed_byte_view() => Some(IndexedExtent::Runtime),
            _ => None,
        }
    }) {
        return Some(found);
    }
    let ExecutionSite::Operation(operation) = site else {
        return None;
    };
    let matches_view_index = matches!(
        lowered.operation(operation)?.kind,
        OperationKind::ByteSequenceRead {
            obligation: owner, ..
        } | OperationKind::ByteSequenceWrite {
            obligation: owner, ..
        } | OperationKind::ElementViewRead {
            obligation: owner, ..
        } | OperationKind::ElementViewWrite {
            obligation: owner, ..
        } | OperationKind::StructuralByteSequenceFieldRead {
            obligation: owner, ..
        } | OperationKind::StructuralByteSequenceFieldByteStore {
            obligation: owner, ..
        } if owner == obligation
    );
    matches_view_index.then_some(IndexedExtent::View)
}

/// A partial operation's unproved safety condition: overflow of an add, subtract or
/// multiply, the count of a shift, the definedness of a division or
/// remainder. Each names the operation's carrier.
fn operation_safety(
    elaboration: &Elaboration,
    machine: MachineId,
    names: Option<&MachineNames>,
    operation: OperationId,
    obligation: ObligationId,
    site: SourceOrigin,
) -> String {
    let owner = owner(names, site);
    let found = elaboration
        .module
        .machine(machine)
        .and_then(|lowered| lowered.operation(operation));
    let Some(found) = found else {
        return format!("cannot prove operation safety in {owner}");
    };
    let carrier = match &found.result {
        OperationResult::Scalar(declaration) => primitive(declaration.scalar_type),
        OperationResult::Unit | OperationResult::Structural(_) => String::from("?"),
    };
    let signed = matches!(
        &found.result,
        OperationResult::Scalar(declaration)
            if matches!(declaration.scalar_type, ScalarType::Integer(integer) if integer.sign() == IntegerSign::Signed)
    );
    let partial = |operation: &str| {
        let conditions = if signed {
            "the divisor must be proven nonzero and the signed `MIN / -1` primitive pair must \
             be excluded"
        } else {
            "the divisor must be proven nonzero"
        };
        format!("partial exact {operation} in {owner}: {conditions}")
    };
    match found.kind {
        OperationKind::ByteSequenceSubslice {
            obligation: range, ..
        }
        | OperationKind::ElementViewSubslice {
            obligation: range, ..
        } if range == obligation => {
            format!("cannot prove subslice range in {owner}: need start <= end <= slice length")
        }
        OperationKind::ExactIntegerAdd { .. }
        | OperationKind::ExactIntegerSubtract { .. }
        | OperationKind::ExactIntegerMultiply { .. } => format!(
            "exact arithmetic in {owner} may overflow `{carrier}`: the operands are not provably \
             in range (decision 17 -- exact arithmetic is a proof obligation)"
        ),
        // A left shift's goal is a conjunction: the count is below the width
        // and the shifted value fits. The route does not say which conjunct
        // failed, so the statement names both.
        OperationKind::ExactIntegerShiftLeft { .. } => format!(
            "exact arithmetic in {owner} may overflow `{carrier}`: the shift count is not \
             provably below the operand width or the shifted value is not provably in range"
        ),
        OperationKind::ExactIntegerShiftRight { .. } => {
            format!(
                "shift count in {owner} is not provably below the operand width for `{carrier}`"
            )
        }
        // The operand's carrier is not named because
        // the operation row holds only the operand's value identity.
        OperationKind::IntegerExactCast { .. } => format!(
            "Exact integer cast in {owner} to `{carrier}` is not provably representable; \
             constrain the source with a range or dominating guard, or use a named Wrapping, \
             Saturating, or Trapping conversion"
        ),
        OperationKind::ExactIntegerDivide { .. } => partial("division"),
        OperationKind::ExactIntegerRemainder { .. } => partial("remainder"),
        _ => format!("cannot prove operation safety in {owner}"),
    }
}

/// One fact in force before a branch, as an unreachable-branch warning names
/// it: an entry requirement or a callee's guarantee as authored, otherwise
/// what kind of fact it is.
pub(crate) fn premise(
    elaboration: &Elaboration,
    machine: MachineId,
    premise: terminal_check_tables::values::Justification,
) -> String {
    use terminal_check_tables::values::Justification;
    let clause = |names: Option<&MachineNames>, clause: u32, ensures: bool| {
        let names = names?;
        let clauses = if ensures {
            &names.ensures
        } else {
            &names.requires
        };
        Some(names.authored(clauses.get(usize::try_from(clause).ok()?)?))
    };
    let names = elaboration.names.get(machine);
    match premise {
        Justification::EntryRequirement { clause: position } => {
            clause(names, position, false).unwrap_or_else(|| String::from("an entry requirement"))
        }
        Justification::TheoremGuarantee { .. } => String::from("a supplied theorem's conclusion"),
        Justification::CalleeGuarantee {
            invocation,
            clause: position,
        } => elaboration
            .tables
            .machines
            .get(machine)
            .and_then(|tables| tables.invocations.get(invocation))
            .and_then(|row| match row.callee {
                Callee::Declared(semantic_vocabulary::TargetMachineCallable::Machine(callee)) => {
                    let callee_names = elaboration.names.get(callee)?;
                    Some(format!(
                        "`{}` ensures {}",
                        callee_names.machine,
                        clause(Some(callee_names), position, true)?
                    ))
                }
                _ => None,
            })
            .unwrap_or_else(|| String::from("a callee's guarantee")),
        Justification::CallCongruence { .. } => {
            String::from("the value an earlier call of the same operation returned")
        }
        Justification::RealizationGuarantee { .. } => {
            String::from("what a member of the same implementation ensures of itself")
        }
        Justification::BranchCondition { .. } => String::from("an earlier branch condition"),
        Justification::ExcludedDispatchCase { .. } => {
            String::from("the dispatch observes a different case on every arrival")
        }
        Justification::DispatchBinding { .. } => String::from("the case a dispatch selected"),
        Justification::BlockInvariant { .. } => String::from("a block invariant"),
        Justification::FormalType => String::from("the declared type of a formal"),
        Justification::Derived { .. } | Justification::OperationSemantics(_) => {
            String::from("a derived fact")
        }
    }
}

/// Where a value is computed, using the retained authored binder:
/// "machine `run` state `entry` local `quotient`", or "... return value".
pub(crate) fn owner(names: Option<&MachineNames>, site: SourceOrigin) -> String {
    let Some(names) = names else {
        return String::from("this machine");
    };
    let mut owner = format!("machine `{}` state `{}`", names.machine, names.state);
    let binder = site.span().and_then(|span| names.binder(span));
    match binder {
        Some(Binder::Local(name)) => {
            owner.push_str(" local `");
            owner.push_str(name);
            owner.push('`');
        }
        Some(Binder::ReturnValue) => owner.push_str(" return value"),
        None => {}
    }
    owner
}

/// Format a validated order counterexample using the machine's authored formal
/// and local names wherever they are available.
pub(crate) fn counterexample(
    elaboration: &Elaboration,
    machine: MachineId,
    tables: &MachineTables,
    obligation: ObligationKind,
    site: SourceOrigin,
    counterexample: &crate::prove::OrderCounterexample,
) -> String {
    let names = elaboration.names.get(machine);
    let lowered = elaboration.module.machine(machine);
    let sources = elaboration.sources.get(machine);
    let place_formal_name = |root: semantic_vocabulary::PlaceId| -> Option<String> {
        let lowered = lowered?;
        let names = names?;
        let erased_positions: Vec<usize> = lowered
            .contract
            .erased_scalar_formals
            .iter()
            .filter_map(|formal| match tables.values.get(formal.id)?.origin {
                terminal_check_tables::values::ValueOrigin::MachineParameter { position } => {
                    usize::try_from(position).ok()
                }
                _ => None,
            })
            .collect();
        let total = lowered.parameter_order.len() + lowered.contract.erased_scalar_formals.len();
        let mut runtime_positions = (0..total).filter(|pos| !erased_positions.contains(pos));
        let mut structural = lowered.structural_parameters.iter();
        for kind in &lowered.parameter_order {
            let position = runtime_positions.next()?;
            if matches!(kind, terminal_psi::BoundaryParameterKind::Structural) {
                let formal = structural.next()?;
                if formal.place == root {
                    return names.formals.get(position).cloned();
                }
            }
        }
        None
    };
    // The failed call names its evaluated arguments even when a nested
    // expression has no local binder. Match their exact lowered value IDs.
    let call_arguments = match obligation {
        ObligationKind::CallRequirement { invocation, .. } => tables
            .invocations
            .get(invocation)
            .zip(site.span().and_then(|span| names?.arguments(span)))
            .filter(|(call, arguments)| call.actuals.len() == arguments.len()),
        _ => None,
    };
    let format_subject = |subject: &crate::prove::CounterexampleSubject| -> String {
        match subject {
            crate::prove::CounterexampleSubject::Value(id) => {
                if let Some(row) = tables.values.get(*id) {
                    match row.origin {
                        terminal_check_tables::values::ValueOrigin::MachineParameter {
                            position,
                        } => {
                            if let Some(name) = names.and_then(|names| {
                                usize::try_from(position)
                                    .ok()
                                    .and_then(|p| names.formals.get(p))
                            }) {
                                return name.clone();
                            }
                        }
                        terminal_check_tables::values::ValueOrigin::MachineResult => {
                            return String::from("result");
                        }
                        terminal_check_tables::values::ValueOrigin::Operation(op) => {
                            if let Some(Binder::Local(name)) = sources
                                .and_then(|sources| sources.operations.get(op))
                                .and_then(|origin| origin.span())
                                .and_then(|span| names.and_then(|names| names.binder(span)))
                            {
                                return name.clone();
                            }
                        }
                        terminal_check_tables::values::ValueOrigin::StorageContent {
                            place,
                            ..
                        } => {
                            let mut current = place;
                            let mut segments = Vec::new();
                            let mut root_place = None;
                            while let Some(place_row) = tables.places.get(current) {
                                match place_row.origin {
                                    terminal_check_tables::bindings::PlaceOrigin::Root(root) => {
                                        root_place = Some(root);
                                        break;
                                    }
                                    terminal_check_tables::bindings::PlaceOrigin::Projection {
                                        parent,
                                        segment,
                                    } => {
                                        segments.push(segment);
                                        current = parent;
                                    }
                                }
                            }
                            if let Some(root) = root_place
                                && let Some(mut rendered) = place_formal_name(root)
                            {
                                for segment in segments.into_iter().rev() {
                                    match segment {
                                        terminal_check_tables::bindings::Segment::Field(field) => {
                                            rendered.push_str(&format!(".field_{}", field.get()));
                                        }
                                        terminal_check_tables::bindings::Segment::FixedIndex(
                                            idx,
                                        ) => {
                                            rendered.push_str(&format!("[{idx}]"));
                                        }
                                        terminal_check_tables::bindings::Segment::RuntimeIndex {
                                            ..
                                        }
                                        | terminal_check_tables::bindings::Segment::AnyElement => {
                                            rendered.push_str("[*]");
                                        }
                                        terminal_check_tables::bindings::Segment::Case(case) => {
                                            rendered.push_str(&format!("::case_{}", case.get()));
                                        }
                                        terminal_check_tables::bindings::Segment::Extent => {
                                            rendered.push_str(".length");
                                        }
                                        terminal_check_tables::bindings::Segment::Referent
                                        | terminal_check_tables::bindings::Segment::RepresentationView { .. }
                                        | terminal_check_tables::bindings::Segment::UnknownContents => {}
                                    }
                                }
                                return rendered;
                            }
                        }
                        _ => {}
                    }
                }
                if let Some((call, arguments)) = call_arguments
                    && let Some(position) = call.actuals.iter().position(|actual| {
                        *actual == terminal_check_tables::edges::Actual::Value(*id)
                    })
                {
                    return arguments[position].clone();
                }
                format!("v{}", id.get())
            }
            crate::prove::CounterexampleSubject::Read(
                semantic_vocabulary::ScalarTerm::StructuralRead { root, path, .. },
            ) => {
                let mut rendered =
                    place_formal_name(*root).unwrap_or_else(|| format!("place_{}", root.get()));
                for step in path {
                    match step {
                        semantic_vocabulary::ScalarReadProjection::Extent => {
                            rendered.push_str(".length");
                        }
                        semantic_vocabulary::ScalarReadProjection::Alignment => {
                            rendered.push_str(".alignment");
                        }
                        semantic_vocabulary::ScalarReadProjection::Referent => {}
                        semantic_vocabulary::ScalarReadProjection::Static(
                            semantic_vocabulary::CanonicalStructuralPathSegment::Field(field),
                        ) => {
                            rendered.push_str(&format!(".field_{}", field.get()));
                        }
                        semantic_vocabulary::ScalarReadProjection::Static(
                            semantic_vocabulary::CanonicalStructuralPathSegment::FixedIndex(idx),
                        ) => {
                            rendered.push_str(&format!("[{idx}]"));
                        }
                        semantic_vocabulary::ScalarReadProjection::Static(
                            semantic_vocabulary::CanonicalStructuralPathSegment::Case(case),
                        ) => {
                            rendered.push_str(&format!("::case_{}", case.get()));
                        }
                        semantic_vocabulary::ScalarReadProjection::Static(
                            semantic_vocabulary::CanonicalStructuralPathSegment::Referent,
                        ) => {}
                        semantic_vocabulary::ScalarReadProjection::Index(_) => {
                            rendered.push_str("[*]");
                        }
                    }
                }
                rendered
            }
            crate::prove::CounterexampleSubject::Read(other) => format!("{other:?}"),
        }
    };
    counterexample
        .assignments
        .iter()
        .map(|(subject, value)| format!("{} = {value}", format_subject(subject)))
        .collect::<Vec<_>>()
        .join(", ")
}

/// A scalar type as Omega spells it.
fn primitive(scalar_type: ScalarType) -> String {
    match scalar_type {
        ScalarType::Boolean => String::from("bool"),
        ScalarType::IeeeFloat(_) => String::from("float"),
        ScalarType::Callable(contract) => format!("machine contract {}", contract.get()),
        ScalarType::Integer(integer) => {
            let sign = match integer.sign() {
                IntegerSign::Signed => 'i',
                IntegerSign::Unsigned => 'u',
            };
            match integer.carrier() {
                IntegerCarrier::Address => format!("{sign}size"),
                IntegerCarrier::Fixed | IntegerCarrier::Unbounded => match integer.width() {
                    None => sign.to_string(),
                    Some(semantic_vocabulary::IntegerWidth::Bits(bits)) => format!("{sign}{bits}"),
                    Some(semantic_vocabulary::IntegerWidth::Parameter(_)) => {
                        format!("{sign}<width parameter>")
                    }
                },
            }
        }
    }
}
