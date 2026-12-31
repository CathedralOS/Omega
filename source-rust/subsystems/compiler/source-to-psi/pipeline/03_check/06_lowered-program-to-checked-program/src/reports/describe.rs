// Formats human-readable rejection statements, unreachable-branch premises, and order counterexamples from obligation kinds and elaboration name tables.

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

// State only what we failed to prove, never inferring falsehood from a failed
// proof search (`wiki/spec/build/compiler_request.md`, "Outcomes"). When
// `elaboration.names` is absent (bodies lowered without source name tables),
// fall back to lowered identities.
/// Describes one unproved check in `machine` at `site`.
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
        ObligationKind::ExecutableMembership { .. } => String::from(
            "this executable membership test requires retained authorized provenance on the tested value",
        ),
        ObligationKind::IrrefutableCase { .. } => String::from(
            "a case `let` pattern requires live facts that prove the subject holds that case",
        ),
        ObligationKind::IntegerWidthPositive { parameter } => {
            let binder = tables
                .values
                .get(parameter)
                .and_then(|row| match row.origin {
                    terminal_check_tables::values::ValueOrigin::MachineParameter { position } => {
                        names.and_then(|names| names.formal_name(usize::try_from(position).ok()?))
                    }
                    terminal_check_tables::values::ValueOrigin::MachineResult
                    | terminal_check_tables::values::ValueOrigin::BlockParameter { .. }
                    | terminal_check_tables::values::ValueOrigin::Operation(_)
                    | terminal_check_tables::values::ValueOrigin::StorageContent { .. }
                    | terminal_check_tables::values::ValueOrigin::StorageCase { .. } => None,
                });
            match binder {
                Some(binder) => format!("cannot prove integer width `{binder}` is positive"),
                None => String::from("cannot prove integer width is positive"),
            }
        }
        ObligationKind::RecordIndexCompatibility { .. } => {
            String::from("cannot prove same-family record indices are equal")
        }
        ObligationKind::AssemblyInstructionContract { check, .. } => {
            use terminal_check_tables::obligations::AssemblyInstructionCheck as Check;
            String::from(match check {
                Check::Cr3RootAddress => {
                    "cannot prove mov cr3 operand is a 4 KiB page-aligned canonical physical page-table root address"
                }
                Check::IretCanonicalRip => {
                    "cannot prove iretq return RIP is a canonical x86-64 address"
                }
                Check::IretCanonicalRsp => {
                    "cannot prove iretq return RSP is a canonical x86-64 address"
                }
                Check::IretSelectors => {
                    "cannot prove iretq CS and SS are valid Ring-0 or Ring-3 GDT segment selectors matching the return privilege level"
                }
                Check::TrapSafeRflags => {
                    "cannot prove trap-exit RFLAGS satisfies the safe flag mask (bit 1 set, no IOPL, NT, VM, TF, or reserved bits)"
                }
                Check::SysretCanonicalUserRip => {
                    "cannot prove sysret user RIP (RCX) is a canonical lower-half user address"
                }
                Check::SysretCanonicalUserRsp => {
                    "cannot prove sysret user RSP is a canonical lower-half user address"
                }
                Check::SysretStarConfiguration => {
                    "cannot prove IA32_STAR (MSR 0xC0000081) holds a valid privilege-transition selector configuration before sysret"
                }
                Check::SysretLstarConfiguration => {
                    "cannot prove IA32_LSTAR (MSR 0xC0000082) holds a non-zero canonical entry address before sysret"
                }
                Check::MsrSealedEntryIndex => {
                    "cannot prove wrmsr with a sealed entry-stub identity targets IA32_LSTAR (MSR 0xC0000082)"
                }
                Check::FxStateBufferAlignment => {
                    "cannot prove fxsave64/fxrstor64 512-byte buffer is at least 16-byte aligned"
                }
            })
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
            // Compiler-inserted cleanup calls have no source arguments, so do not
            // borrow arguments from an authored call at the same span.
            if tables
                .invocations
                .get(invocation)
                .is_some_and(|row| matches!(row.site, InvocationSite::Cleanup { .. }))
            {
                return automatic_cleanup(names, callee_names, clause);
            }
            let text = callee_names.and_then(|callee_names| {
                let clause = callee_names.requires.get(usize::try_from(clause).ok()?)?;
                let arguments = site
                    .span()
                    .and_then(|span| names.and_then(|names| names.arguments(span)));
                let over_actuals = clause.render(&|position| {
                    arguments
                        .as_deref()
                        .and_then(|arguments| arguments.get(position).copied())
                        .or_else(|| callee_names.formals.get(position).map(Box::as_ref))
                        .unwrap_or("?")
                        .to_owned()
                });
                // A single authored conjunction may own several canonical obligations.
                let split = clause.source.is_some()
                    && callee_names
                        .requires
                        .iter()
                        .filter(|other| other.source == clause.source)
                        .nth(1)
                        .is_some();
                Some((over_actuals, callee_names.authored(clause), split))
            });
            match (names, callee_names, text) {
                // Show both the substituted check and the authored requirement.
                (Some(names), Some(callee_names), Some((text, _, _)))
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
                (Some(names), Some(callee_names), Some((text, fact, split))) => {
                    let mut statement = format!(
                        "cannot prove requires contract for call {} from {}: {text} (needs fact \
                         `{fact}` here; establish it before the call via a prior contract \
                         guarantee, domain membership, or guard)",
                        callee_names.machine, names.machine
                    );
                    if !names.state.is_empty() {
                        statement.push_str(" in state `");
                        statement.push_str(&names.state);
                        statement.push('`');
                    }
                    // Several proof obligations can refer to the same authored conjunction.
                    if split {
                        statement.push_str(&format!(" (obligation {})", u64::from(clause) + 1));
                    }
                    statement
                }
                (Some(caller), Some(callee), None)
                    if !caller.machine.is_empty()
                        && !callee.machine.is_empty()
                        && site.span().is_some() =>
                {
                    format!(
                        "cannot prove requires contract for call {} from {}: clause {}",
                        callee.machine,
                        caller.machine,
                        u64::from(clause) + 1
                    )
                }
                _ => {
                    // Boundary requirements have no machine names table; use the
                    // caller's call-site record instead.
                    let boundary = tables
                        .invocations
                        .get(invocation)
                        .filter(|row| {
                            matches!(
                                row.callee,
                                Callee::Declared(
                                    semantic_vocabulary::TargetMachineCallable::Boundary(_)
                                )
                            )
                        })
                        .and_then(|_| names?.callee(site.span()?));
                    // Render the boundary requirement's clauses over the call's arguments.
                    let stated = boundary.and_then(|_| {
                        let span = site.span()?;
                        let names = names?;
                        let (formals, requires) = names.callee_requires(span)?;
                        let text = requires.get(usize::try_from(clause).ok()?)?;
                        let arguments = names.arguments(span);
                        let over_actuals = text.render(&|position| {
                            arguments
                                .as_deref()
                                .and_then(|arguments| arguments.get(position).copied())
                                .or_else(|| formals.get(position).map(Box::as_ref))
                                .unwrap_or("?")
                                .to_owned()
                        });
                        let authored = text
                            .render_str(|position| formals.get(position).map_or("?", Box::as_ref));
                        Some((over_actuals, authored))
                    });
                    match (boundary, stated) {
                        (Some(callee), Some((text, fact))) => format!(
                            "cannot prove requires clause {} of the called machine `{callee}`: \
                             {text} (needs fact `{fact}` here; establish it before the call via \
                             a prior contract guarantee, domain membership, or guard)",
                            u64::from(clause) + 1
                        ),
                        (Some(callee), None) => format!(
                            "cannot prove requires clause {} of the called machine `{callee}`",
                            u64::from(clause) + 1
                        ),
                        (None, _) => {
                            let authored = tables.invocations.get(invocation).and_then(|row| {
                                let Callee::Selected { callable } = row.callee else {
                                    return None;
                                };
                                let ScalarType::Callable(contract) =
                                    tables.values.get(callable)?.scalar_type
                                else {
                                    return None;
                                };
                                *elaboration
                                    .callable_requires_origins
                                    .get(contract)?
                                    .get(clause as usize)?
                            });
                            format!(
                                "cannot prove requires clause {} of the called machine",
                                authored.unwrap_or(clause as usize) + 1
                            )
                        }
                    }
                }
            }
        }
        ObligationKind::NormalGuarantee { clause, .. }
        | ObligationKind::PublishedGuarantee { clause } => {
            let Some(names) = names.filter(|names| !names.machine.is_empty()) else {
                return format!("cannot prove ensures clause {}", u64::from(clause) + 1);
            };
            let condition = usize::try_from(clause)
                .ok()
                .and_then(|index| names.ensures.get(index))
                .map(|text| names.authored(text))
                .unwrap_or_else(|| format!("clause {}", u64::from(clause) + 1));
            match names.exit_statement(site) {
                Some(statement) => format!(
                    "cannot prove ensures contract for exit from {} at statement {statement}: {condition}",
                    names.machine
                ),
                None => format!(
                    "cannot prove ensures contract for exit from {}: {condition}",
                    names.machine
                ),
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
        ObligationKind::DataDomain { operation, clause } => {
            let authored = elaboration.data_requires_origins.iter().find_map(
                |&(machine_id, op_id, canonical_clause, authored_clause)| {
                    (machine_id == machine && op_id == operation && canonical_clause == clause)
                        .then_some(authored_clause)
                },
            );
            format!(
                "cannot prove requires clause {} of a data type in {}",
                u64::from(authored.unwrap_or(clause)) + 1,
                owner(names, site)
            )
        }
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
        // Report what could not be proved, not that the loop diverges: failing
        // to prove descent is not a proof of non-termination.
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
            "cannot prove termination on every cycle in {} using its `terminates by` measure",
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

/// Describes an authored predicate an edge must establish (casts, guards, and
/// ranking checks share this invariant check).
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
        EstablishedCondition::AtomicResident(stated) => {
            return Some(format!(
                "cannot prove this atomic update keeps the cell's resident in its domains for \
                 every value the cell can hold in {}: {stated} (a read-modify-write knows only \
                 the resident's domains of the prior value; use a checked `compare_exchange` \
                 loop when the update can leave them)",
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

/// Describes an unproved `requires` clause on an automatic `dropped by` cleanup
/// call (`wiki/spec/terminal-psi/ownership.md`, "Nominal cleanup"), phrased over
/// the cleanup machine's own parameter.
fn automatic_cleanup(
    names: Option<&MachineNames>,
    hook: Option<&MachineNames>,
    clause: u32,
) -> String {
    let authored = hook.and_then(|hook| {
        let text = hook.requires.get(usize::try_from(clause).ok()?)?;
        Some((hook, hook.authored(text)))
    });
    match (names, authored) {
        (Some(names), Some((hook, fact))) => format!(
            "cannot prove requires contract for call {} from {}: {fact} (automatic cleanup \
             calls {} where the value's lifetime ends; establish the fact before then via a \
             prior contract guarantee, domain membership, or guard) in state `{}`",
            hook.machine, names.machine, hook.machine, names.state
        ),
        _ => format!(
            "cannot prove requires clause {} of the automatic cleanup machine",
            u64::from(clause) + 1
        ),
    }
}

/// Describes an unproved loop-head `requires` check on a recursive or terminal
/// call (`wiki/spec/language/state_contracts.md`). Returns `None` for joins or
/// the entry jump.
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
                    .copied()
                    .or_else(|| callee.formals.get(position).map(Box::as_ref))
                    .unwrap_or("?")
                    .to_owned()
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

/// Describes an uncovered crash route (either from a call or a `crash`
/// statement) using the original source site.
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
    // Match operation calls and block-ending no-normal or boundary calls.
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
    // Machine callees have their own names table; boundary callees use the caller's.
    let callee = call.and_then(|(_, row)| match row.callee {
        Callee::Declared(semantic_vocabulary::TargetMachineCallable::Machine(callee)) => {
            elaboration
                .names
                .get(callee)
                .map(|callee| callee.machine.as_ref())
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

/// Finds the indexed array or view behind a failed bounds check, plus the
/// constant index when known (for messages like `values[8]` into `[i32; 8]`).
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
            StructuralTypeShape::Opaque
            | StructuralTypeShape::BorrowingOpaque { .. }
            | StructuralTypeShape::Reference { .. }
            | StructuralTypeShape::PrimitiveScalar(_)
            | StructuralTypeShape::ByteSequence(_)
            | StructuralTypeShape::Record { .. }
            | StructuralTypeShape::Sum { .. }
            | StructuralTypeShape::Mixed { .. }
            | StructuralTypeShape::TargetSum { .. }
            | StructuralTypeShape::AtomicCell(_)
            | StructuralTypeShape::TypeParameter => None,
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

// A signed index must first fit the unsigned projection index. If this
// conversion fails, the subsequent upper-bound obligation alone cannot
// explain the rejected access. Follow the cast result to its exact use.
fn cast_index_extent(
    module: &TerminalModule,
    machine: MachineId,
    operation: &terminal_psi::Operation,
) -> Option<u64> {
    let value = operation.result.scalar_ref()?.id;
    let lowered = module.machine(machine)?;
    let sites = lowered
        .operations()
        .map(|consumer| ExecutionSite::Operation(consumer.id))
        .chain(
            lowered
                .blocks
                .iter()
                .map(|block| ExecutionSite::Block(block.id)),
        );
    for site in sites {
        let projections = match site {
            ExecutionSite::Operation(id) => lowered.operation(id)?.kind.structural_projections(),
            ExecutionSite::Block(id) => lowered.block(&id)?.terminator.storage_uses(),
        };
        for projection in projections {
            for segment in projection.path {
                if let Some((index, obligation)) = segment.runtime_index()
                    && index == value
                    && let Some(IndexedExtent::Fixed { extent, .. }) =
                        indexed_extent(module, machine, site, obligation)
                {
                    return Some(extent);
                }
            }
        }
    }
    None
}

/// A folded layout query, like any other closed operand, can fail before
/// target installation. Evaluate only the operands at their declared width.
/// The refused result needs mathematical precision to show the overflow.
fn closed_range_failure(
    machine: &terminal_psi::TerminalMachine,
    operation: &terminal_psi::Operation,
) -> Option<String> {
    let result_type = operation.result.scalar_ref()?.scalar_type;
    let ScalarType::Integer(integer) = result_type else {
        return None;
    };
    let minimum = integer.minimum_big()?;
    let maximum = integer.maximum_big()?;
    let index = terminal_semantics::MachineScalarIndex::new(machine);
    let operand = |value| {
        let (value_type, literal) = index.constant_value(value)?;
        (value_type == result_type)
            .then(|| semantic_vocabulary::IntegerType::big_from_compact(literal))
    };
    let result = match operation.kind {
        OperationKind::ExactIntegerAdd { left, right, .. } => operand(left)?.add(&operand(right)?),
        OperationKind::ExactIntegerSubtract { left, right, .. } => {
            operand(left)?.sub(&operand(right)?)
        }
        OperationKind::ExactIntegerMultiply { left, right, .. } => {
            operand(left)?.mul(&operand(right)?)
        }
        OperationKind::CpuSupports { .. }
        | OperationKind::ActivateTaskRegister { .. }
        | OperationKind::PackedIntegerUnary { .. }
        | OperationKind::PackedIntegerBinary { .. }
        | OperationKind::PackedIntegerTernary { .. }
        | OperationKind::PackedFloatUnary { .. }
        | OperationKind::PackedFloatBinary { .. }
        | OperationKind::PackedFloatTernary { .. }
        | OperationKind::ReadTaskRegister { .. }
        | OperationKind::ReloadSegmentDescriptors { .. }
        | OperationKind::ReadSegmentSelector { .. }
        | OperationKind::ReadScalarApplication { .. }
        | OperationKind::EstablishNativeCodeLayout { .. }
        | OperationKind::MachineAddress { .. }
        | OperationKind::BorrowAt { .. }
        | OperationKind::UpgradeMutability { .. }
        | OperationKind::StorageAddress { .. }
        | OperationKind::StorageAlignment { .. }
        | OperationKind::FixedArrayLength { .. }
        | OperationKind::GlobalDescriptorTable { .. }
        | OperationKind::FxState { .. }
        | OperationKind::EstablishAccessReference { .. }
        | OperationKind::EstablishReference { .. }
        | OperationKind::ReleaseReference { .. }
        | OperationKind::EstablishScalarArray { .. }
        | OperationKind::EstablishActivationClaim { .. }
        | OperationKind::ReleaseActivationClaim { .. }
        | OperationKind::SplitActivationClaim { .. }
        | OperationKind::MergeActivationClaim { .. }
        | OperationKind::EstablishStructuralArray { .. }
        | OperationKind::EstablishZeroedStructural { .. }
        | OperationKind::EstablishStructuralLocal { .. }
        | OperationKind::EstablishPrimitiveLocal { .. }
        | OperationKind::PrimitiveScalarRead { .. }
        | OperationKind::StructuralByteSequenceFieldLength { .. }
        | OperationKind::StructuralByteSequenceFieldByteStore { .. }
        | OperationKind::WriteOnlyPrimitiveStore { .. }
        | OperationKind::ByteSequenceStore { .. }
        | OperationKind::StructuralByteSequenceFieldStore { .. }
        | OperationKind::StructuralByteViewFieldStore { .. }
        | OperationKind::StructuralByteSequenceFieldRead { .. }
        | OperationKind::StructuralScalarFieldStore { .. }
        | OperationKind::MoveStructuralField { .. }
        | OperationKind::StoreStructuralField { .. }
        | OperationKind::EstablishScalarCase { .. }
        | OperationKind::EstablishStructuralCase { .. }
        | OperationKind::StructuralCaseMembership { .. }
        | OperationKind::MoveStructuralValue { .. }
        | OperationKind::DecomposeStructuralValue { .. }
        | OperationKind::TransformContent { .. }
        | OperationKind::StructuralLeafCopy { .. }
        | OperationKind::StructuralCaseLeafCopy { .. }
        | OperationKind::EstablishByteSequenceConcatenation { .. }
        | OperationKind::EstablishByteSequenceLiteral { .. }
        | OperationKind::ByteSequenceLength { .. }
        | OperationKind::ByteSequenceRead { .. }
        | OperationKind::ByteSequenceWrite { .. }
        | OperationKind::ByteSequenceSubslice { .. }
        | OperationKind::ByteSequencePredicate { .. }
        | OperationKind::ByteSequenceEqual { .. }
        | OperationKind::EstablishElementView { .. }
        | OperationKind::EstablishMutableElementView { .. }
        | OperationKind::ElementViewLength { .. }
        | OperationKind::ElementViewRead { .. }
        | OperationKind::ElementViewSubslice { .. }
        | OperationKind::ElementViewFixedArray { .. }
        | OperationKind::ElementViewWrite { .. }
        | OperationKind::EstablishTrivialAffineLocal { .. }
        | OperationKind::EstablishRecord { .. }
        | OperationKind::SelectMachine { .. }
        | OperationKind::CallMachine { .. }
        | OperationKind::Call { .. }
        | OperationKind::CallUnit { .. }
        | OperationKind::CallStructuralScalar { .. }
        | OperationKind::CallStructural { .. }
        | OperationKind::CallStructuralWithScalarArguments { .. }
        | OperationKind::BoundaryCall { .. }
        | OperationKind::PortWrite { .. }
        | OperationKind::RegisterAccess { .. }
        | OperationKind::IntegerConstant { .. }
        | OperationKind::BooleanConstant { .. }
        | OperationKind::IeeeFloatConstant { .. }
        | OperationKind::FloatResultPolicy { .. }
        | OperationKind::IeeeFloatCompare { .. }
        | OperationKind::ScalarRepresentationView { .. }
        | OperationKind::NearestIeeeFloatFusedMultiplyAdd { .. }
        | OperationKind::ScalarStructuralField { .. }
        | OperationKind::BooleanNot { .. }
        | OperationKind::BooleanEqual { .. }
        | OperationKind::IntegerEqual { .. }
        | OperationKind::IntegerLessThan { .. }
        | OperationKind::IntegerLessOrEqual { .. }
        | OperationKind::IntegerBitwiseNot { .. }
        | OperationKind::IntegerBitOp { .. }
        | OperationKind::IntegerWiden { .. }
        | OperationKind::IntegerExactCast { .. }
        | OperationKind::IntegerBitwiseAnd { .. }
        | OperationKind::IntegerBitwiseOr { .. }
        | OperationKind::IntegerBitwiseXor { .. }
        | OperationKind::WrappingIntegerShiftLeft { .. }
        | OperationKind::WrappingIntegerShiftRight { .. }
        | OperationKind::ExactIntegerShiftLeft { .. }
        | OperationKind::ExactIntegerShiftRight { .. }
        | OperationKind::ExactIntegerDivide { .. }
        | OperationKind::ExactIntegerRemainder { .. }
        | OperationKind::WrappingIntegerDivide { .. }
        | OperationKind::WrappingIntegerRemainder { .. }
        | OperationKind::SaturatingIntegerDivide { .. }
        | OperationKind::SaturatingIntegerRemainder { .. }
        | OperationKind::WrappingIntegerAdd { .. }
        | OperationKind::SaturatingIntegerAdd { .. }
        | OperationKind::WrappingIntegerSubtract { .. }
        | OperationKind::SaturatingIntegerSubtract { .. }
        | OperationKind::WrappingIntegerMultiply { .. }
        | OperationKind::SaturatingIntegerMultiply { .. }
        | OperationKind::TrappingInteger { .. }
        | OperationKind::AtomicAccess { .. }
        | OperationKind::ScalarSelect { .. }
        | OperationKind::ScalarClassify { .. }
        | OperationKind::ScalarDeclassify { .. }
        | OperationKind::ReclassifyStorage { .. }
        | OperationKind::AtomicFence { .. } => return None,
    };
    (result < minimum || result > maximum).then(|| {
        let bounds = format!(
            "scalar range condition: bounds [{result}, {result}] lie outside [{minimum}, {maximum}]"
        );
        let literal = |value| {
            let mut definitions = index.definitions(value);
            definitions.next().is_some_and(|producer| matches!(producer.kind, OperationKind::IntegerConstant { .. }))
                && definitions.next().is_none()
        };
        match operation.kind {
            OperationKind::ExactIntegerAdd { left, right, .. }
            | OperationKind::ExactIntegerSubtract { left, right, .. }
            | OperationKind::ExactIntegerMultiply { left, right, .. }
                if literal(left) && literal(right) => {
                    let carrier = primitive(result_type);
                    format!("{bounds}. this anonymous calculation has the exact value {result}, which does not fit in `{carrier}`")
                }
            OperationKind::CpuSupports { .. } | OperationKind::ActivateTaskRegister { .. } | OperationKind::PackedIntegerUnary { .. } | OperationKind::PackedIntegerBinary { .. } | OperationKind::PackedIntegerTernary { .. } | OperationKind::PackedFloatUnary { .. } | OperationKind::PackedFloatBinary { .. } | OperationKind::PackedFloatTernary { .. } | OperationKind::ReadTaskRegister { .. } | OperationKind::ReloadSegmentDescriptors { .. } | OperationKind::ReadSegmentSelector { .. } | OperationKind::ReadScalarApplication { .. } | OperationKind::EstablishNativeCodeLayout { .. } | OperationKind::MachineAddress { .. } | OperationKind::BorrowAt { .. } | OperationKind::UpgradeMutability { .. } | OperationKind::StorageAddress { .. } | OperationKind::StorageAlignment { .. } | OperationKind::FixedArrayLength { .. } | OperationKind::GlobalDescriptorTable { .. } | OperationKind::FxState { .. } | OperationKind::EstablishAccessReference { .. } | OperationKind::EstablishReference { .. } | OperationKind::ReleaseReference { .. } | OperationKind::EstablishScalarArray { .. } | OperationKind::EstablishActivationClaim { .. } | OperationKind::ReleaseActivationClaim { .. } | OperationKind::SplitActivationClaim { .. } | OperationKind::MergeActivationClaim { .. } | OperationKind::EstablishStructuralArray { .. } | OperationKind::EstablishZeroedStructural { .. } | OperationKind::EstablishStructuralLocal { .. } | OperationKind::EstablishPrimitiveLocal { .. } | OperationKind::PrimitiveScalarRead { .. } | OperationKind::StructuralByteSequenceFieldLength { .. } | OperationKind::StructuralByteSequenceFieldByteStore { .. } | OperationKind::WriteOnlyPrimitiveStore { .. } | OperationKind::ByteSequenceStore { .. } | OperationKind::StructuralByteSequenceFieldStore { .. } | OperationKind::StructuralByteViewFieldStore { .. } | OperationKind::StructuralByteSequenceFieldRead { .. } | OperationKind::StructuralScalarFieldStore { .. } | OperationKind::MoveStructuralField { .. } | OperationKind::StoreStructuralField { .. } | OperationKind::EstablishScalarCase { .. } | OperationKind::EstablishStructuralCase { .. } | OperationKind::StructuralCaseMembership { .. } | OperationKind::MoveStructuralValue { .. } | OperationKind::DecomposeStructuralValue { .. } | OperationKind::TransformContent { .. } | OperationKind::StructuralLeafCopy { .. } | OperationKind::StructuralCaseLeafCopy { .. } | OperationKind::EstablishByteSequenceConcatenation { .. } | OperationKind::EstablishByteSequenceLiteral { .. } | OperationKind::ByteSequenceLength { .. } | OperationKind::ByteSequenceRead { .. } | OperationKind::ByteSequenceWrite { .. } | OperationKind::ByteSequenceSubslice { .. } | OperationKind::ByteSequencePredicate { .. } | OperationKind::ByteSequenceEqual { .. } | OperationKind::EstablishElementView { .. } | OperationKind::EstablishMutableElementView { .. } | OperationKind::ElementViewLength { .. } | OperationKind::ElementViewRead { .. } | OperationKind::ElementViewSubslice { .. } | OperationKind::ElementViewFixedArray { .. } | OperationKind::ElementViewWrite { .. } | OperationKind::EstablishTrivialAffineLocal { .. } | OperationKind::EstablishRecord { .. } | OperationKind::SelectMachine { .. } | OperationKind::CallMachine { .. } | OperationKind::Call { .. } | OperationKind::CallUnit { .. } | OperationKind::CallStructuralScalar { .. } | OperationKind::CallStructural { .. } | OperationKind::CallStructuralWithScalarArguments { .. } | OperationKind::BoundaryCall { .. } | OperationKind::PortWrite { .. } | OperationKind::RegisterAccess { .. } | OperationKind::IntegerConstant { .. } | OperationKind::BooleanConstant { .. } | OperationKind::IeeeFloatConstant { .. } | OperationKind::FloatResultPolicy { .. } | OperationKind::IeeeFloatCompare { .. } | OperationKind::ScalarRepresentationView { .. } | OperationKind::NearestIeeeFloatFusedMultiplyAdd { .. } | OperationKind::ScalarStructuralField { .. } | OperationKind::BooleanNot { .. } | OperationKind::BooleanEqual { .. } | OperationKind::IntegerEqual { .. } | OperationKind::IntegerLessThan { .. } | OperationKind::IntegerLessOrEqual { .. } | OperationKind::IntegerBitwiseNot { .. } | OperationKind::IntegerBitOp { .. } | OperationKind::IntegerWiden { .. } | OperationKind::IntegerExactCast { .. } | OperationKind::IntegerBitwiseAnd { .. } | OperationKind::IntegerBitwiseOr { .. } | OperationKind::IntegerBitwiseXor { .. } | OperationKind::WrappingIntegerShiftLeft { .. } | OperationKind::WrappingIntegerShiftRight { .. } | OperationKind::ExactIntegerShiftLeft { .. } | OperationKind::ExactIntegerShiftRight { .. } | OperationKind::ExactIntegerAdd { .. } | OperationKind::ExactIntegerSubtract { .. } | OperationKind::ExactIntegerMultiply { .. } | OperationKind::ExactIntegerDivide { .. } | OperationKind::ExactIntegerRemainder { .. } | OperationKind::WrappingIntegerDivide { .. } | OperationKind::WrappingIntegerRemainder { .. } | OperationKind::SaturatingIntegerDivide { .. } | OperationKind::SaturatingIntegerRemainder { .. } | OperationKind::WrappingIntegerAdd { .. } | OperationKind::SaturatingIntegerAdd { .. } | OperationKind::WrappingIntegerSubtract { .. } | OperationKind::SaturatingIntegerSubtract { .. } | OperationKind::WrappingIntegerMultiply { .. } | OperationKind::SaturatingIntegerMultiply { .. } | OperationKind::TrappingInteger { .. } | OperationKind::ScalarSelect { .. } | OperationKind::ScalarClassify { .. } | OperationKind::ScalarDeclassify { .. } | OperationKind::ReclassifyStorage { .. } | OperationKind::AtomicAccess { .. } | OperationKind::AtomicFence { .. } => bounds,
        }
    })
}

/// Describes an unproved safety condition on a partial operation (overflow,
/// shift count, division/remainder, or exact cast), naming its result type.
fn operation_safety(
    elaboration: &Elaboration,
    machine: MachineId,
    names: Option<&MachineNames>,
    operation: OperationId,
    obligation: ObligationId,
    site: SourceOrigin,
) -> String {
    let owner = owner(names, site);
    let Some(lowered) = elaboration.module.machine(machine) else {
        return format!("cannot prove operation safety in {owner}");
    };
    let Some(found) = lowered.operation(operation) else {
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
        | OperationKind::ExactIntegerMultiply { .. } => {
            let mut message = format!(
                "exact arithmetic in {owner} may overflow `{carrier}`: the operands are not provably \
                 in range (decision 17 -- exact arithmetic is a proof obligation)"
            );
            if let Some(detail) = closed_range_failure(lowered, found) {
                message.push_str(": ");
                message.push_str(&detail);
            }
            message
        }
        // Left-shift checks both count < width and shifted value fit; name both.
        OperationKind::ExactIntegerShiftLeft { .. } => format!(
            "exact arithmetic in {owner} may overflow `{carrier}`: the shift count is not \
             provably below the operand width or the shifted value is not provably in range"
        ),
        OperationKind::ExactIntegerShiftRight { .. } => {
            format!(
                "shift count in {owner} is not provably below the operand width for `{carrier}`"
            )
        }
        // Only the operand's value ID is stored here, not its type.
        OperationKind::IntegerExactCast { .. }
            if let Some(extent) = cast_index_extent(&elaboration.module, machine, found) =>
        {
            format!(
                "Exact integer cast in {owner}: cannot prove index is within length {extent}. The index must be representable as `{carrier}`"
            )
        }
        OperationKind::IntegerExactCast { .. } => format!(
            "Exact integer cast in {owner} to `{carrier}` is not provably representable; \
             constrain the source with a range or dominating guard, or use a named Wrapping, \
             Saturating, or Trapping conversion"
        ),
        OperationKind::ExactIntegerDivide { .. } => partial("division"),
        OperationKind::ExactIntegerRemainder { .. } => partial("remainder"),
        OperationKind::CpuSupports { .. }
        | OperationKind::ActivateTaskRegister { .. }
        | OperationKind::PackedIntegerUnary { .. }
        | OperationKind::PackedIntegerBinary { .. }
        | OperationKind::PackedIntegerTernary { .. }
        | OperationKind::PackedFloatUnary { .. }
        | OperationKind::PackedFloatBinary { .. }
        | OperationKind::PackedFloatTernary { .. }
        | OperationKind::ReadTaskRegister { .. }
        | OperationKind::ReloadSegmentDescriptors { .. }
        | OperationKind::ReadSegmentSelector { .. }
        | OperationKind::ReadScalarApplication { .. }
        | OperationKind::EstablishNativeCodeLayout { .. }
        | OperationKind::MachineAddress { .. }
        | OperationKind::BorrowAt { .. }
        | OperationKind::UpgradeMutability { .. }
        | OperationKind::StorageAddress { .. }
        | OperationKind::StorageAlignment { .. }
        | OperationKind::FixedArrayLength { .. }
        | OperationKind::GlobalDescriptorTable { .. }
        | OperationKind::FxState { .. }
        | OperationKind::EstablishAccessReference { .. }
        | OperationKind::EstablishReference { .. }
        | OperationKind::ReleaseReference { .. }
        | OperationKind::EstablishScalarArray { .. }
        | OperationKind::EstablishActivationClaim { .. }
        | OperationKind::ReleaseActivationClaim { .. }
        | OperationKind::SplitActivationClaim { .. }
        | OperationKind::MergeActivationClaim { .. }
        | OperationKind::EstablishStructuralArray { .. }
        | OperationKind::EstablishZeroedStructural { .. }
        | OperationKind::EstablishStructuralLocal { .. }
        | OperationKind::EstablishPrimitiveLocal { .. }
        | OperationKind::PrimitiveScalarRead { .. }
        | OperationKind::StructuralByteSequenceFieldLength { .. }
        | OperationKind::StructuralByteSequenceFieldByteStore { .. }
        | OperationKind::WriteOnlyPrimitiveStore { .. }
        | OperationKind::ByteSequenceStore { .. }
        | OperationKind::StructuralByteSequenceFieldStore { .. }
        | OperationKind::StructuralByteViewFieldStore { .. }
        | OperationKind::StructuralByteSequenceFieldRead { .. }
        | OperationKind::StructuralScalarFieldStore { .. }
        | OperationKind::MoveStructuralField { .. }
        | OperationKind::StoreStructuralField { .. }
        | OperationKind::EstablishScalarCase { .. }
        | OperationKind::EstablishStructuralCase { .. }
        | OperationKind::StructuralCaseMembership { .. }
        | OperationKind::MoveStructuralValue { .. }
        | OperationKind::DecomposeStructuralValue { .. }
        | OperationKind::TransformContent { .. }
        | OperationKind::StructuralLeafCopy { .. }
        | OperationKind::StructuralCaseLeafCopy { .. }
        | OperationKind::EstablishByteSequenceConcatenation { .. }
        | OperationKind::EstablishByteSequenceLiteral { .. }
        | OperationKind::ByteSequenceLength { .. }
        | OperationKind::ByteSequenceRead { .. }
        | OperationKind::ByteSequenceWrite { .. }
        | OperationKind::ByteSequenceSubslice { .. }
        | OperationKind::ByteSequencePredicate { .. }
        | OperationKind::ByteSequenceEqual { .. }
        | OperationKind::EstablishElementView { .. }
        | OperationKind::EstablishMutableElementView { .. }
        | OperationKind::ElementViewLength { .. }
        | OperationKind::ElementViewRead { .. }
        | OperationKind::ElementViewSubslice { .. }
        | OperationKind::ElementViewFixedArray { .. }
        | OperationKind::ElementViewWrite { .. }
        | OperationKind::EstablishTrivialAffineLocal { .. }
        | OperationKind::EstablishRecord { .. }
        | OperationKind::SelectMachine { .. }
        | OperationKind::CallMachine { .. }
        | OperationKind::Call { .. }
        | OperationKind::CallUnit { .. }
        | OperationKind::CallStructuralScalar { .. }
        | OperationKind::CallStructural { .. }
        | OperationKind::CallStructuralWithScalarArguments { .. }
        | OperationKind::BoundaryCall { .. }
        | OperationKind::PortWrite { .. }
        | OperationKind::RegisterAccess { .. }
        | OperationKind::IntegerConstant { .. }
        | OperationKind::BooleanConstant { .. }
        | OperationKind::IeeeFloatConstant { .. }
        | OperationKind::FloatResultPolicy { .. }
        | OperationKind::IeeeFloatCompare { .. }
        | OperationKind::ScalarRepresentationView { .. }
        | OperationKind::NearestIeeeFloatFusedMultiplyAdd { .. }
        | OperationKind::ScalarStructuralField { .. }
        | OperationKind::BooleanNot { .. }
        | OperationKind::BooleanEqual { .. }
        | OperationKind::IntegerEqual { .. }
        | OperationKind::IntegerLessThan { .. }
        | OperationKind::IntegerLessOrEqual { .. }
        | OperationKind::IntegerBitwiseNot { .. }
        | OperationKind::IntegerBitOp { .. }
        | OperationKind::IntegerWiden { .. }
        | OperationKind::IntegerBitwiseAnd { .. }
        | OperationKind::IntegerBitwiseOr { .. }
        | OperationKind::IntegerBitwiseXor { .. }
        | OperationKind::WrappingIntegerShiftLeft { .. }
        | OperationKind::WrappingIntegerShiftRight { .. }
        | OperationKind::WrappingIntegerDivide { .. }
        | OperationKind::WrappingIntegerRemainder { .. }
        | OperationKind::SaturatingIntegerDivide { .. }
        | OperationKind::SaturatingIntegerRemainder { .. }
        | OperationKind::WrappingIntegerAdd { .. }
        | OperationKind::SaturatingIntegerAdd { .. }
        | OperationKind::WrappingIntegerSubtract { .. }
        | OperationKind::SaturatingIntegerSubtract { .. }
        | OperationKind::WrappingIntegerMultiply { .. }
        | OperationKind::SaturatingIntegerMultiply { .. }
        | OperationKind::TrappingInteger { .. }
        | OperationKind::AtomicAccess { .. }
        | OperationKind::ScalarSelect { .. }
        | OperationKind::ScalarClassify { .. }
        | OperationKind::ScalarDeclassify { .. }
        | OperationKind::ReclassifyStorage { .. }
        | OperationKind::AtomicFence { .. } => format!("cannot prove operation safety in {owner}"),
    }
}

/// Describes a live fact for unreachable-branch warnings (using the authored
/// requirement or guarantee text when available).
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
                Callee::Declared(_) | Callee::Selected { .. } => None,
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

/// Formats the location of a computed value using its machine, state, and
/// local or return-value binding (e.g. "machine `run` state `entry` local `quotient`").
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

/// Formats a projected field path for both storage values and logical reads.
fn counterexample_path(
    module: &TerminalModule,
    mut root_type: Option<semantic_vocabulary::StructuralTypeId>,
    mut name: String,
    steps: impl Iterator<Item = CounterexampleStep>,
) -> String {
    use semantic_vocabulary::CanonicalStructuralPathSegment as Path;
    use std::fmt::Write as _;

    let mut prefix = Vec::new();
    for step in steps {
        let path = match step {
            CounterexampleStep::Declared(path) => path,
            CounterexampleStep::Other(text) => {
                name.push_str(text);
                // Non-canonical steps stop declaration-based field lookup.
                root_type = None;
                continue;
            }
        };
        match path {
            Path::Field(id) => {
                let field = root_type.and_then(|root| {
                    terminal_semantics::observed_field_declaration(
                        module.types.structural_types.iter(),
                        root,
                        &prefix,
                        id,
                    )
                });
                if let Some(label) = field.and_then(|field| module.identities.text(field.identity))
                {
                    name.push('.');
                    name.push_str(label);
                } else {
                    let _ = write!(name, ".field_{}", id.get());
                }
            }
            Path::Case(id) => {
                let case = root_type
                    .and_then(|root| {
                        terminal_semantics::canonical_structural_path_tip(
                            module.types.structural_types.iter(),
                            root,
                            &prefix,
                        )
                    })
                    .and_then(|tip| tip.shape.cases().iter().find(|case| case.id == id));
                if let Some(label) = case.and_then(|case| module.identities.text(case.identity)) {
                    name.push_str("::");
                    name.push_str(label);
                } else {
                    let _ = write!(name, "::case_{}", id.get());
                }
            }
            Path::FixedIndex(index) => {
                let _ = write!(name, "[{index}]");
            }
            Path::Referent => {}
        }
        prefix.push(path);
    }
    name
}

enum CounterexampleStep {
    Declared(semantic_vocabulary::CanonicalStructuralPathSegment),
    Other(&'static str),
}

pub(crate) fn named_path(
    module: &TerminalModule,
    type_id: semantic_vocabulary::StructuralTypeId,
    root_name: &str,
    path: Vec<semantic_vocabulary::CanonicalStructuralPathSegment>,
) -> String {
    counterexample_path(
        module,
        Some(type_id),
        root_name.to_owned(),
        path.into_iter().map(CounterexampleStep::Declared),
    )
}

/// Formats an order counterexample using parameter and local names when available.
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
                terminal_check_tables::values::ValueOrigin::MachineResult
                | terminal_check_tables::values::ValueOrigin::BlockParameter { .. }
                | terminal_check_tables::values::ValueOrigin::Operation(_)
                | terminal_check_tables::values::ValueOrigin::StorageContent { .. }
                | terminal_check_tables::values::ValueOrigin::StorageCase { .. } => None,
            })
            .collect();
        let total = lowered.parameter_order.len() + lowered.contract.erased_scalar_formals.len();
        let mut runtime_positions =
            (0..total).filter(|position| !erased_positions.contains(position));
        let mut structural = lowered.structural_parameters.iter();
        for kind in &lowered.parameter_order {
            let position = runtime_positions.next()?;
            if matches!(kind, terminal_psi::BoundaryParameterKind::Structural) {
                let formal = structural.next()?;
                if formal.place == root {
                    return names.formal_name(position).map(str::to_owned);
                }
            }
        }
        None
    };
    // Use the failed call's argument text for nested expressions without locals.
    let call_arguments = match obligation {
        ObligationKind::CallRequirement { invocation, .. } => tables
            .invocations
            .get(invocation)
            .zip(site.span().and_then(|span| names?.arguments(span)))
            .filter(|(call, arguments)| call.actuals.len() == arguments.len()),
        ObligationKind::Claim { .. }
        | ObligationKind::Loan { .. }
        | ObligationKind::RestorationWindow { .. }
        | ObligationKind::DomainDebt { .. }
        | ObligationKind::EstablishmentDebt { .. }
        | ObligationKind::ExecutableMembership { .. }
        | ObligationKind::IrrefutableCase { .. }
        | ObligationKind::IntegerWidthPositive { .. }
        | ObligationKind::RecordIndexCompatibility { .. }
        | ObligationKind::TheoremRequirement { .. }
        | ObligationKind::CollectionRequirement { .. }
        | ObligationKind::OperationSafety { .. }
        | ObligationKind::AssemblyInstructionContract { .. }
        | ObligationKind::DataDomain { .. }
        | ObligationKind::ArrivalInvariant { .. }
        | ObligationKind::NormalGuarantee { .. }
        | ObligationKind::PublishedGuarantee { .. }
        | ObligationKind::CrashCoverage { .. }
        | ObligationKind::WellFoundedness { .. }
        | ObligationKind::RankComparison { .. } => None,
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
                                    .and_then(|position| names.formal_name(position))
                            }) {
                                return name.to_owned();
                            }
                        }
                        terminal_check_tables::values::ValueOrigin::MachineResult => {
                            return String::from("result");
                        }
                        terminal_check_tables::values::ValueOrigin::Operation(operation) => {
                            if let Some(Binder::Local(name)) = sources
                                .and_then(|sources| sources.operations.get(operation))
                                .and_then(|origin| origin.span())
                                .and_then(|span| names.and_then(|names| names.binder(span)))
                            {
                                return name.to_owned();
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
                                && let Some(name) = place_formal_name(root)
                            {
                                use CounterexampleStep::{Declared, Other};
                                use semantic_vocabulary::CanonicalStructuralPathSegment as Path;
                                use terminal_check_tables::bindings::Segment;
                                let steps =
                                    segments.into_iter().rev().map(|segment| match segment {
                                        Segment::Field(id) => Declared(Path::Field(id)),
                                        Segment::Case(id) => Declared(Path::Case(id)),
                                        Segment::FixedIndex(index) => {
                                            Declared(Path::FixedIndex(index))
                                        }
                                        Segment::Referent => Declared(Path::Referent),
                                        Segment::RuntimeIndex { .. } | Segment::AnyElement => {
                                            Other("[*]")
                                        }
                                        Segment::FixedRange { .. } => Other("[..]"),
                                        Segment::Extent => Other(".length"),
                                        Segment::RepresentationView { .. }
                                        | Segment::UnknownContents => Other(""),
                                    });
                                return counterexample_path(
                                    &elaboration.module,
                                    lowered.and_then(|body| body.structural_place_type(root)),
                                    name,
                                    steps,
                                );
                            }
                        }
                        terminal_check_tables::values::ValueOrigin::BlockParameter { .. }
                        | terminal_check_tables::values::ValueOrigin::StorageCase { .. } => {}
                    }
                }
                if let Some((call, arguments)) = &call_arguments
                    && let Some(position) = call.actuals.iter().position(|actual| {
                        *actual == terminal_check_tables::edges::Actual::Value(*id)
                    })
                {
                    return arguments[position].to_owned();
                }
                format!("v{}", id.get())
            }
            crate::prove::CounterexampleSubject::Read(
                semantic_vocabulary::ScalarTerm::StructuralRead { root, path, .. },
            ) => {
                use CounterexampleStep::{Declared, Other};
                use semantic_vocabulary::{
                    CanonicalStructuralPathSegment as Path, ScalarReadProjection as Read,
                };
                let name =
                    place_formal_name(*root).unwrap_or_else(|| format!("place_{}", root.get()));
                let steps = path.iter().map(|step| match step {
                    Read::Static(path) => Declared(*path),
                    Read::Referent => Declared(Path::Referent),
                    Read::Extent => Other(".length"),
                    Read::Alignment => Other(".alignment"),
                    Read::Index(_) => Other("[*]"),
                });
                counterexample_path(
                    &elaboration.module,
                    lowered.and_then(|body| body.structural_place_type(*root)),
                    name,
                    steps,
                )
            }
            crate::prove::CounterexampleSubject::Read(other) => format!("{other:?}"),
        }
    };
    // Deduplicate identical `(name, value)` pairs while keeping distinct values
    // that happen to share a source name.
    let mut seen: Vec<(String, _)> = Vec::with_capacity(counterexample.assignments.len());
    counterexample
        .assignments
        .iter()
        .filter_map(|(subject, value)| {
            let name = format_subject(subject);
            if seen.iter().any(|(existing_name, existing_value)| {
                existing_name == &name && existing_value == &value
            }) {
                return None;
            }
            let assignment = format!("{name} = {value}");
            seen.push((name, value));
            Some(assignment)
        })
        .collect::<Vec<_>>()
        .join(", ")
}

/// Formats a scalar type using Omega's source syntax.
fn primitive(scalar_type: ScalarType) -> String {
    match scalar_type {
        ScalarType::UnsizedBoolean => String::from("bool"),
        ScalarType::BooleanBits(width) => format!("bool{}", width.bits()),
        ScalarType::IeeeFloat(_) => String::from("float"),
        ScalarType::Callable(contract) => format!("machine contract {}", contract.get()),
        ScalarType::Integer(integer) => {
            let sign = match integer.sign() {
                IntegerSign::Signed => 'i',
                IntegerSign::Unsigned => 'u',
            };
            match integer.carrier() {
                // Omega spells pointer-sized addresses `address`, not `usize`/`isize`
                // (counts_and_addresses.md).
                IntegerCarrier::Address => String::from("address"),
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
