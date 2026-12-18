// Byte-site replay harness for the AEGraph selection audit.
//
// We consume the compiler's trace stream line by line and cross-check every
// emitted region, call contract, ABI operand, and (optionally) final Mach-O
// literal pool against independent inventories reconstructed from the same run:
// - `DAGSTAGE1` / `DAGFUNC1` bracket each compilation stage's input and output
//   instruction rosters and Psi operation IDs; `DAGARGS2` supplies the stage's
//   checked argument census.
// - `DAGPASS2` records each function visit's admission roster (`p` pure, `r`
//   reads flags, `c` clobbers flags, `d` reads+writes flags, `b`/`s`/`u`/`n`
//   excluded sites, `t` block terminator) plus its operand stream. In `visit`,
//   we merge consecutive admitted sites into maximal `Span`s, splitting on any
//   excluded site, terminator, or flag read/write conflict (`(read && writes)
//   || (write && reads)`).
// - `DAGBYTES5` (and legacy `DAGBYTES4`) supply the observed cost/rewrite
//   verdicts for each span. We pop the matching pending `bindings::Input`,
//   build `Premises` (including architecture flag unit and exact proof origins),
//   verify correspondence (or transfer / conditional entry-bound fallback), and
//   record the `Evidence` verdict.
// - `finish` checks that all stage/visit serials form a dense `0..N` sequence
//   without overlapping stages per architecture, partitions every non-surviving
//   input Psi operation into `Missing` buckets by its last visit, runs all
//   enabled sub-audits (`calls`, `retained`, `borrows`, `origins`, `image`,
//   `sealed`, `outputs`), and asserts 1:1 equality between sorted `expected`
//   and `observed` spans.
//
// Scope boundary: this module is an offline trace-replay and census verifier,
// not a compiler pass or a cryptographic authenticator of the compiler that
// emitted the trace. Legacy `DAGBYTES4` (without an origin roster) is still
// counted in `legacy_regions`, while retired `DAGBYTES1..3` and `DAGPASS1` are
// rejected outright.
//
// Why reconstruct `expected` spans from `DAGPASS2` before reading `DAGBYTES4/5`?
// Never infer the population of regions from the number of price observations:
// if a pass silently drops a region or skips a visit, the observation stream
// alone would still look self-consistent. Reconstructing spans up front lets
// `finish` catch missing, duplicated, or misidentified regions.
//
// Why does `audit` return `Result<Evidence, String>` instead of panicking?
// So aggregate verifiers can finish the full census and report every rejected
// cost problem rather than aborting on the first bad region (`read` wraps
// `audit` for callers that do want immediate panics).
mod bindings;
mod image;
mod origins;
mod outputs;
mod paired;
pub(super) use paired::InputPair;
mod retained;
mod sealed;
mod visits;

type Audit<'line> = (&'line str, &'line str, Result<Evidence, String>);

// Keep each occurrence's verdict separate from running totals; only a direct
// correspondence check (`Scalar` / `Packed`) yields exact-operation counts.
#[derive(Clone, Copy, Debug)]
pub(super) enum Evidence {
    Scalar([usize; 4]), // [input, retained, commuted, discharged] exact-op proof counts
    Packed([usize; 4]), // Same 4-tuple for vector/packed regions
    Transfer,           // Distinct-operand transfer verified without correspondence counts
    Conditional,        // Verified only under entry-parameter range bounds
    Unsupported,        // Region form outside the correspondence verifier's scope
}

impl Evidence {
    fn record(self, coverage: &mut Coverage) {
        match self {
            Self::Scalar(counts) | Self::Packed(counts) => {
                coverage.correspondence[0] += 1;
                coverage.packed += usize::from(matches!(self, Self::Packed(_)));
                for (total, count) in coverage.proof_tokens.iter_mut().zip(counts) {
                    *total += count;
                }
            }
            Self::Transfer => {
                coverage.transfers += 1;
                coverage.correspondence[0] += 1;
            }
            Self::Conditional | Self::Unsupported => {
                coverage.conditional += usize::from(matches!(self, Self::Conditional));
                coverage.correspondence[1] += 1;
            }
        }
    }
}

impl std::fmt::Display for Evidence {
    fn fmt(&self, output: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let (kind, [input, retained, commuted, _]) = match self {
            Self::Scalar(counts) => ("scalar", counts),
            Self::Packed(counts) => ("packed", counts),
            Self::Transfer => return output.write_str("transfer - - -"),
            Self::Conditional => return output.write_str("conditional - - -"),
            Self::Unsupported => return output.write_str("unsupported - - -"),
        };
        write!(output, "{kind} {input} {retained} {commuted}")
    }
}

#[derive(Default)]
pub(super) struct Coverage {
    calls: Option<visits::Visits>,   // Enabled via `require_call_rosters`
    outputs: Option<outputs::Audit>, // Enabled via `require_final_operands`
    origins: Option<origins::Audit>, // Enabled via `require_call_rosters`
    sealed: sealed::Audit,
    retained: Option<retained::Audit>, // Enabled via `require_retained_calls`
    source: retained::Source,          // Decoded `DAGPSI` module for entry/image/origin checks
    pub(super) audit_entries: bool,
    psi_supported: usize, // Conditional verdicts independently proved from Psi
    pub(super) require_entries: bool,
    pub(super) shift_catalog: Option<ShiftCatalog>,
    pending: Vec<bindings::Input>, // Unconsumed per-visit inventories awaiting `DAGBYTES*`
    pub(super) correspondence: [usize; 2], // [verified (scalar/packed/transfer), unverified (conditional/unsupported)]
    pub(super) proof_tokens: [usize; 4],   // Summed `[input, retained, commuted, discharged]`
    pub(super) legacy_regions: usize,      // Count of `DAGBYTES4` rows lacking origin rosters
    pub(super) indexed_transports: usize,
    pub(super) exact_inputs: usize,
    pub(super) conditional: usize,
    pub(super) transfers: usize,
    pub(super) packed: usize,
    serials: Vec<usize>, // All `DAGSTAGE1` + `DAGPASS2` serials; must equal `0..N`
    plans: Vec<Plan>,
    functions: Vec<Function>,
    passes: Vec<(usize, Visit)>, // `(target_index, visit)`
    expected: Vec<Span>,         // Reconstructed from `DAGPASS2` admission rosters
    observed: Vec<Span>,         // Recorded from `DAGBYTES4` / `DAGBYTES5` rows
    emptied: Vec<Span>,          // Observed spans rewritten to `0 empty/ empty`
    totals: [Totals; 2],         // Indexed by `TARGETS` (`X86_64`, `Aarch64`)
}

#[derive(Debug, Default, PartialEq, Eq)]
pub(super) struct FinalGaps {
    pub(super) changed_origins: usize,
    pub(super) missing_literals: usize,
}

#[derive(Default)]
pub(super) struct ShiftCatalog {
    pub(super) observed: usize,
    pub(super) examined: usize,
    pub(super) folded_zero: usize,
    pub(super) failed: usize,
}

#[derive(Default)]
struct Totals {
    input: usize,
    output: usize,
    visits: usize,
    admitted: usize,
    barriers: usize,
    settlements: usize,
    unavailable: usize,
    no_registers: usize,
    terminators: usize,
    unvisited_sites: usize,
    input_functions: usize,
    unvisited_functions: usize,
    revisited_functions: usize,
    input_operations: usize,
    admitted_operations: usize,
    surviving_operations: usize,
    missing: Missing,
}

// Partition non-surviving input operations by their last visit. An absent
// operation ID alone cannot tell whether a fact was lost, an instruction was
// folded into an empty rewrite, or a path was never visited.
#[derive(Default)]
struct Missing {
    unvisited: usize,      // Function had no `DAGPASS2` visit in this stage
    never_seen: usize,     // Visited, but no visit claimed this operation ID
    earlier_visit: usize,  // Claimed in an earlier visit, absent from the final visit
    final_excluded: usize, // Final visit claimed it only on excluded sites (`None` region)
    final_mixed: usize,    // Final visit claimed it on both excluded and admitted sites
    final_empty: usize,    // Every admitted claim in the final visit was rewritten to empty
    final_other: usize,    // Admitted in the final visit and not emptied, yet absent in output
}

struct Visit {
    argument_owner: Option<usize>, // Owning input stage serial for `DAGARGS2`
    serial: usize,
    machine: u64,
    // Sorted `(operation_id, expected_span_index)`. An operation can occur on
    // excluded sites (`None`) and in several regions; store indices into the
    // unsorted `expected` vec, never instruction IDs.
    claims: Vec<(u64, Option<usize>)>,
}

impl Visit {
    fn claims_for(&self, operation: u64) -> &[(u64, Option<usize>)] {
        let start = self.claims.partition_point(|&(id, _)| id < operation);
        let count = self.claims[start..].partition_point(|&(id, _)| id == operation);
        &self.claims[start..start + count]
    }
}

impl Missing {
    fn record(&mut self, operation: u64, visits: &[&Visit], expected: &[Span], emptied: &[Span]) {
        let Some((last, earlier)) = visits.split_last() else {
            self.unvisited += 1;
            return;
        };
        let claims = last.claims_for(operation);
        if claims.is_empty() {
            if earlier
                .iter()
                .any(|visit| !visit.claims_for(operation).is_empty())
            {
                self.earlier_visit += 1;
            } else {
                self.never_seen += 1;
            }
        } else if claims.iter().all(|(_, region)| region.is_none()) {
            self.final_excluded += 1;
        } else if claims.iter().any(|(_, region)| region.is_none()) {
            self.final_mixed += 1;
        } else if claims.iter().all(|&(_, region)| {
            region.is_some_and(|index| emptied.binary_search(&expected[index]).is_ok())
        }) {
            self.final_empty += 1;
        } else {
            self.final_other += 1;
        }
    }
}

struct Function {
    serial: usize,
    machine: u64,
    instructions: usize,
    operations: Vec<u64>,
}

impl Function {
    fn new(serial: usize, machine: u64) -> Self {
        Self {
            serial,
            machine,
            instructions: 0,
            operations: Vec::new(),
        }
    }

    fn deduplicate(&mut self) {
        self.operations.sort_unstable();
        self.operations.dedup();
    }
}

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
struct Span {
    visit: usize,
    target: usize,
    block: usize,
    start: usize,
    width: usize,
}

struct Plan {
    arguments: Option<bindings::arguments::Arguments>, // Present only on input plans (`serial == owner`)
    serial: usize,
    owner: usize, // Input stage serial; equals `serial` for input, precedes `serial` for output
    target: usize, // Index into `TARGETS`
    instructions: usize, // Must equal the sum of `Function::instructions` for this serial
    functions: usize, // Expected `DAGFUNC1` row count for this serial
}

// @Volatile: indices 0 and 1 match `Coverage::totals` and `Span::target`.
const TARGETS: [&str; 2] = ["X86_64", "Aarch64"];

fn target(name: &str) -> usize {
    TARGETS
        .iter()
        .position(|&arch| name == arch)
        .expect("unknown coverage architecture")
}

fn instructions(sites: &str) -> impl Iterator<Item = (u8, impl Iterator<Item = u64>)> {
    assert!(sites.is_empty() || sites.ends_with(','));
    sites.split_terminator(',').map(move |site| {
        let (kind, ids) = site.split_at(1);
        let mut numbers = ids.split('.');
        numbers
            .next()
            .unwrap()
            .parse::<u32>()
            .expect("instruction id");
        (
            kind.as_bytes()[0],
            numbers.map(|operation| operation.parse().expect("operation id")),
        )
    })
}

impl Coverage {
    pub(super) fn require_image(&mut self, path: std::path::PathBuf) {
        self.require_sealed_invocations();
        if self.calls.is_none() {
            self.require_call_rosters();
        }
        if self.outputs.is_none() {
            self.require_final_operands();
        }
        self.outputs.as_mut().unwrap().image = Some((path, Vec::new()));
    }
    pub(super) fn require_retained_calls(&mut self) {
        self.require_sealed_invocations();
        self.require_call_rosters();
        self.require_final_operands();
        self.calls.as_mut().unwrap().strict = true;
        self.outputs.as_mut().unwrap().strict = true;
        self.origins.as_mut().unwrap().require_retained = true;
        self.retained = Some(Default::default());
    }
    pub(super) fn require_sealed_invocations(&mut self) {
        self.sealed.enable();
    }
    pub(super) fn require_call_rosters(&mut self) {
        self.calls = Some(Default::default());
        self.origins = Some(Default::default());
    }
    pub(super) fn require_final_operands(&mut self) {
        assert!(
            self.calls.is_some(),
            "final operands require visit evidence"
        );
        self.calls.as_mut().unwrap().compare_registers = true;
        self.outputs = Some(Default::default());
    }
    fn visit(&mut self, visit: usize, target: usize, machine: u64, sites: &str) {
        self.serials.push(visit);
        let totals = &mut self.totals[target];
        totals.visits += 1;
        let mut block = 0;
        let mut position = 0;
        let mut reads = false;
        let mut writes = false;
        let mut active = false;
        let mut claims = Vec::new();
        for (kind, operations) in instructions(sites) {
            match kind {
                b'b' => totals.barriers += 1,
                b's' => totals.settlements += 1,
                b'u' => totals.unavailable += 1,
                b'n' => totals.no_registers += 1,
                b't' => {
                    claims.extend(operations.map(|id| (id, None)));
                    totals.terminators += 1;
                    block += 1;
                    position = 0;
                    active = false;
                    continue;
                }
                b'p' | b'r' | b'c' | b'd' => {
                    let read = matches!(kind, b'r' | b'd');
                    let write = matches!(kind, b'c' | b'd');
                    if !active || (read && writes) || (write && reads) {
                        self.expected.push(Span {
                            visit,
                            target,
                            block,
                            start: position,
                            width: 0,
                        });
                        active = true;
                        reads = false;
                        writes = false;
                    }
                    reads |= read;
                    writes |= write;
                    self.expected.last_mut().unwrap().width += 1;
                    let index = self.expected.len() - 1;
                    claims.extend(operations.map(|id| (id, Some(index))));
                    totals.admitted += 1;
                    position += 1;
                    continue;
                }
                _ => panic!("invalid site kind"),
            }
            claims.extend(operations.map(|id| (id, None)));
            active = false;
            position += 1;
        }
        assert_eq!(position, 0, "unterminated block");
        claims.sort_unstable();
        claims.dedup();
        self.passes.push((
            target,
            Visit {
                argument_owner: None,
                serial: visit,
                machine,
                claims,
            },
        ));
    }

    pub(super) fn read<'line>(&mut self, line: &'line str) -> Option<(&'line str, &'line str)> {
        let (arch, payload, verdict) = self.audit(line)?;
        if let Err(reason) = verdict {
            panic!("{reason}");
        }
        Some((arch, payload))
    }

    // Keep the cost problem even for a rejected expression. The aggregate
    // verifier must report and fail every such verdict after the census.
    pub(super) fn audit<'line>(&mut self, line: &'line str) -> Option<Audit<'line>> {
        if ["DAGEXEC", "DAGSEALED", "DAGREACH", "DAGINVOKE", "DAGBODY"]
            .iter()
            .any(|tag| line.starts_with(tag))
        {
            if line.starts_with("DAGEXEC")
                && self
                    .outputs
                    .as_ref()
                    .is_some_and(|outputs| outputs.image.is_some())
            {
                assert!(line.ends_with("NativeTarget { architecture: X86_64, object_format: MachO, pointer_size: 8, pointer_alignment: 8 }"),"wrong image target");
            }
            self.sealed.record(line);
            return None;
        }
        if line.starts_with("DAGPSI") && (self.outputs.is_some() || self.audit_entries) {
            self.source.record(line);
            return None;
        }
        if let Some(retained) = &mut self.retained {
            retained.record(line);
        }
        if let Some(outputs) = &mut self.outputs
            && ["DAGCALL", "DAGCONTRACT", "DAGFINAL", "DAGABI"]
                .iter()
                .any(|prefix| line.starts_with(prefix))
        {
            outputs.record(line, &self.plans);
        }
        if let Some(origins) = &mut self.origins
            && [
                "DAGCONTRACT",
                "DAGVISITCONTRACT",
                "DAGVISITCALL",
                "DAGCALL",
                "DAGABI",
            ]
            .iter()
            .any(|prefix| line.starts_with(prefix))
        {
            origins.record(line);
        }
        if line.starts_with("DAGVISIT") {
            if let Some(calls) = &mut self.calls {
                calls.record(line);
            }
            return None;
        }
        let indexed = line.strip_prefix("DAGBYTES5 ");
        if let Some(row) = indexed.or_else(|| line.strip_prefix("DAGBYTES4 ")) {
            use super::byte_replay::correspondence::{Failure, Premises, transfers, verify};
            let mut fields = row.splitn(6, ' ');
            let arch = fields.next().unwrap();
            let span = Span {
                target: target(arch),
                visit: fields.next().unwrap().parse().unwrap(),
                block: fields.next().unwrap().parse().unwrap(),
                start: fields.next().unwrap().parse().unwrap(),
                width: fields.next().unwrap().parse().unwrap(),
            };
            let observation = fields.next().unwrap();
            let (origins, observation) = if indexed.is_some() {
                let (encoded, observation) =
                    observation.split_once(' ').expect("missing origin roster");
                let origins = if encoded == "-" {
                    Vec::new()
                } else {
                    encoded
                        .split(',')
                        .map(|field| {
                            let index = field.parse::<usize>().expect("invalid proof origin");
                            assert_eq!(field, index.to_string(), "noncanonical proof origin");
                            index
                        })
                        .collect()
                };
                (Some(origins), observation)
            } else {
                self.legacy_regions += 1;
                (None, observation)
            };
            let (witness, region) = observation.split_once(' ').expect("missing witness");
            let index = self
                .pending
                .iter()
                .position(|input| input.serial == span.visit)
                .expect("missing input inventory");
            let mut premises = Premises {
                exact_origins: origins,
                // @Volatile: architecture flag register unit IDs must match the selected-IR register tables.
                flags: match arch {
                    "X86_64" => Some("RegisterUnitId(96)"),
                    "Aarch64" => Some("RegisterUnitId(97)"),
                    _ => None,
                },
                ..Default::default()
            };
            let finished = self.pending[index].consume(&span, witness, &mut premises);
            self.exact_inputs += premises.exact_inputs;
            if let Some(class) = premises.vector_class {
                assert!(
                    matches!((arch, class), ("X86_64", 5) | ("Aarch64", 2)),
                    "unexpected vector register class"
                );
            }
            let verdict = match verify(witness, span.width, region, &premises, false) {
                Ok(counts) if premises.vector_class.is_some() => Ok(Evidence::Packed(counts)),
                Ok(counts) => Ok(Evidence::Scalar(counts)),
                Err(Failure::Invalid("distinct external operands"))
                    if transfers::verify(witness, span.width, region, &premises).is_ok() =>
                {
                    Ok(Evidence::Transfer)
                }
                Err(Failure::Unsupported) => Ok(Evidence::Unsupported),
                Err(Failure::Invalid(_))
                    if !premises.entries.is_empty()
                        && verify(witness, span.width, region, &premises, true).is_ok() =>
                {
                    Ok(Evidence::Conditional)
                }
                Err(Failure::Invalid(reason)) => Err(format!("{span:?} {reason}: {observation}")),
            };
            if indexed.is_some()
                && region.starts_with("keep ")
                && witness.ends_with("!=")
                && matches!(verdict, Ok(Evidence::Scalar([1, 1, 0, 0])))
            {
                self.pending[index].record_kept_decrement(&span);
            }
            if self.audit_entries && matches!(verdict, Ok(Evidence::Conditional)) {
                let (_, visit) = self
                    .passes
                    .iter()
                    .find(|(_, visit)| visit.serial == span.visit)
                    .unwrap();
                let owner = visit.argument_owner.expect("missing entry argument owner");
                let entries = retained::Entries::new(&self.source, &self.sealed, owner);
                let declarations = &self.pending[index].psi_entries;
                premises.entries.retain(|&(register, low, high)| {
                    declarations.iter().any(|(index, declaration)| {
                        *index == register && entries.proves(visit.machine, declaration, low, high)
                    })
                });
                if !premises.entries.is_empty()
                    && verify(witness, span.width, region, &premises, true).is_ok()
                {
                    self.psi_supported += 1;
                    eprintln!("DAG Psi bounds {span:?} entries={:?}", premises.entries);
                }
            }
            if let Some(origins) = &premises.exact_origins {
                let expected = match &verdict {
                    Ok(Evidence::Scalar(counts) | Evidence::Packed(counts))
                        if region.starts_with("rewrite ") =>
                    {
                        counts[1]
                    }
                    _ => 0,
                };
                if matches!(
                    verdict,
                    Ok(Evidence::Scalar(_) | Evidence::Packed(_) | Evidence::Transfer)
                ) {
                    assert_eq!(origins.len(), expected, "unexpected proof origin count");
                    self.indexed_transports += expected;
                }
            }
            if arch == "X86_64"
                && let Some(catalog) = &mut self.shift_catalog
            {
                let checked =
                    premises.exact_origins.is_some() && matches!(verdict, Ok(Evidence::Scalar(_)));
                self.pending[index].shifts(
                    &span,
                    witness,
                    region,
                    checked.then_some(&premises),
                    catalog,
                );
            }
            if finished {
                self.pending.swap_remove(index);
            }
            if let Ok(evidence) = &verdict {
                evidence.record(self);
            }
            if region.starts_with("rewrite ") && region.ends_with(" 0 empty/ empty") {
                self.emptied.push(span.clone());
            }
            self.observed.push(span);
            return Some((arch, region, verdict));
        }
        if let Some(row) = line.strip_prefix("DAGSTAGE1 ") {
            let mut fields = row.split(' ');
            let serial = fields.next().unwrap().parse().unwrap();
            self.serials.push(serial);
            self.plans.push(Plan {
                arguments: None,
                serial,
                owner: fields.next().unwrap().parse().unwrap(),
                target: target(fields.next().unwrap()),
                instructions: fields.next().unwrap().parse().unwrap(),
                functions: fields.next().unwrap().parse().unwrap(),
            });
            let plan = self.plans.last().unwrap();
            if plan.owner == serial {
                self.sealed.input(serial, plan.target);
            }
            assert!(fields.next().is_none());
        } else if let Some(row) = line.strip_prefix("DAGARGS2 ") {
            let (owner, table) = row.split_once(' ').unwrap();
            let serial = owner.parse::<usize>().unwrap();
            let plan = self
                .plans
                .iter_mut()
                .find(|plan| plan.serial == serial && plan.owner == serial)
                .expect("missing argument owner");
            let mut arguments = bindings::arguments::Arguments::parse(table);
            if self.audit_entries && self.outputs.is_some() && TARGETS[plan.target] == "X86_64" {
                arguments.bind_groups(serial, &self.source, &self.sealed);
            }
            assert!(
                plan.arguments.replace(arguments).is_none(),
                "duplicate argument census"
            );
        } else if let Some(row) = line.strip_prefix("DAGFUNC1 ") {
            let mut fields = row.split(' ');
            let serial = fields.next().unwrap().parse().unwrap();
            let machine = fields.next().unwrap().parse().unwrap();
            let mut function = Function::new(serial, machine);
            let mut complete = true;
            let sites = fields.next().unwrap();
            if let Some(origins) = &mut self.origins {
                origins.snapshot(serial, machine, sites);
                if let Some(outputs) = &mut self.outputs {
                    outputs.start(serial, machine, sites, &self.plans);
                }
            }
            for (kind, operations) in instructions(sites) {
                assert!(matches!(kind, b'i' | b't'));
                function.instructions += 1;
                function.operations.extend(operations);
                complete = kind == b't';
            }
            assert!(complete && fields.next().is_none());
            function.deduplicate();
            self.functions.push(function);
        } else if let Some(row) = line.strip_prefix("DAGPASS2 ") {
            let mut fields = row.split(' ');
            let serial = fields.next().unwrap().parse().unwrap();
            let architecture = target(fields.next().unwrap());
            let machine = fields.next().unwrap().parse::<u64>().expect("machine id");
            let sites = fields.next().unwrap();
            let start = self.expected.len();
            self.visit(serial, architecture, machine, sites);
            let remaining = self.expected.len() - start;
            let operands = fields.next().expect("missing operand stream");
            let scalars = if let Some(calls) = &mut self.calls {
                assert!(fields.next().is_none(), "trailing visit fields");
                calls.bind(serial, machine, TARGETS[architecture], sites, operands)
            } else {
                Vec::new()
            };

            let stage = self
                .plans
                .iter_mut()
                .rev()
                .find(|plan| plan.target == architecture && plan.serial < serial);
            let incoming_owner = stage.as_ref().and_then(|plan| {
                self.outputs
                    .as_ref()
                    .filter(|outputs| {
                        TARGETS[architecture] == "X86_64"
                            && (outputs.incoming.required(plan.owner, machine)
                                || operands.contains("Local(Inlined{"))
                    })
                    .map(|_| plan.owner)
            });
            let arguments =
                stage.and_then(|plan| plan.arguments.as_mut().map(|table| (plan.serial, table)));
            self.passes.last_mut().unwrap().1.argument_owner =
                arguments.as_ref().map(|(owner, _)| *owner);
            if let Some(outputs) = &mut self.outputs {
                outputs.visit(serial, machine, architecture);
            }
            if remaining != 0
                || incoming_owner.is_some()
                || !scalars.is_empty()
                || self.calls.as_ref().is_some_and(visits::Visits::needs_stack)
                || (arguments.is_some() && operands != "!!")
            {
                let mut input = bindings::Input::new(serial, remaining, sites, operands);
                if self.audit_entries && remaining != 0 {
                    input.record_entries(operands);
                }
                input.check_scalar_inputs(&scalars);
                let pointers = self
                    .calls
                    .as_mut()
                    .map(|calls| calls.verify_stack(&input, operands, None))
                    .unwrap_or_default();
                if let Some(outputs) = &mut self.outputs {
                    if let Some(owner) = incoming_owner {
                        outputs
                            .incoming
                            .check(owner, machine, &input, operands, None);
                    }
                    outputs.inputs(&input, &scalars, operands, pointers);
                }
                if let Some((_, arguments)) = arguments {
                    arguments.observe(machine, &input, operands);
                }
                if remaining != 0 {
                    self.pending.push(input);
                }
            }
            assert!(fields.next().is_none());
        } else {
            assert!(
                !["DAGBYTES", "DAGSTAGE", "DAGFUNC", "DAGPASS", "DAGARGS"]
                    .iter()
                    .any(|tag| line.contains(tag)),
                "bad trace record {line}"
            );
        }
        None
    }

    fn reconcile_plans(&mut self) {
        self.serials.sort_unstable();
        assert!(
            self.serials
                .iter()
                .copied()
                .eq(0..self.plans.len()
                    + self.totals.iter().map(|total| total.visits).sum::<usize>()),
            "missing or duplicated census record"
        );
        self.functions
            .sort_unstable_by_key(|function| (function.serial, function.machine));
        self.plans.sort_unstable_by_key(|plan| plan.serial);
        let mut functions = self.functions.as_slice();
        for plan in &self.plans {
            let (rows, remaining) = functions.split_at(plan.functions);
            functions = remaining;
            assert!(rows.iter().all(|row| row.serial == plan.serial));
            assert!(
                rows.windows(2)
                    .all(|pair| pair[0].machine != pair[1].machine),
                "duplicate function"
            );
            assert_eq!(
                plan.instructions,
                rows.iter().map(|row| row.instructions).sum::<usize>(),
                "incomplete selected plan"
            );
        }
        assert!(functions.is_empty());
    }

    fn compare_operations(&mut self) {
        self.emptied.sort_unstable();
        self.plans
            .sort_unstable_by_key(|plan| (plan.owner, plan.serial));
        assert!(!self.plans.is_empty(), "missing stage boundaries");
        let mut last_end = [None; 2];
        let mut assigned = 0;
        for pair in self.plans.chunk_by(|left, right| left.owner == right.owner) {
            assert_eq!(pair.len(), 2, "unpaired selected plan");
            let input = &pair[0];
            let output = &pair[1];
            assert_eq!(input.serial, input.owner);
            if let Some(arguments) = &input.arguments {
                arguments.check_groups(|machine| {
                    self.functions
                        .binary_search_by_key(&(output.serial, machine), |row| {
                            (row.serial, row.machine)
                        })
                        .is_ok()
                });
                arguments.report(input.serial, TARGETS[input.target]);
            } else {
                assert!(
                    std::env::var_os("OMEGA_DAG_CALLS").is_none(),
                    "missing checked argument inventory"
                );
            }
            assert_eq!(input.target, output.target);
            // Different machines may interleave. Overlapping stages for one
            // architecture would make the machine IDs ambiguous.
            assert!(
                last_end[input.target].is_none_or(|end| end < input.serial),
                "ambiguous stage"
            );
            last_end[input.target] = Some(output.serial);
            let total = &mut self.totals[input.target];
            total.input += input.instructions;
            total.output += output.instructions;
            total.input_functions += input.functions;
            let mut visits: Vec<_> = self
                .passes
                .iter()
                .filter_map(|(arch, function)| {
                    (*arch == input.target
                        && input.serial < function.serial
                        && function.serial < output.serial)
                        .then_some(function)
                })
                .collect();
            assert!(
                visits
                    .iter()
                    .all(|visit| visit.argument_owner
                        == input.arguments.as_ref().map(|_| input.serial)),
                "argument census outside stage"
            );
            assigned += visits.len();
            visits.sort_unstable_by_key(|visit| (visit.machine, visit.serial));
            let start = self
                .functions
                .partition_point(|function| function.serial < input.serial);
            for function in &self.functions[start..start + input.functions] {
                let machine = function.machine;
                let passes = &visits[visits.partition_point(|pass| pass.machine < machine)
                    ..visits.partition_point(|pass| pass.machine <= machine)];
                if passes.is_empty() {
                    total.unvisited_sites += function.instructions;
                    total.unvisited_functions += 1;
                } else if passes.len() > 1 {
                    total.revisited_functions += 1;
                }
                let retained = self
                    .functions
                    .binary_search_by_key(&(output.serial, machine), |row| {
                        (row.serial, row.machine)
                    })
                    .ok();
                for operation in &function.operations {
                    total.input_operations += 1;
                    total.admitted_operations += usize::from(passes.iter().any(|pass| {
                        pass.claims_for(*operation)
                            .iter()
                            .any(|(_, region)| region.is_some())
                    }));
                    if retained.is_some_and(|index| {
                        self.functions[index]
                            .operations
                            .binary_search(operation)
                            .is_ok()
                    }) {
                        total.surviving_operations += 1;
                    } else {
                        total
                            .missing
                            .record(*operation, passes, &self.expected, &self.emptied);
                    }
                }
            }
        }
        assert_eq!(assigned, self.passes.len(), "visit outside selected stage");
    }

    pub(super) fn finish(mut self) -> FinalGaps {
        if let Some(calls) = self.calls.take() {
            calls.finish();
        }
        assert!(
            !(self.serials.is_empty() && self.observed.is_empty() && self.functions.is_empty()),
            "missing coverage inventory"
        );
        assert!(self.pending.is_empty(), "missing witnessed region");
        self.reconcile_plans();
        self.compare_operations();
        if let Some(retained) = self.retained.take() {
            retained.finish(
                &self.source,
                &self.plans,
                &self.sealed,
                &self.passes,
                self.outputs.as_ref().unwrap(),
            );
        }
        if let Some(outputs) = &self.outputs {
            outputs
                .borrows
                .check(&self.source, &self.sealed, &outputs.incoming);
        }
        if self.audit_entries {
            eprintln!(
                "DAG Psi entry ranges conditional={} supported={} unresolved={}",
                self.conditional,
                self.psi_supported,
                self.conditional - self.psi_supported
            );
            if self.require_entries {
                assert!(self.conditional > 0, "empty conditional region population");
                assert_eq!(
                    self.psi_supported, self.conditional,
                    "unproved Psi entry bounds"
                );
            }
        }
        if let Some(origins) = self.origins.take() {
            origins.finish(
                &self.plans,
                &self.functions,
                &self.passes,
                &self.sealed,
                &self.source,
                self.outputs.as_mut(),
            );
        }
        if let Some((path, quotes)) = self
            .outputs
            .as_mut()
            .and_then(|outputs| outputs.image.take())
        {
            assert_eq!(self.plans.len(), 2, "expected one compilation");
            let module = &self.source.decode().0;
            let literals = quotes
                .iter()
                .map(|quote| quote.literal(module))
                .collect::<Vec<_>>();
            image::check(&std::fs::read(path).unwrap(), &literals);
        }
        std::mem::take(&mut self.sealed).finish();
        let final_gaps = self
            .outputs
            .take()
            .map_or_else(FinalGaps::default, |outputs| outputs.finish(&self.plans));
        self.expected.sort_unstable();
        self.observed.sort_unstable();
        assert_eq!(self.expected.len(), self.observed.len(), "missing region");
        for (expected, observed) in self.expected.iter().zip(&self.observed) {
            assert_eq!(expected, observed, "wrong region identity");
        }
        for (name, total) in TARGETS.into_iter().zip(self.totals) {
            let Totals {
                input,
                output,
                visits,
                admitted,
                barriers,
                settlements,
                unavailable,
                no_registers,
                terminators,
                unvisited_sites,
                input_functions,
                unvisited_functions,
                revisited_functions,
                input_operations,
                admitted_operations,
                surviving_operations,
                missing:
                    Missing {
                        unvisited,
                        never_seen,
                        earlier_visit,
                        final_excluded,
                        final_mixed,
                        final_empty,
                        final_other,
                    },
            } = total;
            if input + output + visits != 0 {
                assert_eq!(
                    input_operations,
                    surviving_operations
                        + unvisited
                        + never_seen
                        + earlier_visit
                        + final_excluded
                        + final_mixed
                        + final_empty
                        + final_other,
                    "incomplete operation accounting"
                );
                eprintln!(
                    "DAG absent {name} unvisited={unvisited} never_seen={never_seen} earlier_visit={earlier_visit} final_excluded={final_excluded} final_mixed={final_mixed} final_empty={final_empty} final_other={final_other}"
                );
                eprintln!(
                    "DAG functions {name} input={input_functions} unvisited={unvisited_functions} revisited={revisited_functions}"
                );
                eprintln!(
                    "DAG provenance {name} unvisited_sites={unvisited_sites} input_operations={input_operations} admitted_operations={admitted_operations} surviving_operations={surviving_operations}"
                );
                eprintln!(
                    "DAG inventory {name} input={input} output={output} visits={visits} admitted={admitted} barriers={barriers} settlements={settlements} unavailable={unavailable} no_registers={no_registers} terminators={terminators}"
                );
            }
        }
        final_gaps
    }
}

#[cfg(test)]
mod tests {
    use super::Coverage;

    #[test]
    fn evidence_distinguishes_a_missing_count_from_zero() {
        use super::Evidence::*;
        let mut coverage = Coverage::default();
        for (verdict, row) in [
            (Scalar([4, 3, 1, 1]), "scalar 4 3 1"),
            (Packed([0; 4]), "packed 0 0 0"),
            (Transfer, "transfer - - -"),
            (Conditional, "conditional - - -"),
            (Unsupported, "unsupported - - -"),
        ] {
            assert_eq!(verdict.to_string(), row);
            verdict.record(&mut coverage);
        }
        assert_eq!(coverage.correspondence, [3, 2]);
        assert_eq!(coverage.proof_tokens, [4, 3, 1, 1]);
        assert_eq!(coverage.packed, 1);
        assert_eq!(coverage.transfers, 1);
        assert_eq!(coverage.conditional, 1);
    }

    #[test]
    fn indexed_trace_binds_the_original_occurrence_before_credit() {
        let digest = [7u8; 32].map(|byte| byte.to_string()).join(",");
        let kind = format!(
            "ExactAddI64Immediate{{immediate:Unsigned(1),obligation:ObligationId(5),accepted_fact:AcceptedObligationFactIdentity([{digest}])}}"
        );
        let inspect = |origins: &str| {
            let mut coverage = Coverage::default();
            coverage.read(&format!("DAGPASS2 1 Aarch64 7 p0,t1, 0~0~u64~Scratch~None~None~;1~0~u64~Scratch~None~None~;!{kind}~0,~1,~;~~~;!u1,"));
            let row = |uses| format!("0~{kind}~0.0.Use,1.0.Def,~{uses}~4~[]~[]~[]~;");
            let line = format!(
                "DAGBYTES5 Aarch64 1 0 0 1 {origins} 0![]!!{}!0,!{} rewrite 4 4 1,0,-/,0 0 Add(_,_)~1@4,1,2;AddImm(_,1)~1@4,1|input~0@0|Const(1)~1@4",
                row(1),
                row(0)
            );
            let (_, _, verdict) = coverage.audit(&line).unwrap();
            assert_eq!(coverage.exact_inputs, 1);
            assert_eq!(coverage.proof_tokens[0], usize::from(verdict.is_ok()));
            (
                verdict.is_ok(),
                coverage.indexed_transports,
                coverage.legacy_regions,
            )
        };
        assert_eq!(inspect("0"), (true, 1, 0));
        for origins in ["-", "1", "0,0"] {
            assert_eq!(inspect(origins), (false, 0, 0));
        }
    }

    #[test]
    fn a_bound_only_explanation_receives_no_identity_credit() {
        let inspect = |bound: &str, proposal: &str| {
            let mut coverage = Coverage::default();
            coverage.read(&format!(
                "DAGPASS2 1 X86_64 7 p0,t1, 0~0~u64~EntryParameter{{source_value:ValueId(1),parameter_index:0}}~Some(FunctionParameter(0))~None~{bound};1~0~u64~Scratch~None~None~;!ZeroExtendU32~0,~1,~;~~~;!u1,"
            ));
            let (_, _, verdict) = coverage.audit(&format!(
                "DAGBYTES4 X86_64 1 0 0 1 0![]!!0~ZeroExtendU32~0.0.Use,1.0.Def,~1~2~[]~[]~[]~;!0,!= keep 2 2 {proposal}",
            )).unwrap();
            assert_eq!(coverage.correspondence[0], 0);
            assert_eq!(coverage.proof_tokens, [0; 4]);
            (verdict, coverage.conditional)
        };
        let (limited, count) = inspect("1:0:255", "0/,0 0 input~0@0");
        assert_eq!(limited.unwrap().to_string(), "conditional - - -");
        assert_eq!(count, 1);
        let (wider, count) = inspect("1:0:4294967296", "0/,0 0 input~0@0");
        assert!(wider.unwrap_err().contains("graph output differs"));
        assert_eq!(count, 0);
        let (missing, count) = inspect("1:0:255", "uncaptured");
        assert_eq!(missing.unwrap().to_string(), "unsupported - - -");
        assert_eq!(count, 0);
    }

    #[test]
    fn transfer_evidence_preserves_the_selected_operand_even_for_equal_bits() {
        let inspect = |source: usize| {
            let mut coverage = Coverage::default();
            let literal = "MaterializeI64{value:Unsigned(1)}";
            let registers = (0..3)
                .map(|index| format!("{index}~0~u64~Scratch~None~None~;"))
                .collect::<String>();
            coverage.read(&format!(
                "DAGPASS2 1 X86_64 7 b0,b1,p2,t3, {registers}!{literal}~~0,~;{literal}~~1,~;SelectI64{{condition:NotEqual}}~0,1,~2,~;~~~;!u2,"
            ));
            let (_, _, verdict) = coverage.audit(&format!(
                "DAGBYTES4 X86_64 1 0 2 1 0![RegisterUnitId(96)]!0=1,1=1,!2~SelectI64{{condition:NotEqual}}~0.0.Use,1.0.Use,2.0.Def,~1~7~[RegisterUnitId(96)]~[]~[]~;!0,1,!2~CopyI64~{source}.0.Use,2.0.Def,~0~3~[]~[]~[]~; rewrite 7 3 1/,0,0 0 Const(1)~1@5;input~0@0;input~0@0"
            )).unwrap();
            assert_eq!(coverage.proof_tokens, [0; 4]);
            (verdict, coverage.correspondence, coverage.transfers)
        };
        let (permitted, checked, transfers) = inspect(0);
        assert_eq!(permitted.unwrap().to_string(), "transfer - - -");
        assert_eq!((checked, transfers), ([1, 0], 1));
        let (substituted, checked, transfers) = inspect(1);
        assert!(substituted.is_err());
        assert_eq!((checked, transfers), ([0, 0], 0));
    }

    const MIXED_OPERANDS: &str = concat!(
        "0~0~u64~Scratch~None~None~;1~0~u64~Scratch~None~None~;2~0~u64~Scratch~None~None~;",
        "!~~~;MaterializeI64{value:Unsigned(1)}~~0,~;MaterializeI64{value:Unsigned(2)}~~1,~;",
        "MaterializeI64{value:Unsigned(3)}~~2,~;~~~;~~~;~~~;!u0,u1,u2,"
    );

    fn mixed_observation(visit: usize, span: &str) -> (String, &'static str) {
        let (witness, payload) = match span {
            "3 1" => (
                "0![]!!3~MaterializeI64{value:Unsigned(3)}~2.0.Def,~1~5~[]~[]~[]~4,;!!=",
                "keep 5 5 0/ 0 Const(3)~1@5",
            ),
            "1 2" => (
                "0![]!!1~MaterializeI64{value:Unsigned(1)}~0.0.Def,~1~5~[]~[]~[]~2,;2~MaterializeI64{value:Unsigned(2)}~1.0.Def,~1~5~[]~[]~[]~3,;!!=",
                "keep 10 10 0,0/ 0,1 Const(1)~1@5|Const(2)~1@5",
            ),
            _ => panic!("unexpected span {span}"),
        };
        (
            format!("DAGBYTES4 X86_64 {visit} 0 {span} {witness} {payload}"),
            payload,
        )
    }

    fn mixed() -> Coverage {
        let mut coverage = Coverage::default();
        let pass_one =
            format!("DAGPASS2 1 X86_64 17 b0.1,p1.2,c2.3,r3.4,t4,s5,t6, {MIXED_OPERANDS}");
        let pass_two =
            format!("DAGPASS2 2 X86_64 17 b0.1,p1.2,c2.3,r3.4,t4,s5,t6, {MIXED_OPERANDS}");
        for row in [
            "DAGSTAGE1 0 0 X86_64 7 1",
            "DAGFUNC1 0 17 i0.1,i1.2,i2.3,i3.4,t4,i5,t6,",
            &pass_one,
            &pass_two,
            "DAGSTAGE1 3 0 X86_64 4 1",
            "DAGFUNC1 3 17 i0.1,i1.2.3.4,t4,t6,",
        ] {
            assert!(coverage.read(row).is_none());
        }
        coverage
    }

    #[test]
    fn operation_claims_are_scoped_to_the_input_machine_and_counted_once() {
        let mut coverage = Coverage::default();
        for row in [
            "DAGSTAGE1 0 0 Aarch64 5 2",
            "DAGFUNC1 0 17 i0.1.2,i1.1,t2,",
            "DAGFUNC1 0 18 i0.1,t1,",
            "DAGPASS2 1 Aarch64 17 p0.1,b1.2,t2, !~~~;~~~;~~~;!",
            "DAGPASS2 2 Aarch64 17 p0.1,t2, !~~~;~~~;!",
            "DAGSTAGE1 3 0 Aarch64 2 1",
            "DAGFUNC1 3 17 i0.1,t2,",
        ] {
            coverage.read(row);
        }
        coverage.reconcile_plans();
        coverage.compare_operations();
        let total = &coverage.totals[1];
        assert_eq!(total.input_operations, 3);
        assert_eq!(total.admitted_operations, 1);
        assert_eq!(total.surviving_operations, 1);
        assert_eq!(total.unvisited_sites, 2);
        assert_eq!(total.unvisited_functions, 1);
        assert_eq!(total.revisited_functions, 1);
        assert_eq!(total.missing.unvisited, 1);
        assert_eq!(total.missing.earlier_visit, 1);
    }

    #[test]
    fn last_observation_requires_every_claim_to_match_an_empty_rewrite() {
        let mut coverage = Coverage::default();
        for row in [
            "DAGSTAGE1 0 0 X86_64 2 1",
            "DAGFUNC1 0 7 i0.1.2.3.4.5.6.7.8,t1,",
            "DAGPASS2 2 X86_64 7 p0.1.2.3.8,b1.3,p2.2.4,t3.5, 0~0~u64~Scratch~None~None~;1~0~u64~Scratch~None~None~;!MaterializeI64{value:Unsigned(0)}~~0,~;~~~;MaterializeI64{value:Unsigned(1)}~~1,~;~~~;!u1,",
            "DAGPASS2 1 X86_64 7 b0.1.6,t1, !!",
            "DAGBYTES4 X86_64 2 0 2 1 0![]!!2~MaterializeI64{value:Unsigned(1)}~1.0.Def,~1~5~[]~[]~[]~2,4,;!!= keep 5 5 0/ 0 Const(1)~1@5",
            "DAGBYTES4 X86_64 2 0 0 1 0![]!!0~MaterializeI64{value:Unsigned(0)}~0.0.Def,~0~5~[]~[]~[]~1,2,3,8,;!! rewrite 5 0 empty/ empty",
            "DAGSTAGE1 3 0 X86_64 1 1",
            "DAGFUNC1 3 7 t0.8.9,",
        ] {
            coverage.read(row);
        }
        coverage.reconcile_plans();
        coverage.compare_operations();
        let total = &coverage.totals[0];
        assert_eq!(total.input_operations, 8);
        assert_eq!(total.surviving_operations, 1);
        assert_eq!(total.admitted_operations, 5);
        assert_eq!(total.missing.final_empty, 1);
        assert_eq!(total.missing.final_other, 2);
        assert_eq!(total.missing.final_mixed, 1);
        assert_eq!(total.missing.final_excluded, 1);
        assert_eq!(total.missing.earlier_visit, 1);
        assert_eq!(total.missing.never_seen, 1);
        assert_eq!(total.missing.unvisited, 0);
    }

    #[test]
    #[should_panic(expected = "incomplete selected plan")]
    fn omission_of_a_barrier_is_visible_even_without_any_regions() {
        let mut coverage = Coverage::default();
        coverage.read("DAGSTAGE1 0 0 Aarch64 2 1");
        coverage.read("DAGFUNC1 0 17 t1,");
        coverage.read("DAGSTAGE1 1 0 Aarch64 2 1");
        coverage.read("DAGFUNC1 1 17 i0,t1,");
        coverage.finish();
    }

    #[test]
    fn repeated_visits_and_flag_splits_reconcile_in_any_order() {
        let mut coverage = mixed();
        for visit in [2, 1] {
            for span in ["3 1", "1 2"] {
                let (row, payload) = mixed_observation(visit, span);
                assert_eq!(coverage.read(&row), Some(("X86_64", payload)));
            }
        }
        assert_eq!(coverage.correspondence, [4, 0]);
        let totals = &coverage.totals[0];
        assert_eq!(
            (
                totals.admitted,
                totals.barriers,
                totals.settlements,
                totals.terminators
            ),
            (6, 2, 2, 4)
        );
        coverage.finish();
    }

    #[test]
    #[should_panic(expected = "wrong region identity")]
    fn duplicating_one_visit_cannot_hide_another() {
        let mut coverage = mixed();
        for (visit, span) in [(1, "1 2"), (1, "1 2"), (2, "1 2"), (2, "3 1")] {
            let (row, _) = mixed_observation(visit, span);
            coverage.read(&row);
        }
        coverage.finish();
    }

    #[test]
    #[should_panic(expected = "missing input inventory")]
    fn excess_regions_for_one_visit_are_rejected() {
        let mut coverage = mixed();
        for (visit, span) in [(1, "1 2"), (1, "3 1"), (1, "3 1")] {
            let (row, _) = mixed_observation(visit, span);
            coverage.read(&row);
        }
        coverage.finish();
    }

    #[test]
    fn retired_trace_versions_are_rejected() {
        for record in [
            "DAGBYTES1 X86_64 keep 4 4 0 0 Const(1)~1@4",
            "DAGBYTES2 X86_64 keep 4 4 0/ 0 Const(1)~1@4",
            "DAGBYTES3 X86_64 1 0 0 1 keep 4 4 0/ 0 Const(1)~1@4",
            "DAGPASS1 1 X86_64 17 p0.1,t1,",
        ] {
            let rejected = std::panic::catch_unwind(|| {
                let mut coverage = Coverage::default();
                coverage.read(record);
            });
            assert!(rejected.is_err(), "expected rejection for {record}");
        }
    }

    #[test]
    #[should_panic(expected = "missing coverage inventory")]
    fn empty_traces_cannot_pass_the_inventory_gate() {
        Coverage::default().finish();
    }

    #[test]
    #[should_panic(expected = "missing or duplicated census record")]
    fn omitting_a_whole_invocation_breaks_the_sequence() {
        let mut coverage = Coverage::default();
        coverage.read("DAGSTAGE1 0 0 X86_64 0 0");
        coverage.read("DAGSTAGE1 2 0 X86_64 0 0");
        coverage.finish();
    }
}
