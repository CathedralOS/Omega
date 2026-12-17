//! Publishes domain declarations and interns qualification sets for lowering.
//! Only canonical application identities and module-local domain IDs leave this stage.

use semantic_vocabulary::{
    DomainSemanticId, MachineId, ScalarDomainId, ScalarQualificationSetId, ScalarType,
    StructuralDomainId, StructuralTypeId,
};
use terminal_check_tables::program::DomainSource;
use terminal_check_tables::{Checked, Construct};
use terminal_psi::{
    NominalDeclarationIdentity, ScalarDomainDeclaration, ScalarDomainPredicate,
    ScalarQualificationCatalog, ScalarQualificationSet, StructuralDomainDeclaration,
    StructuralDomainPredicate, StructuralEstablishmentRoute, StructuralQualificationChange,
    TerminalIdentityTable, TerminalIdentityTableBuilder,
};

use crate::body::{DomainInstance, DomainSet, Policy, Qualification, ValueType};
use crate::publication::{identity, identity_at};
use crate::{Unserved, refuse};

/// A closed, predicate-free structural domain application from additive lowering.
pub(crate) struct NominalApplication {
    pub instance: DomainInstance,
    pub carrier: StructuralTypeId,
    pub subject: String,
    pub identity: String,
}

impl StructuralDomains {
    pub(crate) fn append_nominal(
        &mut self,
        diagnostic: MachineId,
        applications: &[NominalApplication],
        identities: &mut TerminalIdentityTableBuilder,
    ) -> Checked<()> {
        let mut last_semantic = self
            .declarations
            .iter()
            .map(|row| row.semantic_domain.get())
            .max()
            .unwrap_or(0);
        for application in applications {
            let invalid = || identity(diagnostic, "structural domain identity overflow");
            let id =
                StructuralDomainId::new(self.declarations.len() as u64 + 1).ok_or_else(invalid)?;
            last_semantic = last_semantic.checked_add(1).ok_or_else(invalid)?;
            self.declarations.push(StructuralDomainDeclaration {
                subject_identity: identities.intern(&application.subject),
                identity: identities.intern(&application.identity),
                carrier: application.carrier,
                id,
                semantic_domain: DomainSemanticId::new(last_semantic).ok_or_else(invalid)?,
                access_policy: None,
                establishment_routes: None,
                required_memberships: Some(Vec::new()),
                complete_predicate_theory: true,
                predicate: Some(StructuralDomainPredicate {
                    subject: crate::body::self_place().ok_or_else(invalid)?,
                    proposition: semantic_vocabulary::Proposition::Truth,
                }),
                content_projection: None,
                byte_predicate: None,
            });
            self.source_bindings
                .push((application.instance, application.carrier, id));
        }
        Ok(())
    }
}

/// Structural domain declarations paired with the source instance and type that
/// created each entry.
#[derive(Default)]
pub(crate) struct StructuralDomains {
    pub declarations: Vec<StructuralDomainDeclaration>,
    pub source_bindings: Vec<(DomainInstance, StructuralTypeId, StructuralDomainId)>,
}

pub(crate) fn domain_identity(
    typed: &crate::source_state::TypedTrees,
    sources: &[(source_text::SourceId, [u8; 32])],
    instance: DomainInstance,
    identities: &mut TerminalIdentityTableBuilder,
) -> Result<terminal_psi::TerminalIdentityIndex, &'static str> {
    let declaration = crate::declare::nominal(typed, sources, instance.declaration, identities)?;
    let exact = identities
        .text(declaration)
        .ok_or("domain application lost its retained declaration identity")?;
    let identity = typed.domain_application_identity(
        instance.declaration,
        instance.identity,
        exact,
        sources,
    )?;
    Ok(identities.intern(&identity))
}

/// Appends the access-plan evaluator's failure reason to `refusal`.
pub(crate) fn explain_policy_refusal(
    policy: &crate::source_state::domain::DomainAccessPolicy,
    mut refusal: terminal_check_tables::Refusal,
) -> terminal_check_tables::Refusal {
    let Err(reason) = policy.plan_without_supply() else {
        return refusal;
    };
    refusal.detail.push_str(": ");
    refusal.detail.push_str(reason);
    refusal
}

/// Binds evaluated domain access rules once callable declarations exist.
pub(crate) fn publish_access_plans(
    diagnostic: MachineId,
    source: &crate::read::Program<'_>,
    module: &mut terminal_psi::TerminalModule,
) -> Checked<()> {
    let foreign = |detail| identity(diagnostic, detail);
    let typed = source.typed;
    let mut identities = std::mem::take(&mut module.identities).into_builder();
    let result = (|| {
        let sources = match typed.symbols.toolchain_source_identities() {
            Ok(sources) => sources,
            Err(_) if identities.is_invocation_scoped() => &[],
            Err(_) => {
                return Err(foreign("access rules lost their source identity"));
            }
        };
        let domains = source
            .declared_domains
            .iter()
            .filter_map(|declared| {
                let ValueType::Record(carrier, _, _) = declared.carrier else {
                    return None;
                };
                let carrier_qualified = source.access_view_for_carrier(carrier).is_some()
                    || source.records.get(carrier).is_some_and(|record| {
                        record.authored_layout.is_some()
                            || matches!(
                                record.shape,
                                crate::StorageShape::ByteSequence(bytes) if bytes.is_shared_readable_view()
                            )
                    });
                Some((
                    declared.instance,
                    carrier,
                    carrier_qualified,
                    declared.schema_source(),
                ))
            })
            .chain(
                source
                    .byte_domains
                    .iter()
                    .map(|declared| (declared.source, declared.carrier, true, None)),
            );
        let mut structural_domain_index: Option<AccessPlanDomainIndex> = None;
        for (instance, carrier, byte_domain, scope) in domains {
            let definition = source.domain_theory_in_scope(diagnostic, instance, scope)?;
            let Some(policy) = &definition.access_policy else {
                continue;
            };
            // Domains with unevaluated access plans stay opaque with no issuer routes.
            let Ok(checked) = policy.plan_without_supply() else {
                continue;
            };
            if !checked.normalized.has_operation_rules()
                && typed
                    .closed_data_definition(definition.target_type)
                    .is_none()
            {
                continue;
            }
            let identity =
                domain_identity(typed, sources, instance, &mut identities).map_err(foreign)?;
            let identity = if byte_domain {
                let carrier_identity = module
                    .structural_type(carrier)
                    .ok_or_else(|| foreign("byte access rules lost their exact carrier"))?
                    .identity;
                crate::lower::places::byte_domain_identity(
                    &mut identities,
                    identity,
                    carrier_identity,
                )
                .map_err(foreign)?
            } else {
                identity
            };
            let domain_index =
                if module.types.structural_domains.len() > QUALIFICATION_INLINE_THRESHOLD {
                    let index = structural_domain_index.get_or_insert_with(|| {
                        AccessPlanDomainIndex::build(&module.types.structural_domains)
                    });
                    match index.lookup(&module.types.structural_domains, identity, carrier) {
                        AccessPlanDomainLookup::Unique(row_index) => row_index,
                        AccessPlanDomainLookup::Missing => {
                            return Err(foreign("access rules lost their exact declared domain"));
                        }
                        AccessPlanDomainLookup::Duplicate => {
                            return Err(foreign(
                                "access rules have more than one canonical domain owner",
                            ));
                        }
                    }
                } else {
                    let mut matches = module
                        .types
                        .structural_domains
                        .iter()
                        .enumerate()
                        .filter(|(_, row)| row.identity == identity && row.carrier == carrier);
                    let (row_index, _) = matches
                        .next()
                        .ok_or_else(|| foreign("access rules lost their exact declared domain"))?;
                    if matches.next().is_some() {
                        return Err(foreign(
                            "access rules have more than one canonical domain owner",
                        ));
                    }
                    row_index
                };
            if module.types.structural_domains[domain_index]
                .access_policy
                .is_some()
            {
                return Err(foreign(
                    "access rules have more than one canonical domain owner",
                ));
            }
            let subject = typed
                .data_application_definition(definition.target_type)
                .or_else(|| typed.closed_data_definition(definition.target_type))
                .ok_or_else(|| foreign("access rules have no exact subject declaration"))?;
            let authority = crate::source_state::reflection::construction::schema_query_authority(
                typed,
                definition.symbol,
                subject.symbol,
            )
            .map_err(|_| foreign("access rules lost their original query author"))?;
            if checked.normalized.schema.authority() != &authority {
                return Err(foreign(
                    "access rules changed their subject query's original visibility",
                ));
            }
            let region_carrier = source
                .access_view_for_carrier(carrier)
                .map_or(carrier, |view| view.layout_record);
            let regions = source.access_plan_regions(
                diagnostic,
                region_carrier,
                definition.target_type,
                &checked.normalized.schema,
                &mut identities,
            )?;
            let bound = bind_access_plan(
                typed,
                sources,
                &mut identities,
                &checked.normalized,
                &regions,
                &foreign,
            )?;
            module.types.structural_domains[domain_index].access_policy = Some(bound);
        }
        Ok(())
    })();
    module.identities = identities.build();
    result
}

fn bind_access_plan(
    typed: &crate::source_state::TypedTrees,
    sources: &[(source_text::SourceId, [u8; 32])],
    identities: &mut TerminalIdentityTableBuilder,
    normalized: &access_admission::AccessPlan,
    regions: &[(
        schema_reflection::SchemaNodeHandle,
        Option<Vec<terminal_psi::StructuralPathSegment>>,
    )],
    foreign: &impl Fn(&'static str) -> terminal_check_tables::Refusal,
) -> Checked<terminal_psi::StructuralDomainAccessPlan> {
    let mut requested = Vec::new();
    requested.extend(normalized.issuance.iter().flatten().cloned());
    for (_, callers) in normalized.readers.iter().chain(&normalized.writers) {
        requested.extend(callers.iter().cloned());
    }
    if requested.len() > 1 {
        if !requested.is_sorted() {
            requested.sort_unstable();
        }
        requested.dedup();
    }
    let bindings = crate::source_state::reflection::construction::callable_description_sources(
        typed, &requested,
    )
    .map_err(|_| foreign("access caller descriptions lost their exact source applications"))?;
    let mut callers = Vec::with_capacity(bindings.len());
    for (description, selected, _) in bindings {
        let route = crate::declare::access_caller_route(typed, sources, &selected, identities)
            .map_err(foreign)?;
        callers.push((description.clone(), route));
    }
    if callers.len() > 1 && !callers.is_sorted_by(|left, right| left.0 <= right.0) {
        callers.sort_unstable_by(|left, right| left.0.cmp(&right.0));
    }
    normalized.clone().try_bind(
        |node| {
            regions
                .binary_search_by_key(&node, |(node, _)| *node)
                .map(|index| regions[index].clone())
                .map_err(|_| foreign("access rule has no exact canonical region"))
        },
        |description| {
            callers
                .binary_search_by(|(candidate, _)| candidate.cmp(&description))
                .map(|index| callers[index].clone())
                .map_err(|_| foreign("access rule has no complete canonical caller"))
        },
    )
}

const QUALIFICATION_INLINE_THRESHOLD: usize = 16;

fn qualification_hash<K: std::hash::Hash + ?Sized>(key: &K) -> usize {
    use std::hash::BuildHasher;
    arena::BuildIndexHasher.hash_one(key) as usize
}

fn open_slot_capacity(entry_count: usize) -> usize {
    let required = entry_count
        .saturating_mul(2)
        .max(QUALIFICATION_INLINE_THRESHOLD * 2);
    required.next_power_of_two()
}

fn insert_open_slot(slots: &mut [Option<usize>], hash: usize, entry_index: usize) {
    let mask = slots.len() - 1;
    let mut slot_position = hash & mask;
    loop {
        if slots[slot_position].is_none() {
            slots[slot_position] = Some(entry_index);
            return;
        }
        slot_position = (slot_position + 1) & mask;
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum AccessPlanDomainLookup {
    Missing,
    Unique(usize),
    Duplicate,
}

struct AccessPlanDomainIndex {
    slots: Box<[Option<usize>]>,
}

impl AccessPlanDomainIndex {
    fn build(rows: &[StructuralDomainDeclaration]) -> Self {
        let mut slots = vec![None; open_slot_capacity(rows.len())].into_boxed_slice();
        for (row_index, row) in rows.iter().enumerate() {
            let hash = qualification_hash(&(row.identity, row.carrier));
            insert_open_slot(&mut slots, hash, row_index);
        }
        Self { slots }
    }

    fn lookup(
        &self,
        rows: &[StructuralDomainDeclaration],
        identity: terminal_psi::TerminalIdentityIndex,
        carrier: StructuralTypeId,
    ) -> AccessPlanDomainLookup {
        let mask = self.slots.len() - 1;
        let mut slot_position = qualification_hash(&(identity, carrier)) & mask;
        let mut found: Option<usize> = None;
        while let Some(row_index) = self.slots[slot_position] {
            let row = &rows[row_index];
            if row.identity == identity && row.carrier == carrier {
                if found.is_some() {
                    return AccessPlanDomainLookup::Duplicate;
                }
                found = Some(row_index);
            }
            slot_position = (slot_position + 1) & mask;
        }
        match found {
            Some(row_index) => AccessPlanDomainLookup::Unique(row_index),
            None => AccessPlanDomainLookup::Missing,
        }
    }
}

/// Lazy O(1) lookup index for mirroring scalar domains onto qualified
/// `PrimitiveScalar` storage records without rescanning `result.structural`,
/// `result.domains`, or `result.issuers`.
struct PrimitiveMirrorIndex {
    carrier_semantic_pairs: Vec<(StructuralTypeId, DomainSemanticId)>,
    pair_slots: Option<Box<[Option<usize>]>>,
    instance_by_scalar_domain: Vec<Option<DomainInstance>>,
    issuer_offsets: Vec<usize>,
    issuer_rows: Vec<(MachineId, u32)>,
}

impl PrimitiveMirrorIndex {
    fn build(
        structural: &[StructuralDomainDeclaration],
        domains: &[(DomainInstance, ScalarDomainId)],
        issuers: &[(MachineId, ScalarDomainId, u32)],
        scalar_domain_count: usize,
    ) -> Self {
        let mut carrier_semantic_pairs = Vec::with_capacity(structural.len());
        for row in structural {
            carrier_semantic_pairs.push((row.carrier, row.semantic_domain));
        }
        let pair_slots = if carrier_semantic_pairs.len() > QUALIFICATION_INLINE_THRESHOLD {
            let mut slots =
                vec![None; open_slot_capacity(carrier_semantic_pairs.len())].into_boxed_slice();
            for (entry_index, pair) in carrier_semantic_pairs.iter().enumerate() {
                insert_open_slot(&mut slots, qualification_hash(pair), entry_index);
            }
            Some(slots)
        } else {
            None
        };

        let table_len = scalar_domain_count.saturating_add(1);
        let mut instance_by_scalar_domain = vec![None; table_len];
        for &(instance, scalar_id) in domains {
            let slot = scalar_id.get() as usize;
            if slot < instance_by_scalar_domain.len() && instance_by_scalar_domain[slot].is_none() {
                instance_by_scalar_domain[slot] = Some(instance);
            }
        }

        let mut issuer_counts = vec![0usize; table_len];
        for &(_, scalar_id, _) in issuers {
            let slot = scalar_id.get() as usize;
            if slot < issuer_counts.len() {
                issuer_counts[slot] += 1;
            }
        }
        let mut issuer_offsets = Vec::with_capacity(table_len + 1);
        let mut running = 0usize;
        issuer_offsets.push(0);
        for count in issuer_counts {
            running += count;
            issuer_offsets.push(running);
        }
        let mut write_cursors = issuer_offsets[..table_len].to_vec();
        let mut issuer_rows = vec![
            (
                MachineId::new(1).expect("nonzero sentinel machine id"),
                0u32
            );
            running
        ];
        for &(body, scalar_id, ordinal) in issuers {
            let slot = scalar_id.get() as usize;
            if slot < write_cursors.len() {
                let write_index = write_cursors[slot];
                issuer_rows[write_index] = (body, ordinal);
                write_cursors[slot] = write_index + 1;
            }
        }

        Self {
            carrier_semantic_pairs,
            pair_slots,
            instance_by_scalar_domain,
            issuer_offsets,
            issuer_rows,
        }
    }

    fn contains_carrier_semantic(
        &self,
        carrier: StructuralTypeId,
        semantic_domain: DomainSemanticId,
    ) -> bool {
        let key = (carrier, semantic_domain);
        if let Some(slots) = &self.pair_slots {
            let mask = slots.len() - 1;
            let mut slot_position = qualification_hash(&key) & mask;
            while let Some(entry_index) = slots[slot_position] {
                if self.carrier_semantic_pairs[entry_index] == key {
                    return true;
                }
                slot_position = (slot_position + 1) & mask;
            }
            false
        } else {
            self.carrier_semantic_pairs.contains(&key)
        }
    }

    fn insert_carrier_semantic(
        &mut self,
        carrier: StructuralTypeId,
        semantic_domain: DomainSemanticId,
    ) {
        let key = (carrier, semantic_domain);
        let entry_index = self.carrier_semantic_pairs.len();
        self.carrier_semantic_pairs.push(key);
        if let Some(slots) = &mut self.pair_slots {
            if self.carrier_semantic_pairs.len() * 2 >= slots.len() {
                let mut rebuilt = vec![None; open_slot_capacity(self.carrier_semantic_pairs.len())]
                    .into_boxed_slice();
                for (row_index, pair) in self.carrier_semantic_pairs.iter().enumerate() {
                    insert_open_slot(&mut rebuilt, qualification_hash(pair), row_index);
                }
                *slots = rebuilt;
            } else {
                insert_open_slot(slots, qualification_hash(&key), entry_index);
            }
        } else if self.carrier_semantic_pairs.len() > QUALIFICATION_INLINE_THRESHOLD {
            let mut slots = vec![None; open_slot_capacity(self.carrier_semantic_pairs.len())]
                .into_boxed_slice();
            for (row_index, pair) in self.carrier_semantic_pairs.iter().enumerate() {
                insert_open_slot(&mut slots, qualification_hash(pair), row_index);
            }
            self.pair_slots = Some(slots);
        }
    }

    fn instance_for_scalar_domain(&self, scalar_id: ScalarDomainId) -> Option<DomainInstance> {
        self.instance_by_scalar_domain
            .get(scalar_id.get() as usize)
            .copied()
            .flatten()
    }

    fn issuers_for_scalar_domain(&self, scalar_id: ScalarDomainId) -> &[(MachineId, u32)] {
        let slot = scalar_id.get() as usize;
        if slot + 1 >= self.issuer_offsets.len() {
            return &[];
        }
        &self.issuer_rows[self.issuer_offsets[slot]..self.issuer_offsets[slot + 1]]
    }
}

fn ensure_open_slots(
    slots: &mut Vec<Option<usize>>,
    entry_count: usize,
    hash_entry: impl Fn(usize) -> usize,
) {
    if entry_count <= QUALIFICATION_INLINE_THRESHOLD {
        return;
    }
    if slots.is_empty() {
        let capacity = open_slot_capacity(entry_count);
        *slots = vec![None; capacity];
        for entry_index in 0..entry_count {
            insert_open_slot(slots, hash_entry(entry_index), entry_index);
        }
        return;
    }
    if entry_count.saturating_mul(4) >= slots.len().saturating_mul(3) {
        let capacity = (slots.len().saturating_mul(2)).max(open_slot_capacity(entry_count));
        *slots = vec![None; capacity];
        for entry_index in 0..entry_count {
            insert_open_slot(slots, hash_entry(entry_index), entry_index);
        }
        return;
    }
    let last_entry_index = entry_count - 1;
    insert_open_slot(slots, hash_entry(last_entry_index), last_entry_index);
}

#[derive(Default)]
pub(crate) struct Qualifications {
    pub catalog: ScalarQualificationCatalog,
    pub identities: TerminalIdentityTableBuilder,
    pub domain_sources: arena::IdTable<DomainSemanticId, DomainSource>,
    last_semantic_domain: u64,
    domains: Vec<(DomainInstance, ScalarDomainId)>,
    domain_slots: Vec<Option<usize>>,
    policies: Vec<(ScalarType, Policy, ScalarDomainId)>,
    issuers: Vec<(MachineId, ScalarDomainId, u32)>,
    issuer_slots: Vec<Option<usize>>,
    /// Structural domain catalog in ID order.
    pub structural: Vec<StructuralDomainDeclaration>,
    /// Used record domains keyed by source instance and structural type.
    structural_domains: Vec<(DomainInstance, StructuralTypeId, StructuralDomainId)>,
    structural_domain_slots: Vec<Option<usize>>,
    structural_issuers: Vec<(MachineId, StructuralDomainId, u32)>,
    structural_issuer_slots: Vec<Option<usize>>,
    scalar_set_slots: Vec<Option<usize>>,
    /// Explicit structural casts in machine and edge order.
    pub structural_changes: Vec<StructuralQualificationChange>,
}

struct EstablishmentRoutes {
    routes: Vec<StructuralEstablishmentRoute>,
    issuers: Vec<(MachineId, u32)>,
}

/// Builds a domain's sorted issuer routes and maps each authorized machine to
/// its route ordinal. `None` allows anyone; `Some([])` allows nobody. Shared by
/// scalar and record domains.
fn establishment_routes(
    diagnostic: MachineId,
    typed: &crate::source_state::TypedTrees,
    source: &crate::read::Program<'_>,
    sources: &[(source_text::SourceId, [u8; 32])],
    builder: &mut TerminalIdentityTableBuilder,
    definition: &crate::source_state::domain::DomainDefinition,
) -> Checked<Option<EstablishmentRoutes>> {
    let foreign = |detail| identity(diagnostic, detail);
    let routes = match definition.issuance() {
        crate::source_state::domain::DomainIssuance::Unrestricted => return Ok(None),
        crate::source_state::domain::DomainIssuance::Planned(policy) => {
            return Err(explain_policy_refusal(
                policy,
                refuse(
                    diagnostic,
                    Construct::Machine,
                    Unserved::Declaration("domain access plan has no closed issuance declaration"),
                ),
            ));
        }
        crate::source_state::domain::DomainIssuance::Only(routes) => routes,
    };
    if routes.is_empty() {
        return Ok(Some(EstablishmentRoutes {
            routes: Vec::new(),
            issuers: Vec::new(),
        }));
    }
    let mut retained = Vec::with_capacity(routes.len());
    let mut issuers = Vec::new();
    for route in routes {
        let ordinal =
            u32::try_from(retained.len()).map_err(|_| foreign("domain issuer ordinal overflow"))?;
        match route {
            source_declarations::DomainEstablishmentRoute::ExactMachine { machine } => {
                for (body, symbol) in source.symbols.iter() {
                    // Match both the template itself and its specializations (nested
                    // bodies keep their own template).
                    if symbol == machine
                        || typed
                            .executable_application_template(*symbol)
                            .map_err(foreign)?
                            == Some(*machine)
                    {
                        issuers.push((body, ordinal));
                    }
                }
                let declaration =
                    crate::declare::semantic_identity(typed, *machine, builder).map_err(foreign)?;
                let machine = typed
                    .machine_by_symbol(*machine)
                    .ok_or_else(|| foreign("domain issuer has no declaration"))?;
                let callable = typed
                    .machine_callable_identity_text(machine)
                    .filter(|text| !text.is_empty())
                    .ok_or_else(|| foreign("domain issuer has no callable identity"))?;
                retained.push(StructuralEstablishmentRoute::ExactMachine {
                    declaration: NominalDeclarationIdentity::new(declaration),
                    machine_identity: builder.intern(&callable),
                });
            }
            source_declarations::DomainEstablishmentRoute::CheckedRequirement {
                trait_definition,
                requirement,
            }
            | source_declarations::DomainEstablishmentRoute::BoundaryRequirement {
                boundary_trait: trait_definition,
                requirement,
            } => {
                let boundary = matches!(
                    route,
                    source_declarations::DomainEstablishmentRoute::BoundaryRequirement { .. }
                );
                let (owner, declared) = typed
                    .trait_machine_signature(*requirement)
                    .filter(|(owner, _)| {
                        owner.symbol == *trait_definition && owner.is_boundary == boundary
                    })
                    .ok_or_else(|| {
                        foreign("domain route lost its exact requirement declaration")
                    })?;
                let callable = typed.trait_requirement_callable_identity_text(owner, declared);
                if callable.is_empty() {
                    return Err(foreign("domain requirement has no callable identity"));
                }
                let declaration = NominalDeclarationIdentity::new(
                    crate::declare::nominal(typed, sources, *requirement, builder)
                        .map_err(foreign)?,
                );
                let requirement_identity = builder.intern(&callable);
                if boundary {
                    for row in &source.supplied {
                        let req_template = typed
                            .closed_requirement_application(row.requirement)
                            .map_or(row.requirement, |closed| closed.template);
                        if req_template == *requirement {
                            issuers.push((row.machine, ordinal));
                        }
                    }
                    if let Some((witness_machine, witness_req)) =
                        source.witness_boundary_requirement
                    {
                        let req_template = typed
                            .closed_requirement_application(witness_req)
                            .map_or(witness_req, |closed| closed.template);
                        if req_template == *requirement
                            && !issuers
                                .iter()
                                .any(|(existing, _)| *existing == witness_machine)
                        {
                            issuers.push((witness_machine, ordinal));
                        }
                    }
                }
                for (body, symbol) in source.symbols.iter() {
                    let template = typed
                        .executable_application_template(*symbol)
                        .map_err(foreign)?
                        .unwrap_or(*symbol);
                    if typed.machine_declares_requirement(template, *trait_definition, *requirement)
                        && (!boundary || !issuers.iter().any(|(existing, _)| *existing == body))
                    {
                        issuers.push((body, ordinal));
                    }
                }
                retained.push(if boundary {
                    StructuralEstablishmentRoute::BoundaryRequirement {
                        declaration,
                        requirement_identity,
                    }
                } else {
                    StructuralEstablishmentRoute::CheckedRequirement {
                        declaration,
                        requirement_identity,
                    }
                });
            }
        }
    }
    if retained.len() <= 1 {
        return Ok(Some(EstablishmentRoutes {
            routes: retained,
            issuers,
        }));
    }
    let mut ordered: Vec<_> = retained.into_iter().enumerate().collect();
    if !ordered.is_sorted_by(|(_, left), (_, right)| left <= right) {
        ordered.sort_unstable_by(|(_, left), (_, right)| left.cmp(right));
    }
    if ordered.windows(2).any(|pair| pair[0].1 == pair[1].1) {
        return Err(foreign("domain repeats an establishment route"));
    }
    let mut remap = vec![u32::MAX; ordered.len()];
    for (new_position, &(original, _)) in ordered.iter().enumerate() {
        remap[original] =
            u32::try_from(new_position).map_err(|_| foreign("domain issuer ordinal overflow"))?;
    }
    for (_, ordinal) in &mut issuers {
        let mapped = remap
            .get(*ordinal as usize)
            .copied()
            .filter(|&slot| slot != u32::MAX)
            .ok_or_else(|| foreign("domain issuer order lost its route"))?;
        *ordinal = mapped;
    }
    Ok(Some(EstablishmentRoutes {
        routes: ordered.into_iter().map(|(_, route)| route).collect(),
        issuers,
    }))
}

/// A concrete predicate application from the additive type references.
pub(crate) struct ScalarApplication {
    pub instance: DomainInstance,
    pub name: String,
    pub arguments: Vec<u64>,
    pub carrier: ScalarType,
    pub clauses: Vec<semantic_vocabulary::Proposition>,
}

impl ScalarApplication {
    pub(crate) fn label(&self) -> String {
        let mut label = self.name.clone();
        if !self.arguments.is_empty() {
            let arguments = self
                .arguments
                .iter()
                .map(u64::to_string)
                .collect::<Vec<_>>();
            label.push_str(&format!("<{}>", arguments.join(", ")));
        }
        label
    }
}

impl Qualifications {
    pub(crate) fn declare_applications(
        &mut self,
        machine: MachineId,
        applications: &[ScalarApplication],
    ) -> Checked<()> {
        for application in applications {
            let foreign = |detail| identity(machine, detail);
            let semantic_domain = self.next_semantic_domain(&foreign)?;
            let id = ScalarDomainId::new(self.catalog.domains.len() as u64 + 1)
                .ok_or_else(|| foreign("scalar domain identity overflow"))?;
            let label = application.label();
            let proposition = match application.clauses.as_slice() {
                [] => return Err(foreign("scalar application has no predicate")),
                [single] => single.clone(),
                clauses => semantic_vocabulary::Proposition::Conjunction(clauses.to_vec()),
            };
            self.catalog.domains.push(ScalarDomainDeclaration {
                id,
                semantic_domain,
                identity: self.identities.intern(&label),
                carrier: application.carrier,
                predicate: Some(ScalarDomainPredicate {
                    subject: semantic_vocabulary::ValueId::new(1).expect("domain subject"),
                    proposition,
                }),
                required_memberships: Some(Vec::new()),
                establishment_routes: None,
                access_policy: None,
            });
            self.push_scalar_domain(application.instance, id);
            let source = self.domain_sources.push(DomainSource {
                application: application.instance,
                label,
            });
            if source != semantic_domain {
                return Err(foreign("scalar application source identity mismatch"));
            }
        }
        Ok(())
    }

    fn scalar_domain_row(&self, id: ScalarDomainId) -> Option<&ScalarDomainDeclaration> {
        if let Some(index) = id
            .get()
            .checked_sub(1)
            .and_then(|v| usize::try_from(v).ok())
            && let Some(row) = self.catalog.domains.get(index)
            && row.id == id
        {
            return Some(row);
        }
        self.catalog
            .domains
            .binary_search_by_key(&id, |row| row.id)
            .ok()
            .map(|index| &self.catalog.domains[index])
    }

    fn structural_domain_row(
        &self,
        id: StructuralDomainId,
    ) -> Option<&StructuralDomainDeclaration> {
        if let Some(index) = id
            .get()
            .checked_sub(1)
            .and_then(|v| usize::try_from(v).ok())
            && let Some(row) = self.structural.get(index)
            && row.id == id
        {
            return Some(row);
        }
        self.structural
            .binary_search_by_key(&id, |row| row.id)
            .ok()
            .map(|index| &self.structural[index])
    }

    fn scalar_set_row(&self, set: ScalarQualificationSetId) -> Option<&ScalarQualificationSet> {
        if let Some(index) = set
            .get()
            .checked_sub(1)
            .and_then(|v| usize::try_from(v).ok())
            && let Some(row) = self.catalog.sets.get(index)
            && row.id == set
        {
            return Some(row);
        }
        self.catalog
            .sets
            .binary_search_by_key(&set, |row| row.id)
            .ok()
            .map(|index| &self.catalog.sets[index])
    }

    fn push_scalar_domain(&mut self, instance: DomainInstance, id: ScalarDomainId) {
        self.domains.push((instance, id));
        let domains = &self.domains;
        ensure_open_slots(&mut self.domain_slots, domains.len(), |entry_index| {
            qualification_hash(&domains[entry_index].0)
        });
    }

    fn push_structural_domain(
        &mut self,
        instance: DomainInstance,
        carrier: StructuralTypeId,
        id: StructuralDomainId,
    ) {
        self.structural_domains.push((instance, carrier, id));
        let structural_domains = &self.structural_domains;
        ensure_open_slots(
            &mut self.structural_domain_slots,
            structural_domains.len(),
            |entry_index| {
                let (declared, actual, _) = structural_domains[entry_index];
                qualification_hash(&(declared, actual))
            },
        );
    }

    fn push_scalar_issuer(&mut self, machine: MachineId, domain: ScalarDomainId, route: u32) {
        self.issuers.push((machine, domain, route));
        let issuers = &self.issuers;
        ensure_open_slots(&mut self.issuer_slots, issuers.len(), |entry_index| {
            let (issuer_machine, declared, _) = issuers[entry_index];
            qualification_hash(&(issuer_machine, declared))
        });
    }

    fn push_structural_issuer(
        &mut self,
        machine: MachineId,
        domain: StructuralDomainId,
        route: u32,
    ) {
        self.structural_issuers.push((machine, domain, route));
        let structural_issuers = &self.structural_issuers;
        ensure_open_slots(
            &mut self.structural_issuer_slots,
            structural_issuers.len(),
            |entry_index| {
                let (issuer_machine, declared, _) = structural_issuers[entry_index];
                qualification_hash(&(issuer_machine, declared))
            },
        );
    }

    fn find_scalar_issuer_route(&self, machine: MachineId, domain: ScalarDomainId) -> Option<u32> {
        if self.issuer_slots.is_empty() {
            return self
                .issuers
                .iter()
                .find(|(issuer, declared, _)| *issuer == machine && *declared == domain)
                .map(|(_, _, route)| *route);
        }
        let mask = self.issuer_slots.len() - 1;
        let mut slot_position = qualification_hash(&(machine, domain)) & mask;
        loop {
            let entry_index = self.issuer_slots[slot_position]?;
            let (issuer, declared, route) = self.issuers[entry_index];
            if issuer == machine && declared == domain {
                return Some(route);
            }
            slot_position = (slot_position + 1) & mask;
        }
    }

    fn find_structural_issuer_route(
        &self,
        machine: MachineId,
        domain: StructuralDomainId,
    ) -> Option<u32> {
        if self.structural_issuer_slots.is_empty() {
            return self
                .structural_issuers
                .iter()
                .find(|(issuer, declared, _)| *issuer == machine && *declared == domain)
                .map(|(_, _, route)| *route);
        }
        let mask = self.structural_issuer_slots.len() - 1;
        let mut slot_position = qualification_hash(&(machine, domain)) & mask;
        loop {
            let entry_index = self.structural_issuer_slots[slot_position]?;
            let (issuer, declared, route) = self.structural_issuers[entry_index];
            if issuer == machine && declared == domain {
                return Some(route);
            }
            slot_position = (slot_position + 1) & mask;
        }
    }

    fn find_scalar_set_id(&self, resolved: &[ScalarDomainId]) -> Option<ScalarQualificationSetId> {
        if self.scalar_set_slots.is_empty() {
            return self
                .catalog
                .sets
                .iter()
                .find(|set| set.domains.as_slice() == resolved)
                .map(|set| set.id);
        }
        let mask = self.scalar_set_slots.len() - 1;
        let mut slot_position = qualification_hash(resolved) & mask;
        loop {
            let entry_index = self.scalar_set_slots[slot_position]?;
            let set = &self.catalog.sets[entry_index];
            if set.domains.as_slice() == resolved {
                return Some(set.id);
            }
            slot_position = (slot_position + 1) & mask;
        }
    }

    pub(crate) fn scalar_domain_id(&self, instance: DomainInstance) -> Option<ScalarDomainId> {
        if self.domain_slots.is_empty() {
            return self
                .domains
                .iter()
                .find(|(declared, _)| *declared == instance)
                .map(|(_, id)| *id);
        }
        let mask = self.domain_slots.len() - 1;
        let mut slot_position = qualification_hash(&instance) & mask;
        loop {
            let entry_index = self.domain_slots[slot_position]?;
            let (declared, id) = self.domains[entry_index];
            if declared == instance {
                return Some(id);
            }
            slot_position = (slot_position + 1) & mask;
        }
    }

    /// Returns the module domain ID for `instance` on `carrier`.
    pub(crate) fn structural_domain_id(
        &self,
        instance: DomainInstance,
        carrier: StructuralTypeId,
    ) -> Option<StructuralDomainId> {
        if self.structural_domain_slots.is_empty() {
            return self
                .structural_domains
                .iter()
                .find(|(declared, actual, _)| *declared == instance && *actual == carrier)
                .map(|(_, _, id)| *id);
        }
        let mask = self.structural_domain_slots.len() - 1;
        let mut slot_position = qualification_hash(&(instance, carrier)) & mask;
        loop {
            let entry_index = self.structural_domain_slots[slot_position]?;
            let (declared, actual, id) = self.structural_domains[entry_index];
            if declared == instance && actual == carrier {
                return Some(id);
            }
            slot_position = (slot_position + 1) & mask;
        }
    }

    fn semantic_domain_on(
        &self,
        carrier: ValueType,
        instance: DomainInstance,
    ) -> Option<DomainSemanticId> {
        match carrier {
            ValueType::Scalar(carrier, _) => {
                if self.domain_slots.is_empty() {
                    return self
                        .domains
                        .iter()
                        .filter(|(source, _)| *source == instance)
                        .find_map(|(_, id)| {
                            self.scalar_domain_row(*id)
                                .filter(|row| row.carrier == carrier)
                        })
                        .map(|row| row.semantic_domain);
                }
                let mask = self.domain_slots.len() - 1;
                let mut slot_position = qualification_hash(&instance) & mask;
                loop {
                    let entry_index = self.domain_slots[slot_position]?;
                    let (declared, id) = self.domains[entry_index];
                    if declared == instance
                        && let Some(row) = self
                            .scalar_domain_row(id)
                            .filter(|row| row.carrier == carrier)
                    {
                        return Some(row.semantic_domain);
                    }
                    slot_position = (slot_position + 1) & mask;
                }
            }
            ValueType::Record(carrier, ..) => {
                let id = self.structural_domain_id(instance, carrier)?;
                self.structural_domain_row(id)
                    .map(|row| row.semantic_domain)
            }
            ValueType::Rigid(_) => None,
        }
    }

    pub fn runtime_membership(
        &self,
        machine: MachineId,
        membership: &crate::body::RuntimeMembership,
    ) -> Checked<terminal_psi::RuntimeDomainMembership> {
        use crate::body::RuntimeMembershipSubject;
        Ok(match &membership.subject {
            RuntimeMembershipSubject::Scalar(subject) => {
                let domain = self.scalar_domain_id(membership.domain).ok_or_else(|| {
                    identity(machine, "runtime scalar membership lost its exact domain")
                })?;
                terminal_psi::RuntimeDomainMembership::Scalar {
                    subject: subject.clone(),
                    domain,
                }
            }
            RuntimeMembershipSubject::Structural {
                root,
                path,
                version,
                carrier,
            } => {
                let domain = self
                    .structural_domain_id(membership.domain, *carrier)
                    .ok_or_else(|| {
                        identity(
                            machine,
                            "runtime structural membership lost its exact domain and carrier",
                        )
                    })?;
                terminal_psi::RuntimeDomainMembership::Structural {
                    root: *root,
                    path: path.clone(),
                    version: *version,
                    domain,
                }
            }
        })
    }

    pub fn declare(
        diagnostic: MachineId,
        source: Option<&crate::read::Program<'_>>,
        identities: TerminalIdentityTable,
        structural: StructuralDomains,
        plain_primitives: &[(ScalarType, StructuralTypeId)],
    ) -> Checked<Self> {
        let mut result = Self {
            identities: identities.into_builder(),
            last_semantic_domain: structural
                .declarations
                .iter()
                .map(|domain| domain.semantic_domain.get())
                .max()
                .unwrap_or(0),
            structural: structural.declarations,
            structural_domains: structural.source_bindings,
            ..Self::default()
        };
        let initial_structural_domains = &result.structural_domains;
        ensure_open_slots(
            &mut result.structural_domain_slots,
            initial_structural_domains.len(),
            |entry_index| {
                let (declared, actual, _) = initial_structural_domains[entry_index];
                qualification_hash(&(declared, actual))
            },
        );
        let Some(source) = source else {
            return Ok(result);
        };
        let typed = source.typed;
        let sources = match typed.symbols.toolchain_source_identities() {
            Ok(sources) => sources,
            // Invocation-local identities do not need portable source hashes.
            Err(_) if result.identities.is_invocation_scoped() => &[],
            Err(detail) => {
                return Err(identity(
                    diagnostic,
                    format!("scalar domain source identity: {detail}"),
                ));
            }
        };
        let foreign = |detail| identity(diagnostic, detail);
        let unavailable = |detail| {
            refuse(
                diagnostic,
                Construct::Machine,
                Unserved::Declaration(detail),
            )
        };
        // Assign one semantic ID per logical domain even when multiple descriptor
        // types use it; each type still keeps its own declaration.
        let mut structural_instances: Vec<_> = source
            .declared_domains
            .iter()
            .filter(|declared| matches!(declared.carrier, ValueType::Record(..)))
            .map(|declared| declared.instance.coordinates())
            .collect();
        if structural_instances.len() > 1 {
            if !structural_instances.is_sorted() {
                structural_instances.sort_unstable();
            }
            structural_instances.dedup();
        }
        let mut structural_semantics: Vec<_> = structural_instances
            .into_iter()
            .map(|instance| (instance, None))
            .collect();
        // Keep byte-descriptor domains declared before this pass.
        let mut applications = result
            .structural_domains
            .iter()
            .map(|&(application, _, id)| {
                let row = result
                    .structural
                    .binary_search_by_key(&id, |row| row.id)
                    .map_err(|_| foreign("byte domain lost its declaration"))?;
                Ok((result.structural[row].semantic_domain, application))
            })
            .collect::<Checked<Vec<_>>>()?;
        if applications.len() > 1 {
            if !applications.is_sorted_by_key(|(id, _)| *id) {
                applications.sort_unstable_by_key(|(id, _)| *id);
            }
            applications.dedup();
        }

        for declared in &source.declared_domains {
            let symbol = declared.instance;
            // Base carrier domains (including aliases) are declared before `declared`.
            let mut required_memberships = declared
                .required_memberships
                .members()
                .map(|required| {
                    result
                        .semantic_domain_on(declared.carrier, required)
                        .ok_or_else(|| foreign("domain carrier lost a required membership"))
                })
                .collect::<Checked<Vec<_>>>()?;
            if required_memberships.len() > 1 && !required_memberships.is_sorted() {
                required_memberships.sort_unstable();
            }
            let carrier = match declared.carrier {
                ValueType::Scalar(carrier, _) => carrier,
                ValueType::Record(_, _, _) => {
                    let position = structural_semantics
                        .binary_search_by_key(&symbol.coordinates(), |(instance, _)| *instance)
                        .map_err(|_| {
                            foreign("structural domain lost its prepared semantic identity")
                        })?;
                    let semantic_domain = match structural_semantics[position].1 {
                        Some(id) => id,
                        None => {
                            let id = result.next_semantic_domain(&foreign)?;
                            structural_semantics[position].1 = Some(id);
                            applications.push((id, symbol));
                            id
                        }
                    };
                    result.declare_structural(
                        diagnostic,
                        source,
                        sources,
                        declared,
                        semantic_domain,
                        required_memberships,
                    )?;
                    continue;
                }
                ValueType::Rigid(_) => {
                    return Err(unavailable("domain retains an unresolved carrier"));
                }
            };
            let semantic_domain = result.next_semantic_domain(&foreign)?;
            applications.push((semantic_domain, symbol));
            let builder = &mut result.identities;
            let id = ScalarDomainId::new(result.catalog.domains.len() as u64 + 1)
                .ok_or_else(|| foreign("scalar domain identity overflow"))?;
            let definition =
                source.domain_theory_in_scope(diagnostic, symbol, declared.schema_source())?;
            let access_policy = match definition
                .access_policy
                .as_ref()
                .and_then(|policy| policy.plan_without_supply().ok())
            {
                Some(checked) if checked.normalized.has_operation_rules() => {
                    let subject =
                        crate::source_state::reflection::construction::schema_subject_symbol(
                            typed,
                            definition.target_type,
                        )
                        .map_err(|_| foreign("access rules have no exact subject declaration"))?;
                    let authority =
                        crate::source_state::reflection::construction::schema_query_authority(
                            typed,
                            definition.symbol,
                            subject,
                        )
                        .map_err(|_| foreign("access rules lost their original query author"))?;
                    if checked.normalized.schema.authority() != &authority {
                        return Err(foreign(
                            "access rules changed their subject query's original visibility",
                        ));
                    }
                    let regions = vec![(checked.normalized.schema.root(), Some(Vec::new()))];
                    Some(bind_access_plan(
                        typed,
                        sources,
                        builder,
                        &checked.normalized,
                        &regions,
                        &foreign,
                    )?)
                }
                _ => None,
            };
            let identity = domain_identity(typed, sources, symbol, builder).map_err(foreign)?;
            let mut predicate =
                declared
                    .predicate
                    .clone()
                    .map(|proposition| ScalarDomainPredicate {
                        subject: semantic_vocabulary::ValueId::new(1).expect("one is a subject"),
                        proposition,
                    });
            let (establishment_routes, scalar_issuers) = match establishment_routes(
                diagnostic, typed, source, sources, builder, definition,
            )? {
                None => (None, Vec::new()),
                Some(EstablishmentRoutes { routes, issuers }) => {
                    for &(body, ordinal) in &issuers {
                        result.push_scalar_issuer(body, id, ordinal);
                    }
                    (Some(routes), issuers)
                }
            };
            if predicate.is_none()
                && (establishment_routes
                    .as_ref()
                    .is_some_and(|routes| !routes.is_empty())
                    || (declared.complete_predicate_theory && !required_memberships.is_empty()))
            {
                predicate = Some(ScalarDomainPredicate {
                    subject: semantic_vocabulary::ValueId::new(1).expect("one is a subject"),
                    proposition: semantic_vocabulary::Proposition::Truth,
                });
            }
            let primitive_predicate = if let Some(scalar_predicate) = &predicate {
                let subject = crate::body::self_place()
                    .ok_or_else(|| foreign("primitive domain subject identity"))?;
                if scalar_predicate.proposition == semantic_vocabulary::Proposition::Truth {
                    Some(StructuralDomainPredicate {
                        subject,
                        proposition: semantic_vocabulary::Proposition::Truth,
                    })
                } else if matches!(carrier, ScalarType::Callable(_)) {
                    None
                } else {
                    let proposition = terminal_semantics::lift_scalar_predicate_to_primitive_place(
                        carrier,
                        scalar_predicate.subject,
                        subject,
                        &scalar_predicate.proposition,
                    )
                    .map_err(&unavailable)?;
                    Some(StructuralDomainPredicate {
                        subject,
                        proposition,
                    })
                }
            } else if declared.complete_predicate_theory {
                Some(StructuralDomainPredicate {
                    subject: crate::body::self_place()
                        .ok_or_else(|| foreign("primitive domain subject identity"))?,
                    proposition: semantic_vocabulary::Proposition::Truth,
                })
            } else {
                None
            };
            let subject_identity = if plain_primitives.iter().any(|&(c, _)| c == carrier) {
                let text = typed.normalized_type_identity_text(definition.target_type);
                if text.is_empty() {
                    return Err(foreign("scalar domain lost its subject type identity"));
                }
                Some(result.identities.intern(&text))
            } else {
                None
            };
            result.catalog.domains.push(ScalarDomainDeclaration {
                required_memberships: Some(required_memberships.clone()),
                predicate,
                id,
                semantic_domain,
                identity,
                carrier,
                establishment_routes: establishment_routes.clone(),
                access_policy: access_policy.clone(),
            });
            result.push_scalar_domain(symbol, id);
            for &(primitive_scalar, primitive_carrier) in plain_primitives {
                if primitive_scalar != carrier {
                    continue;
                }
                let struct_id = StructuralDomainId::new(result.structural.len() as u64 + 1)
                    .ok_or_else(|| foreign("primitive domain identity overflow"))?;
                for &(body, ordinal) in &scalar_issuers {
                    result.push_structural_issuer(body, struct_id, ordinal);
                }
                result.structural.push(StructuralDomainDeclaration {
                    subject_identity: subject_identity
                        .expect("primitive carrier subject identity was interned"),
                    access_policy: access_policy.clone(),
                    required_memberships: Some(required_memberships.clone()),
                    complete_predicate_theory: declared.complete_predicate_theory,
                    predicate: primitive_predicate.clone(),
                    id: struct_id,
                    semantic_domain,
                    identity,
                    carrier: primitive_carrier,
                    content_projection: None,
                    byte_predicate: None,
                    establishment_routes: establishment_routes.clone(),
                });
                result.push_structural_domain(symbol, primitive_carrier, struct_id);
            }
        }
        // Mirror scalar domains onto qualified `PrimitiveScalar` storage types
        // so `EstablishPrimitiveLocal` and storage checks see the same predicates,
        // routes, and access policy.
        let mut needed = Vec::new();
        let mut needed_seen: arena::IdSet<ScalarDomainId> = arena::IdSet::new();
        let mut mirror_index: Option<PrimitiveMirrorIndex> = None;
        for (carrier, record) in source.records.iter() {
            let crate::StorageShape::PrimitiveScalar {
                scalar_type,
                qualification,
            } = record.shape
            else {
                continue;
            };
            if qualification.domains.is_empty() {
                continue;
            }
            let mirror_index = mirror_index.get_or_insert_with(|| {
                PrimitiveMirrorIndex::build(
                    &result.structural,
                    &result.domains,
                    &result.issuers,
                    result.catalog.domains.len(),
                )
            });
            let carrier_identity = result.identities.intern(&record.identity);
            for &previous_id in &needed {
                needed_seen.remove(previous_id);
            }
            needed.clear();
            for symbol in qualification.domains.members() {
                let Some(scalar_id) = result.scalar_domain_id(symbol) else {
                    return Err(foreign(
                        "primitive scalar storage lost its scalar domain declaration",
                    ));
                };
                let scalar_row = result.scalar_domain_row(scalar_id).ok_or_else(|| {
                    foreign("primitive scalar storage lost its scalar domain row")
                })?;
                let closure = scalar_row
                    .required_domain_closure(&result.catalog.domains)
                    .ok_or_else(|| {
                        foreign("primitive scalar storage lost its required domain closure")
                    })?;
                for node in closure {
                    if needed_seen.insert(node.id) {
                        needed.push(node.id);
                    }
                }
            }
            for &scalar_id in &needed {
                let scalar_row = result
                    .scalar_domain_row(scalar_id)
                    .cloned()
                    .ok_or_else(|| {
                        foreign("primitive scalar storage lost its scalar domain row")
                    })?;
                if scalar_row.carrier != scalar_type {
                    return Err(foreign(
                        "primitive scalar storage has a different scalar carrier",
                    ));
                }
                if mirror_index.contains_carrier_semantic(carrier, scalar_row.semantic_domain) {
                    continue;
                }
                let id = StructuralDomainId::new(result.structural.len() as u64 + 1)
                    .ok_or_else(|| foreign("primitive scalar domain identity overflow"))?;
                let identity = crate::lower::places::byte_domain_identity(
                    &mut result.identities,
                    scalar_row.identity,
                    carrier_identity,
                )
                .map_err(foreign)?;
                let subject = crate::body::self_place()
                    .ok_or_else(|| foreign("primitive scalar domain subject identity"))?;
                let proposition = match &scalar_row.predicate {
                    Some(predicate) => {
                        terminal_semantics::lift_scalar_predicate_to_primitive_place(
                            scalar_type,
                            predicate.subject,
                            subject,
                            &predicate.proposition,
                        )
                        .map_err(|_| {
                            unavailable("primitive scalar domain predicate could not be lifted")
                        })?
                    }
                    None if scalar_row.establishment_routes.is_none()
                        && scalar_row.has_no_required_memberships() =>
                    {
                        semantic_vocabulary::Proposition::Truth
                    }
                    None => {
                        return Err(unavailable(
                            "primitive scalar domain has no complete predicate theory",
                        ));
                    }
                };
                result.structural.push(StructuralDomainDeclaration {
                    subject_identity: carrier_identity,
                    access_policy: scalar_row.access_policy.clone(),
                    required_memberships: scalar_row.required_memberships.clone(),
                    complete_predicate_theory: true,
                    predicate: Some(StructuralDomainPredicate {
                        subject,
                        proposition,
                    }),
                    id,
                    semantic_domain: scalar_row.semantic_domain,
                    identity,
                    carrier,
                    content_projection: None,
                    byte_predicate: None,
                    establishment_routes: scalar_row.establishment_routes.clone(),
                });
                mirror_index.insert_carrier_semantic(carrier, scalar_row.semantic_domain);
                if let Some(instance) = mirror_index.instance_for_scalar_domain(scalar_id) {
                    result.push_structural_domain(instance, carrier, id);
                }
                for &(body, ordinal) in mirror_index.issuers_for_scalar_domain(scalar_id) {
                    result.push_structural_issuer(body, id, ordinal);
                }
            }
        }
        result.domain_sources =
            arena::IdTable::from_rows(applications.into_iter().map(|(id, application)| {
                (
                    id,
                    DomainSource {
                        application,
                        label: source.domain_named(application),
                    },
                )
            }))
            .map_err(|_| foreign("domain source identities are not dense"))?;
        Ok(result)
    }

    /// Use the same module-local IDs and issuer tables as the declaration reader.
    pub(crate) fn declare_issued_domains(
        &mut self,
        diagnostic: MachineId,
        domains: &[crate::side_table_lowering::access::IssuedDomain],
        records: &arena::IdTable<StructuralTypeId, crate::body::RecordType>,
    ) -> Checked<()> {
        use crate::side_table_lowering::access::RouteKind;
        let foreign = |detail| identity(diagnostic, detail);
        for domain in domains {
            let semantic_domain = self.next_semantic_domain(&foreign)?;
            let label = &domain.name;
            let identity = self.identities.intern(label);
            let mut ordered = Vec::new();
            for issuer in &domain.routes {
                let name = self.identities.intern(&issuer.name);
                let declaration = NominalDeclarationIdentity::new(name);
                let route = match issuer.kind {
                    RouteKind::Exact => {
                        let path = match issuer.bodies.as_slice() {
                            [body] => format!("side_table::{}#{}", issuer.name, body.get()),
                            [] => format!("side_table::unselected::{}", issuer.name),
                            _ => return Err(foreign("ambiguous exact issuer")),
                        };
                        StructuralEstablishmentRoute::ExactMachine {
                            declaration: NominalDeclarationIdentity::new(
                                self.identities.intern(&path),
                            ),
                            machine_identity: self.identities.intern(&format!("machine {path}")),
                        }
                    }
                    RouteKind::Requirement { boundary: true } => {
                        StructuralEstablishmentRoute::BoundaryRequirement {
                            declaration: NominalDeclarationIdentity::new(
                                self.identities.intern(&format!("{}::entry", issuer.name)),
                            ),
                            requirement_identity: name,
                        }
                    }
                    RouteKind::Requirement { boundary: false } => {
                        StructuralEstablishmentRoute::CheckedRequirement {
                            declaration,
                            requirement_identity: name,
                        }
                    }
                };
                ordered.push((route, &issuer.bodies));
            }
            ordered.sort_unstable_by(|left, right| left.0.cmp(&right.0));
            if ordered.windows(2).any(|pair| pair[0].0 == pair[1].0) {
                return Err(foreign("duplicate issuance route"));
            }
            let mut issuers = Vec::new();
            let mut routes = Vec::new();
            for (route, bodies) in ordered {
                let ordinal =
                    u32::try_from(routes.len()).map_err(|_| foreign("issuer ordinal overflow"))?;
                issuers.extend(bodies.iter().map(|&body| (body, ordinal)));
                routes.push(route);
            }
            let proposition = domain.predicate.clone();
            match domain.carrier {
                ValueType::Scalar(carrier, _) => {
                    let id = ScalarDomainId::new(self.catalog.domains.len() as u64 + 1)
                        .ok_or_else(|| foreign("scalar domain identity overflow"))?;
                    self.catalog.domains.push(ScalarDomainDeclaration {
                        id,
                        carrier,
                        identity,
                        semantic_domain,
                        predicate: Some(ScalarDomainPredicate {
                            subject: semantic_vocabulary::ValueId::new(1).expect("scalar subject"),
                            proposition,
                        }),
                        required_memberships: Some(Vec::new()),
                        access_policy: None,
                        establishment_routes: Some(routes),
                    });
                    self.push_scalar_domain(domain.instance, id);
                    for (body, ordinal) in issuers {
                        self.push_scalar_issuer(body, id, ordinal);
                    }
                }
                ValueType::Record(carrier, _, _) => {
                    let id = StructuralDomainId::new(self.structural.len() as u64 + 1)
                        .ok_or_else(|| foreign("structural domain identity overflow"))?;
                    let record = records
                        .get(carrier)
                        .ok_or_else(|| foreign("missing domain carrier"))?;
                    let subject_identity = self.identities.intern(&record.identity);
                    self.structural.push(StructuralDomainDeclaration {
                        id,
                        carrier,
                        identity,
                        semantic_domain,
                        subject_identity,
                        predicate: Some(StructuralDomainPredicate {
                            subject: crate::body::self_place()
                                .ok_or_else(|| foreign("structural subject"))?,
                            proposition,
                        }),
                        complete_predicate_theory: true,
                        required_memberships: Some(Vec::new()),
                        access_policy: None,
                        establishment_routes: Some(routes),
                        byte_predicate: None,
                        content_projection: domain
                            .content
                            .as_ref()
                            .map(|(algebra, expression)| {
                                let domain = semantic_vocabulary::ContentDomainId::new(
                                    semantic_domain.get(),
                                )
                                .ok_or_else(|| foreign("missing content projection owner"))?;
                                Ok(terminal_psi::StructuralContentProjection {
                                    identity: semantic_vocabulary::ContentProjectionIdentity {
                                        domain,
                                        projection_report_fingerprint: expression
                                            .report_fingerprint(algebra),
                                    },
                                    algebra: algebra.clone(),
                                    expression: expression.clone(),
                                })
                            })
                            .transpose()?,
                    });
                    self.push_structural_domain(domain.instance, carrier, id);
                    for (body, ordinal) in issuers {
                        self.push_structural_issuer(body, id, ordinal);
                    }
                }
                _ => return Err(foreign("unresolved domain carrier")),
            }
            self.domain_sources.push(DomainSource {
                application: domain.instance,
                label: label.clone(),
            });
        }
        Ok(())
    }

    fn next_semantic_domain(
        &mut self,
        foreign: &impl Fn(&'static str) -> terminal_check_tables::Refusal,
    ) -> Checked<DomainSemanticId> {
        self.last_semantic_domain = self
            .last_semantic_domain
            .checked_add(1)
            .ok_or_else(|| foreign("semantic domain identity overflow"))?;
        DomainSemanticId::new(self.last_semantic_domain)
            .ok_or_else(|| foreign("semantic domain identity overflow"))
    }

    /// Records scalar return and cast-completion qualification entries for
    /// `machine` so the checker can verify each domain against its issuer rules.
    pub fn complete(
        &mut self,
        machine: &terminal_psi::TerminalMachine,
        coercions_start: usize,
    ) -> Checked<()> {
        use terminal_psi::{
            ScalarReturnOrigin, ScalarReturnQualification, ScalarReturnSite, Terminator,
        };
        let coercions = self
            .catalog
            .coercions
            .get(coercions_start..)
            .ok_or_else(|| identity(machine.id, "qualification slice is outside its producer"))?;
        let mut returns = Vec::new();
        if !coercions.is_empty() {
            let mut values: Vec<_> =
                terminal_semantics::scalar_qualifications::values(machine).collect();
            if values.len() > 1 && !values.is_sorted_by_key(|value| value.id) {
                values.sort_unstable_by_key(|value| value.id);
            }
            let value = |id| {
                values
                    .binary_search_by_key(&id, |value| value.id)
                    .ok()
                    .map(|index| values[index])
            };
            for coercion in coercions {
                if coercion.machine != machine.id {
                    return Err(identity_at(
                        machine.id,
                        Construct::Edge(coercion.edge),
                        "qualification slice contains another machine",
                    ));
                }
                let source = value(coercion.source).ok_or_else(|| {
                    identity_at(
                        machine.id,
                        Construct::Edge(coercion.edge),
                        "qualification source",
                    )
                })?;
                let destination = value(coercion.destination).ok_or_else(|| {
                    identity_at(
                        machine.id,
                        Construct::Edge(coercion.edge),
                        "qualification destination",
                    )
                })?;
                let before = self.members(machine.id, source.qualifications)?;
                for id in self
                    .members(machine.id, destination.qualifications)?
                    .iter()
                    .filter(|id| !before.contains(id))
                {
                    let domain = self.scalar_domain_row(*id).ok_or_else(|| {
                        identity_at(
                            machine.id,
                            Construct::Edge(coercion.edge),
                            "qualification domain",
                        )
                    })?;
                    let origin = if domain.establishment_routes.is_some() {
                        match self.find_scalar_issuer_route(machine.id, *id) {
                            Some(route) => ScalarReturnOrigin::Established { route },
                            None => ScalarReturnOrigin::Forwarded,
                        }
                    } else if domain.predicate.is_some() {
                        ScalarReturnOrigin::Proved
                    } else {
                        ScalarReturnOrigin::Vacuous
                    };
                    returns.push(ScalarReturnQualification {
                        site: ScalarReturnSite::Completion {
                            argument_ordinal: coercion.argument_ordinal,
                        },
                        machine: machine.id,
                        edge: coercion.edge,
                        source: source.id,
                        result: destination.id,
                        domain: *id,
                        origins: vec![origin],
                    });
                }
            }
        }
        if let Some(result) = machine.result.scalar_ref()
            && !result.qualifications.is_empty()
            && let Some(set) = self.scalar_set_row(result.qualifications)
        {
            for &domain in set.domains.iter().filter(|id| {
                self.scalar_domain_row(**id)
                    .is_some_and(|domain| domain.establishment_routes.is_some())
            }) {
                for block in &machine.blocks {
                    if let Terminator::Return { edge, value, .. } = block.terminator {
                        returns.push(ScalarReturnQualification {
                            site: ScalarReturnSite::NormalExit,
                            machine: machine.id,
                            edge,
                            source: value,
                            result: result.id,
                            domain,
                            origins: vec![ScalarReturnOrigin::Forwarded],
                        });
                    }
                }
            }
        }
        if returns.len() > 1 && !returns.is_sorted_by_key(|row| (row.machine, row.edge, row.domain))
        {
            returns.sort_unstable_by_key(|row| (row.machine, row.edge, row.domain));
        }
        self.catalog.returns.extend(returns);
        Ok(())
    }

    /// Declares a structural domain with its generic predicate (`RecordType::requires`
    /// separately checks field sites at their storage paths).
    fn declare_structural(
        &mut self,
        diagnostic: MachineId,
        source: &crate::read::Program<'_>,
        sources: &[(source_text::SourceId, [u8; 32])],
        declared: &crate::read::DeclaredDomain,
        semantic_domain: DomainSemanticId,
        required_memberships: Vec<DomainSemanticId>,
    ) -> Checked<()> {
        let typed = source.typed;
        let foreign = |detail| identity(diagnostic, detail);
        let symbol = declared.instance;
        let ValueType::Record(carrier, _, _) = declared.carrier else {
            return Err(foreign("structural domain has a nonstructural carrier"));
        };
        let definition =
            source.domain_theory_in_scope(diagnostic, symbol, declared.schema_source())?;
        // Empty complete theories store explicit `Truth`; `None` means unavailable.
        let predicate = declared
            .predicate
            .clone()
            .or_else(|| {
                declared
                    .complete_predicate_theory
                    .then_some(semantic_vocabulary::Proposition::Truth)
            })
            .map(|proposition| {
                Ok::<_, terminal_check_tables::Refusal>(StructuralDomainPredicate {
                    subject: crate::body::self_place()
                        .ok_or_else(|| foreign("record domain subject identity"))?,
                    proposition,
                })
            })
            .transpose()?;
        let id = StructuralDomainId::new(self.structural.len() as u64 + 1)
            .ok_or_else(|| foreign("record domain identity overflow"))?;
        let identity =
            domain_identity(typed, sources, symbol, &mut self.identities).map_err(foreign)?;
        let identity = if source.access_view_for_carrier(carrier).is_some()
            || source.records.get(carrier).is_some_and(|record| {
                record.authored_layout.is_some()
                    || matches!(
                        record.shape,
                        crate::StorageShape::ByteSequence(bytes) if bytes.is_shared_readable_view()
                    )
            }) {
            let carrier_identity = self.identities.intern(
                &source
                    .records
                    .get(carrier)
                    .ok_or_else(|| foreign("domain lost its descriptor carrier"))?
                    .identity,
            );
            crate::lower::places::byte_domain_identity(
                &mut self.identities,
                identity,
                carrier_identity,
            )
            .map_err(foreign)?
        } else {
            identity
        };
        // An unevaluated access plan permits no issuers (`Some([])`), while
        // existing values still pass whole through parameters, results, and fields.
        let planned = matches!(
            definition.issuance(),
            crate::source_state::domain::DomainIssuance::Planned(_)
        );
        let establishment_routes = if planned {
            Some(Vec::new())
        } else {
            match establishment_routes(
                diagnostic,
                typed,
                source,
                sources,
                &mut self.identities,
                definition,
            )? {
                None => None,
                Some(EstablishmentRoutes { routes, issuers }) => {
                    for (body, ordinal) in issuers {
                        self.push_structural_issuer(body, id, ordinal);
                    }
                    Some(routes)
                }
            }
        };
        let subject_owner = typed
            .closed_data_definition(definition.target_type)
            .map_or(definition.symbol, |subject| subject.symbol);
        let subject_identity = crate::source_state::reflection::construction::schema_type_identity(
            typed,
            definition.target_type,
            subject_owner,
        )
        .map_err(|_| foreign("domain lost its exact selected subject application"))?;
        self.structural.push(StructuralDomainDeclaration {
            subject_identity: self.identities.intern(&subject_identity),
            access_policy: None,
            required_memberships: Some(required_memberships),
            complete_predicate_theory: declared.complete_predicate_theory,
            predicate,
            id,
            semantic_domain,
            identity,
            carrier,
            content_projection: declared
                .content_projection
                .as_ref()
                .map(|projection| {
                    let domain = semantic_vocabulary::ContentDomainId::new(semantic_domain.get())
                        .ok_or_else(|| {
                        foreign("content projection lost its semantic domain")
                    })?;
                    Ok(terminal_psi::StructuralContentProjection {
                        identity: semantic_vocabulary::ContentProjectionIdentity {
                            domain,
                            projection_report_fingerprint: projection
                                .expression
                                .report_fingerprint(&projection.algebra),
                        },
                        algebra: projection.algebra.clone(),
                        expression: projection.expression.clone(),
                    })
                })
                .transpose()?,
            byte_predicate: None,
            establishment_routes,
        });
        self.push_structural_domain(symbol, carrier, id);
        Ok(())
    }

    /// Returns the sorted structural domain IDs for `carrier`, rejecting policies.
    pub fn structural(
        &self,
        machine: MachineId,
        carrier: StructuralTypeId,
        qualification: Qualification,
    ) -> Checked<Vec<StructuralDomainId>> {
        let foreign = |detail| identity(machine, detail);
        if qualification.policy.is_some() {
            return Err(foreign("arithmetic policy on a data type"));
        }
        if qualification.domains.is_empty() {
            return Ok(Vec::new());
        }
        let mut domains = Vec::with_capacity(DomainSet::CAPACITY);
        for symbol in qualification.domains.members() {
            let id = self
                .structural_domain_id(symbol, carrier)
                .ok_or_else(|| foreign("data qualification has no retained domain declaration"))?;
            if self
                .structural_domain_row(id)
                .is_none_or(|domain| domain.carrier != carrier)
            {
                return Err(foreign("data qualification has another carrier"));
            }
            domains.push(id);
        }
        if domains.len() > 1 && !domains.is_sorted() {
            domains.sort_unstable();
        }
        Ok(domains)
    }

    /// Returns the issuer route entries `machine` can claim for each routed domain
    /// in `added`; unrestricted domains need none.
    pub fn structural_establishments(
        &self,
        machine: MachineId,
        added: &[StructuralDomainId],
    ) -> Checked<Vec<terminal_psi::ResultQualificationEstablishment>> {
        if added.is_empty() {
            return Ok(Vec::new());
        }
        let mut rows = Vec::new();
        for id in added {
            // A cast can transfer existing content, even in an issuer, but only
            // the admitted boundary or installed entry can introduce a root.
            let can_issue = self.structural_domain_row(*id).is_some_and(|domain| {
                domain.establishment_routes.is_some() && domain.content_projection.is_none()
            });
            if !can_issue {
                continue;
            }
            let Some(route) = self.find_structural_issuer_route(machine, *id) else {
                // Non-issuers claim no route; the checker must prove the domain
                // already holds on the cast source.
                continue;
            };
            rows.push(terminal_psi::ResultQualificationEstablishment { domain: *id, route });
        }
        if rows.len() > 1 && !rows.is_sorted() {
            rows.sort_unstable();
        }
        Ok(rows)
    }

    pub fn members(
        &self,
        machine: MachineId,
        set: ScalarQualificationSetId,
    ) -> Checked<&[ScalarDomainId]> {
        if set.is_empty() {
            return Ok(&[]);
        }
        self.scalar_set_row(set)
            .map(|row| row.domains.as_slice())
            .ok_or_else(|| identity(machine, "scalar qualification set has no declaration"))
    }

    fn resolve_scalar_domains(
        &self,
        machine: MachineId,
        carrier: ScalarType,
        qualification: Qualification,
    ) -> Checked<([ScalarDomainId; DomainSet::CAPACITY], usize)> {
        let foreign = |detail| identity(machine, detail);
        let sentinel = ScalarDomainId::new(1).ok_or_else(|| foreign("scalar domain sentinel"))?;
        let mut domains = [sentinel; DomainSet::CAPACITY];
        let mut len = 0usize;
        for symbol in qualification.domains.members() {
            let id = self.scalar_domain_id(symbol).ok_or_else(|| {
                foreign("scalar qualification has no retained domain declaration")
            })?;
            if self
                .scalar_domain_row(id)
                .is_none_or(|domain| domain.carrier != carrier)
            {
                return Err(foreign("scalar qualification has another carrier"));
            }
            domains[len] = id;
            len += 1;
        }
        if qualification.policy.is_some() && !matches!(carrier, ScalarType::Integer(_)) {
            return Err(foreign("arithmetic policy on a noninteger carrier"));
        }
        if len > 1 && !domains[..len].is_sorted() {
            domains[..len].sort_unstable();
        }
        Ok((domains, len))
    }

    pub(crate) fn scalar_sets_differ(
        &self,
        machine: MachineId,
        carrier: ScalarType,
        original: Qualification,
        updated: Qualification,
    ) -> Checked<bool> {
        if original == updated {
            if !original.is_none() {
                self.resolve_scalar_domains(machine, carrier, original)?;
            }
            return Ok(false);
        }
        let (before, before_len) = if original.is_none() {
            let sentinel = ScalarDomainId::new(1)
                .ok_or_else(|| identity(machine, "scalar domain sentinel"))?;
            ([sentinel; DomainSet::CAPACITY], 0)
        } else {
            self.resolve_scalar_domains(machine, carrier, original)?
        };
        let (after, after_len) = if updated.is_none() {
            let sentinel = ScalarDomainId::new(1)
                .ok_or_else(|| identity(machine, "scalar domain sentinel"))?;
            ([sentinel; DomainSet::CAPACITY], 0)
        } else {
            self.resolve_scalar_domains(machine, carrier, updated)?
        };
        Ok(original.policy != updated.policy || before[..before_len] != after[..after_len])
    }

    pub fn scalar(
        &mut self,
        machine: MachineId,
        carrier: ScalarType,
        qualification: Qualification,
    ) -> Checked<ScalarQualificationSetId> {
        let foreign = |detail| identity(machine, detail);
        if qualification.is_none() {
            return Ok(ScalarQualificationSetId::ZERO);
        }
        let sentinel = ScalarDomainId::new(1).ok_or_else(|| foreign("scalar domain sentinel"))?;
        let mut domains = [sentinel; DomainSet::CAPACITY + 1];
        let mut len = 0usize;
        for symbol in qualification.domains.members() {
            let id = self.scalar_domain_id(symbol).ok_or_else(|| {
                foreign("scalar qualification has no retained domain declaration")
            })?;
            if self
                .scalar_domain_row(id)
                .is_none_or(|domain| domain.carrier != carrier)
            {
                return Err(foreign("scalar qualification has another carrier"));
            }
            domains[len] = id;
            len += 1;
        }
        if let Some(policy) = qualification.policy {
            let id = match self
                .policies
                .iter()
                .find(|(ty, declared, _)| *ty == carrier && *declared == policy)
            {
                Some((_, _, id)) => *id,
                None => {
                    let ScalarType::Integer(_) = carrier else {
                        return Err(foreign("arithmetic policy on a noninteger carrier"));
                    };
                    let id = ScalarDomainId::new(self.catalog.domains.len() as u64 + 1)
                        .ok_or_else(|| foreign("scalar policy identity overflow"))?;
                    let arithmetic = Policy::domain(Some(policy));
                    let identity =
                        terminal_semantics::scalar_qualifications::arithmetic_policy_identity(
                            arithmetic,
                        )
                        .ok_or_else(|| foreign("arithmetic policy identity"))?;
                    let semantic_domain = self.next_semantic_domain(&foreign)?;
                    self.catalog.domains.push(ScalarDomainDeclaration {
                        required_memberships: Some(Vec::new()),
                        predicate: None,
                        id,
                        semantic_domain,
                        identity: self.identities.intern(identity),
                        carrier,
                        establishment_routes: None,
                        access_policy: None,
                    });
                    self.policies.push((carrier, policy, id));
                    id
                }
            };
            domains[len] = id;
            len += 1;
        }
        let resolved = &mut domains[..len];
        if resolved.len() > 1 && !resolved.is_sorted() {
            resolved.sort_unstable();
        }
        if let Some(id) = self.find_scalar_set_id(resolved) {
            return Ok(id);
        }
        let id = ScalarQualificationSetId::new(self.catalog.sets.len() as u64 + 1);
        self.catalog.sets.push(ScalarQualificationSet {
            id,
            domains: resolved.to_vec(),
        });
        let sets = &self.catalog.sets;
        ensure_open_slots(&mut self.scalar_set_slots, sets.len(), |entry_index| {
            qualification_hash(sets[entry_index].domains.as_slice())
        });
        Ok(id)
    }

    /// Returns the mirrored structural domain ID for a policy-qualified
    /// `PrimitiveScalar` storage carrier, if registered by `mirror_policy_primitive_domains`.
    pub(crate) fn policy_structural_domain(
        &self,
        carrier: StructuralTypeId,
        scalar_type: ScalarType,
        policy: Policy,
    ) -> Option<StructuralDomainId> {
        let &(_, _, scalar_id) = self
            .policies
            .iter()
            .find(|&&(ty, declared, _)| ty == scalar_type && declared == policy)?;
        let semantic_domain = self.scalar_domain_row(scalar_id)?.semantic_domain;
        self.structural
            .iter()
            .find(|existing| {
                existing.carrier == carrier && existing.semantic_domain == semantic_domain
            })
            .map(|existing| existing.id)
    }

    /// Mirrors arithmetic-policy scalar domains (`Wrapping`, `Saturating`, `Trapping`) onto
    /// policy-qualified `PrimitiveScalar` storage records so scalar array element checks
    /// (`primitive_scalar_memberships`) find the exact structural domain corresponding to the
    /// element's scalar policy qualification.
    pub(crate) fn mirror_policy_primitive_domains(
        &mut self,
        machine: MachineId,
        records: &arena::IdTable<StructuralTypeId, crate::RecordType>,
    ) -> Checked<()> {
        for (carrier_id, record) in records.iter() {
            let crate::StorageShape::PrimitiveScalar {
                scalar_type,
                qualification,
            } = record.shape
            else {
                continue;
            };
            let Some(policy) = qualification.policy else {
                continue;
            };
            let Some(&(_, _, scalar_id)) = self
                .policies
                .iter()
                .find(|&&(ty, declared, _)| ty == scalar_type && declared == policy)
            else {
                continue;
            };
            let Some(scalar_row) = self.scalar_domain_row(scalar_id) else {
                continue;
            };
            let semantic_domain = scalar_row.semantic_domain;
            let identity = scalar_row.identity;
            if self.structural.iter().any(|existing| {
                existing.carrier == carrier_id && existing.semantic_domain == semantic_domain
            }) {
                continue;
            }
            let struct_id =
                StructuralDomainId::new(self.structural.len() as u64 + 1).ok_or_else(|| {
                    crate::publication::identity(
                        machine,
                        "primitive policy domain identity overflow",
                    )
                })?;
            let subject = crate::body::self_place().ok_or_else(|| {
                crate::publication::identity(machine, "primitive policy domain subject identity")
            })?;
            let subject_identity = self.identities.intern(&record.identity);
            self.structural.push(StructuralDomainDeclaration {
                subject_identity,
                access_policy: None,
                required_memberships: Some(Vec::new()),
                complete_predicate_theory: true,
                predicate: Some(StructuralDomainPredicate {
                    subject,
                    proposition: semantic_vocabulary::Proposition::Truth,
                }),
                id: struct_id,
                semantic_domain,
                identity,
                carrier: carrier_id,
                content_projection: None,
                byte_predicate: None,
                establishment_routes: None,
            });
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use terminal_check_tables::RefusalReason;

    #[test]
    fn mirror_policy_primitive_domains_mirrors_matching_policy_and_skips_unqualified() {
        let mut qualifications = Qualifications::default();
        let machine = MachineId::new(1).unwrap();
        let i32_scalar = ScalarType::Integer(
            semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Signed, 32)
                .unwrap(),
        );
        let wrapping = Qualification::of_policy(Policy::Wrapping);
        let _set = qualifications
            .scalar(machine, i32_scalar, wrapping)
            .expect("wrapping scalar policy registers cleanly");

        let mut records = arena::IdTable::<StructuralTypeId, crate::RecordType>::default();
        let wrapped_id = records.push(crate::RecordType {
            multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
            cleanup: None,
            identity: "i32_wrapping".to_owned(),
            shape: crate::StorageShape::PrimitiveScalar {
                scalar_type: i32_scalar,
                qualification: wrapping,
            },
            requires: Vec::new(),
            authored_layout: None,
            has_erased_lifetimes: false,
            erased: Vec::new(),
        });
        let plain_id = records.push(crate::RecordType {
            multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
            cleanup: None,
            identity: "i32_plain".to_owned(),
            shape: crate::StorageShape::PrimitiveScalar {
                scalar_type: i32_scalar,
                qualification: Qualification::NONE,
            },
            requires: Vec::new(),
            authored_layout: None,
            has_erased_lifetimes: false,
            erased: Vec::new(),
        });

        qualifications
            .mirror_policy_primitive_domains(machine, &records)
            .expect("mirroring policy primitive domains succeeds");
        assert_eq!(qualifications.structural.len(), 1);
        let mirrored = &qualifications.structural[0];
        assert_eq!(mirrored.carrier, wrapped_id);
        assert!(mirrored.complete_predicate_theory);
        assert!(mirrored.predicate.is_some());
        assert_ne!(mirrored.carrier, plain_id);
    }

    #[test]
    fn missing_sets_and_mismatched_policy_carriers_refuse_as_foreign_identity() {
        let mut qualifications = Qualifications::default();
        let machine = MachineId::new(1).unwrap();

        let missing_set = qualifications
            .members(machine, ScalarQualificationSetId::new(1))
            .unwrap_err();
        assert_eq!(missing_set.reason, RefusalReason::ForeignIdentity);
        assert_eq!(
            missing_set.detail,
            "scalar qualification set has no declaration"
        );

        let policy_on_data = qualifications
            .structural(
                machine,
                StructuralTypeId::new(1).unwrap(),
                Qualification {
                    policy: Some(Policy::Wrapping),
                    domains: DomainSet::EMPTY,
                },
            )
            .unwrap_err();
        assert_eq!(policy_on_data.reason, RefusalReason::ForeignIdentity);
        assert_eq!(policy_on_data.detail, "arithmetic policy on a data type");

        let policy_on_bool = qualifications
            .scalar(
                machine,
                ScalarType::Boolean,
                Qualification {
                    policy: Some(Policy::Wrapping),
                    domains: DomainSet::EMPTY,
                },
            )
            .unwrap_err();
        assert_eq!(policy_on_bool.reason, RefusalReason::ForeignIdentity);
        assert_eq!(
            policy_on_bool.detail,
            "arithmetic policy on a noninteger carrier"
        );
    }

    #[test]
    fn malformed_toolchain_source_identities_refuse_as_foreign_identity() {
        use crate::source_inputs::SourceMap;
        use crate::source_symbols::SymbolTableBuilder;
        use source_admission::SourceOrigin;
        use std::path::PathBuf;
        use std::sync::Arc;
        use symbols::{SymbolKind, SymbolNameRef};

        let build_typed = |outside_root: bool| {
            let root = PathBuf::from("toolchain/library");
            let mut sources = SourceMap::default();
            sources.add_with_metadata(
                if outside_root {
                    PathBuf::from("another-package/provider.omg")
                } else {
                    root.join("provider.omg")
                },
                "provider bytes".into(),
                root,
                None,
                SourceOrigin::Toolchain,
            );
            let mut symbols = SymbolTableBuilder::with_sources(Some(Arc::new(sources)));
            symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
            crate::source_state::TypedTrees {
                symbols: symbols.finish(),
                ..Default::default()
            }
        };

        let machine = MachineId::new(1).unwrap();

        // Positive control: valid toolchain source custody succeeds in both passes.
        let valid_typed = build_typed(false);
        let valid_program = crate::read::Program::new(&valid_typed, false);
        assert!(
            Qualifications::declare(
                machine,
                Some(&valid_program),
                TerminalIdentityTable::default(),
                StructuralDomains::default(),
                &[],
            )
            .is_ok()
        );
        let mut valid_module = terminal_psi::TerminalModule::declarations();
        assert!(publish_access_plans(machine, &valid_program, &mut valid_module).is_ok());

        // Negative: malformed toolchain source custody refuses as ForeignIdentity in portable mode.
        let bad_typed = build_typed(true);
        let bad_program = crate::read::Program::new(&bad_typed, false);
        let scalar_refusal = Qualifications::declare(
            machine,
            Some(&bad_program),
            TerminalIdentityTable::default(),
            StructuralDomains::default(),
            &[],
        )
        .err()
        .expect("malformed toolchain source must refuse in Qualifications::declare");
        assert_eq!(scalar_refusal.reason, RefusalReason::ForeignIdentity);
        assert!(
            scalar_refusal
                .detail
                .starts_with("scalar domain source identity: "),
            "{}",
            scalar_refusal.detail
        );

        let mut bad_module = terminal_psi::TerminalModule::declarations();
        let access_refusal = publish_access_plans(machine, &bad_program, &mut bad_module)
            .expect_err("malformed toolchain source must refuse in publish_access_plans");
        assert_eq!(access_refusal.reason, RefusalReason::ForeignIdentity);
        assert_eq!(
            access_refusal.detail,
            "access rules lost their source identity"
        );
    }

    #[test]
    fn dense_and_sparse_lookup_helpers_and_empty_fast_paths() {
        let mut qualifications = Qualifications::default();
        let machine = MachineId::new(1).unwrap();
        let carrier = StructuralTypeId::new(1).unwrap();
        let d2 = ScalarDomainId::new(2).unwrap();
        let d5 = ScalarDomainId::new(5).unwrap();
        let s2 = ScalarQualificationSetId::new(2);
        let sd1 = StructuralDomainId::new(1).unwrap();
        let sd4 = StructuralDomainId::new(4).unwrap();
        let ident = qualifications.identities.intern("dom");

        // Sparse sorted IDs exercise binary-search fallback; dense slot 1 exercises O(1) probe.
        qualifications
            .catalog
            .domains
            .push(ScalarDomainDeclaration {
                id: d2,
                semantic_domain: DomainSemanticId::new(2).unwrap(),
                identity: ident,
                carrier: ScalarType::Boolean,
                predicate: None,
                required_memberships: Some(Vec::new()),
                establishment_routes: None,
                access_policy: None,
            });
        qualifications
            .catalog
            .domains
            .push(ScalarDomainDeclaration {
                id: d5,
                semantic_domain: DomainSemanticId::new(5).unwrap(),
                identity: ident,
                carrier: ScalarType::Boolean,
                predicate: None,
                required_memberships: Some(Vec::new()),
                establishment_routes: Some(Vec::new()),
                access_policy: None,
            });
        qualifications.catalog.sets.push(ScalarQualificationSet {
            id: s2,
            domains: vec![d2, d5],
        });
        qualifications.structural.push(StructuralDomainDeclaration {
            id: sd1,
            semantic_domain: DomainSemanticId::new(1).unwrap(),
            identity: ident,
            subject_identity: ident,
            carrier,
            predicate: None,
            complete_predicate_theory: false,
            required_memberships: Some(Vec::new()),
            content_projection: None,
            byte_predicate: None,
            establishment_routes: Some(Vec::new()),
            access_policy: None,
        });
        qualifications.structural.push(StructuralDomainDeclaration {
            id: sd4,
            semantic_domain: DomainSemanticId::new(4).unwrap(),
            identity: ident,
            subject_identity: ident,
            carrier,
            predicate: None,
            complete_predicate_theory: false,
            required_memberships: Some(Vec::new()),
            content_projection: None,
            byte_predicate: None,
            establishment_routes: Some(Vec::new()),
            access_policy: None,
        });
        qualifications.structural_issuers.push((machine, sd1, 0));
        qualifications.structural_issuers.push((machine, sd4, 2));

        assert_eq!(qualifications.members(machine, s2).unwrap(), &[d2, d5]);
        assert!(qualifications.scalar_domain_row(d5).is_some());
        assert!(
            qualifications
                .scalar_domain_row(ScalarDomainId::new(3).unwrap())
                .is_none()
        );
        assert!(qualifications.structural_domain_row(sd1).is_some());
        assert!(qualifications.structural_domain_row(sd4).is_some());
        assert!(
            qualifications
                .structural_establishments(machine, &[])
                .unwrap()
                .is_empty()
        );
        let established = qualifications
            .structural_establishments(machine, &[sd4, sd1])
            .unwrap();
        assert_eq!(established.len(), 2);
        assert_eq!(established[0].domain, sd1);
        assert_eq!(established[0].route, 0);
        assert_eq!(established[1].domain, sd4);
        assert_eq!(established[1].route, 2);
        assert!(
            qualifications
                .structural(
                    machine,
                    carrier,
                    Qualification {
                        policy: None,
                        domains: DomainSet::EMPTY,
                    },
                )
                .unwrap()
                .is_empty()
        );
    }

    #[test]
    fn scalar_sets_differ_and_scalar_interning_preserve_exact_semantics() {
        let mut qualifications = Qualifications::default();
        let machine = MachineId::new(1).unwrap();
        let int_carrier = ScalarType::Integer(
            semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
                .unwrap(),
        );
        let d1 = ScalarDomainId::new(1).unwrap();
        let d2 = ScalarDomainId::new(2).unwrap();
        let inst1 = DomainInstance {
            declaration: symbols::SymbolHandle::from_parts(1, 1),
            identity: semantic_vocabulary::SemanticDomainId(1),
        };
        let inst2 = DomainInstance {
            declaration: symbols::SymbolHandle::from_parts(2, 1),
            identity: semantic_vocabulary::SemanticDomainId(2),
        };
        let ident = qualifications.identities.intern("dom");
        for (id, sem, inst) in [(d1, 1, inst1), (d2, 2, inst2)] {
            qualifications
                .catalog
                .domains
                .push(ScalarDomainDeclaration {
                    id,
                    semantic_domain: DomainSemanticId::new(sem).unwrap(),
                    identity: ident,
                    carrier: int_carrier,
                    predicate: None,
                    required_memberships: Some(Vec::new()),
                    establishment_routes: None,
                    access_policy: None,
                });
            qualifications.domains.push((inst, id));
        }

        let set_ab = DomainSet::EMPTY.with(inst1).unwrap().with(inst2).unwrap();
        let set_a = DomainSet::EMPTY.with(inst1).unwrap();
        let q_ab = Qualification {
            policy: None,
            domains: set_ab,
        };
        let q_a = Qualification {
            policy: None,
            domains: set_a,
        };
        let q_ab_wrap = Qualification {
            policy: Some(Policy::Wrapping),
            domains: set_ab,
        };

        // Identical qualifications validate once and return false.
        assert!(
            !qualifications
                .scalar_sets_differ(machine, int_carrier, q_ab, q_ab)
                .unwrap()
        );
        // Domain difference returns true.
        assert!(
            qualifications
                .scalar_sets_differ(machine, int_carrier, q_ab, q_a)
                .unwrap()
        );
        // Policy difference returns true.
        assert!(
            qualifications
                .scalar_sets_differ(machine, int_carrier, q_ab, q_ab_wrap)
                .unwrap()
        );
        // Policy on non-integer carrier still refuses even when original == updated.
        assert_eq!(
            qualifications
                .scalar_sets_differ(
                    machine,
                    ScalarType::Boolean,
                    Qualification::of_policy(Policy::Wrapping),
                    Qualification::of_policy(Policy::Wrapping),
                )
                .unwrap_err()
                .reason,
            RefusalReason::ForeignIdentity
        );

        // Interning mints once and reuses without allocating on subsequent hits.
        let id_ab = qualifications.scalar(machine, int_carrier, q_ab).unwrap();
        assert_eq!(
            qualifications.scalar(machine, int_carrier, q_ab).unwrap(),
            id_ab
        );
        let id_ab_wrap = qualifications
            .scalar(machine, int_carrier, q_ab_wrap)
            .unwrap();
        assert_ne!(id_ab, id_ab_wrap);
        assert_eq!(
            qualifications
                .scalar(machine, int_carrier, q_ab_wrap)
                .unwrap(),
            id_ab_wrap
        );
        assert_eq!(qualifications.members(machine, id_ab).unwrap(), &[d1, d2]);
    }

    #[test]
    fn open_addressed_qualification_tables_handle_inline_and_spill_past_threshold() {
        let mut qualifications = Qualifications::default();
        let int_carrier = ScalarType::Integer(
            semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
                .unwrap(),
        );
        let ident = qualifications.identities.intern("dom");
        let carrier = StructuralTypeId::new(7).unwrap();
        let mut instances = Vec::new();
        for ordinal in 1u64..=24u64 {
            let instance = DomainInstance {
                declaration: symbols::SymbolHandle::from_parts(ordinal as u32, 1),
                identity: semantic_vocabulary::SemanticDomainId(ordinal as u32),
            };
            instances.push(instance);
            let scalar_id = ScalarDomainId::new(ordinal).unwrap();
            let semantic_domain = DomainSemanticId::new(ordinal).unwrap();
            qualifications
                .catalog
                .domains
                .push(ScalarDomainDeclaration {
                    id: scalar_id,
                    semantic_domain,
                    identity: ident,
                    carrier: int_carrier,
                    predicate: None,
                    required_memberships: Some(Vec::new()),
                    establishment_routes: Some(Vec::new()),
                    access_policy: None,
                });
            qualifications.push_scalar_domain(instance, scalar_id);

            let struct_id = StructuralDomainId::new(ordinal).unwrap();
            qualifications.structural.push(StructuralDomainDeclaration {
                id: struct_id,
                semantic_domain,
                identity: ident,
                subject_identity: ident,
                carrier,
                predicate: None,
                complete_predicate_theory: false,
                required_memberships: Some(Vec::new()),
                content_projection: None,
                byte_predicate: None,
                establishment_routes: Some(Vec::new()),
                access_policy: None,
            });
            qualifications.push_structural_domain(instance, carrier, struct_id);

            let machine = MachineId::new(ordinal).unwrap();
            qualifications.push_scalar_issuer(machine, scalar_id, (ordinal as u32) + 10);
            qualifications.push_structural_issuer(machine, struct_id, (ordinal as u32) + 20);
        }

        // All four lookup tables spilled past the inline-16 threshold.
        assert!(!qualifications.domain_slots.is_empty());
        assert!(!qualifications.structural_domain_slots.is_empty());
        assert!(!qualifications.issuer_slots.is_empty());
        assert!(!qualifications.structural_issuer_slots.is_empty());

        for (index, &instance) in instances.iter().enumerate() {
            let ordinal = (index + 1) as u64;
            let scalar_id = ScalarDomainId::new(ordinal).unwrap();
            let struct_id = StructuralDomainId::new(ordinal).unwrap();
            let machine = MachineId::new(ordinal).unwrap();
            assert_eq!(qualifications.scalar_domain_id(instance), Some(scalar_id));
            assert_eq!(
                qualifications.structural_domain_id(instance, carrier),
                Some(struct_id)
            );
            assert_eq!(
                qualifications.semantic_domain_on(
                    ValueType::Scalar(int_carrier, Qualification::NONE),
                    instance,
                ),
                Some(DomainSemanticId::new(ordinal).unwrap())
            );
            assert_eq!(
                qualifications.find_scalar_issuer_route(machine, scalar_id),
                Some((ordinal as u32) + 10)
            );
            assert_eq!(
                qualifications.find_structural_issuer_route(machine, struct_id),
                Some((ordinal as u32) + 20)
            );
        }

        let missing_instance = DomainInstance {
            declaration: symbols::SymbolHandle::from_parts(999, 1),
            identity: semantic_vocabulary::SemanticDomainId(999),
        };
        assert_eq!(qualifications.scalar_domain_id(missing_instance), None);
        assert_eq!(
            qualifications.structural_domain_id(missing_instance, carrier),
            None
        );
        assert_eq!(
            qualifications.find_scalar_issuer_route(
                MachineId::new(99).unwrap(),
                ScalarDomainId::new(1).unwrap()
            ),
            None
        );

        // Intern 24 distinct scalar qualification sets to spill `scalar_set_slots`,
        // then verify every set reuses its exact ID without adding duplicates.
        let machine = MachineId::new(1).unwrap();
        let mut minted_sets = Vec::new();
        for &instance in &instances {
            let qualification = Qualification {
                policy: None,
                domains: DomainSet::EMPTY.with(instance).unwrap(),
            };
            let set_id = qualifications
                .scalar(machine, int_carrier, qualification)
                .unwrap();
            minted_sets.push((qualification, set_id));
        }
        assert!(!qualifications.scalar_set_slots.is_empty());
        assert_eq!(qualifications.catalog.sets.len(), 24);
        for &(qualification, expected_set_id) in &minted_sets {
            assert_eq!(
                qualifications
                    .scalar(machine, int_carrier, qualification)
                    .unwrap(),
                expected_set_id
            );
        }
        assert_eq!(qualifications.catalog.sets.len(), 24);
    }

    #[test]
    fn primitive_mirror_and_access_plan_indices_handle_spill_and_duplicates() {
        let mut structural = Vec::new();
        let mut domains = Vec::new();
        let mut issuers = Vec::new();
        let mut identities = TerminalIdentityTableBuilder::for_invocation();
        let carrier = StructuralTypeId::new(1).unwrap();
        let other_carrier = StructuralTypeId::new(2).unwrap();

        for ordinal in 1..=20u64 {
            let instance = DomainInstance {
                declaration: symbols::SymbolHandle::from_parts(ordinal as u32, 1),
                identity: semantic_vocabulary::SemanticDomainId(ordinal as u32),
            };
            let scalar_id = ScalarDomainId::new(ordinal).unwrap();
            let struct_id = StructuralDomainId::new(ordinal).unwrap();
            let semantic_domain = DomainSemanticId::new(ordinal).unwrap();
            let identity = identities.intern(&format!("dom_{ordinal}"));
            let subject_identity = identities.intern(&format!("subj_{ordinal}"));
            domains.push((instance, scalar_id));
            issuers.push((MachineId::new(ordinal).unwrap(), scalar_id, ordinal as u32));
            issuers.push((
                MachineId::new(ordinal + 100).unwrap(),
                scalar_id,
                (ordinal + 100) as u32,
            ));
            structural.push(StructuralDomainDeclaration {
                subject_identity,
                access_policy: None,
                required_memberships: None,
                complete_predicate_theory: true,
                predicate: None,
                id: struct_id,
                semantic_domain,
                identity,
                carrier,
                content_projection: None,
                byte_predicate: None,
                establishment_routes: None,
            });
        }
        // Duplicate (identity, carrier) for row 0 to verify duplicate detection.
        let dup_row = structural[0].clone();
        structural.push(dup_row);

        let access_index = AccessPlanDomainIndex::build(&structural);
        assert_eq!(
            access_index.lookup(&structural, structural[0].identity, carrier),
            AccessPlanDomainLookup::Duplicate
        );
        assert_eq!(
            access_index.lookup(&structural, structural[5].identity, carrier),
            AccessPlanDomainLookup::Unique(5)
        );
        assert_eq!(
            access_index.lookup(&structural, structural[5].identity, other_carrier),
            AccessPlanDomainLookup::Missing
        );

        let mut mirror = PrimitiveMirrorIndex::build(&structural, &domains, &issuers, 20);
        assert!(mirror.pair_slots.is_some());
        assert!(mirror.contains_carrier_semantic(carrier, DomainSemanticId::new(7).unwrap()));
        assert!(
            !mirror.contains_carrier_semantic(other_carrier, DomainSemanticId::new(7).unwrap())
        );
        mirror.insert_carrier_semantic(other_carrier, DomainSemanticId::new(7).unwrap());
        assert!(mirror.contains_carrier_semantic(other_carrier, DomainSemanticId::new(7).unwrap()));

        let scalar_7 = ScalarDomainId::new(7).unwrap();
        assert_eq!(
            mirror.instance_for_scalar_domain(scalar_7),
            Some(domains[6].0)
        );
        assert_eq!(
            mirror.issuers_for_scalar_domain(scalar_7),
            &[
                (MachineId::new(7).unwrap(), 7u32),
                (MachineId::new(107).unwrap(), 107u32),
            ]
        );
    }
}
