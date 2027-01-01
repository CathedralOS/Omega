// Publishes scalar and structural domain declarations, issuer routes, and
// interned qualification sets for lowering; only canonical application
// identities and module-local domain IDs leave this stage.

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

#[derive(Clone, PartialEq)]
pub(crate) enum NominalPredicate {
    Marker,
    Bytes(semantic_vocabulary::ByteSequencePredicate),
    Condition(std::sync::Arc<semantic_vocabulary::Proposition>),
}

/// A closed domain with a concrete structural carrier.
#[derive(Clone, PartialEq)]
pub(crate) struct NominalApplication {
    pub predicate: NominalPredicate,
    pub instance: DomainInstance,
    pub carrier: StructuralTypeId,
    pub subject: std::sync::Arc<str>,
    pub identity: std::sync::Arc<str>,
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
                    proposition: match &application.predicate {
                        NominalPredicate::Condition(condition) => (**condition).clone(),
                        NominalPredicate::Bytes(predicate) => {
                            semantic_vocabulary::Proposition::Equal(
                                semantic_vocabulary::ScalarTerm::ByteSequencePredicate {
                                    predicate: *predicate,
                                    root: crate::body::self_place().ok_or_else(invalid)?,
                                    path: Vec::new(),
                                },
                                semantic_vocabulary::ScalarTerm::Boolean(true),
                            )
                        }
                        NominalPredicate::Marker => semantic_vocabulary::Proposition::Truth,
                    },
                }),
                content_projection: None,
                byte_predicate: match &application.predicate {
                    NominalPredicate::Bytes(predicate) => Some(*predicate),
                    NominalPredicate::Marker | NominalPredicate::Condition(_) => None,
                },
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

const QUALIFICATION_INLINE_THRESHOLD: usize = 16;
const EMPTY_SLOT: u32 = u32::MAX;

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

fn insert_open_slot(slots: &mut [u32], hash: usize, entry_index: usize) {
    let entry_slot = u32::try_from(entry_index).expect("qualification table entry index fits u32");
    assert!(
        entry_slot != EMPTY_SLOT,
        "qualification table entry index collides with empty slot sentinel"
    );
    let mask = slots.len() - 1;
    let mut slot_position = hash & mask;
    loop {
        if slots[slot_position] == EMPTY_SLOT {
            slots[slot_position] = entry_slot;
            return;
        }
        slot_position = (slot_position + 1) & mask;
    }
}

fn ensure_open_slots(
    slots: &mut Vec<u32>,
    entry_count: usize,
    hash_entry: impl Fn(usize) -> usize,
) {
    if entry_count <= QUALIFICATION_INLINE_THRESHOLD {
        return;
    }
    if slots.is_empty() {
        let capacity = open_slot_capacity(entry_count);
        *slots = vec![EMPTY_SLOT; capacity];
        for entry_index in 0..entry_count {
            insert_open_slot(slots, hash_entry(entry_index), entry_index);
        }
        return;
    }
    // 75% load factor threshold written with integer multiply to avoid division.
    if entry_count.saturating_mul(4) >= slots.len().saturating_mul(3) {
        let capacity = (slots.len().saturating_mul(2)).max(open_slot_capacity(entry_count));
        *slots = vec![EMPTY_SLOT; capacity];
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
    last_semantic_domain: u64, // Monotonic counter kept 1:1 with `domain_sources` push ordinals.
    domains: Vec<(DomainInstance, ScalarDomainId)>,
    domain_slots: Vec<u32>, // Open-addressed index into `domains`; empty at <= QUALIFICATION_INLINE_THRESHOLD.
    policies: Vec<(ScalarType, Policy, ScalarDomainId)>,
    issuers: Vec<(MachineId, ScalarDomainId, u32)>,
    issuer_slots: Vec<u32>, // Open-addressed index into `issuers`; empty at <= QUALIFICATION_INLINE_THRESHOLD.
    /// Structural domain catalog in ID order.
    pub structural: Vec<StructuralDomainDeclaration>,
    /// Used record domains keyed by source instance and structural type.
    structural_domains: Vec<(DomainInstance, StructuralTypeId, StructuralDomainId)>,
    structural_domain_slots: Vec<u32>, // Open-addressed index into `structural_domains`.
    structural_issuers: Vec<(MachineId, StructuralDomainId, u32)>,
    structural_issuer_slots: Vec<u32>, // Open-addressed index into `structural_issuers`.
    scalar_set_slots: Vec<u32>,        // Open-addressed index into `catalog.sets`.
    /// Explicit structural casts in machine and edge order.
    pub structural_changes: Vec<StructuralQualificationChange>,
}

/// A concrete predicate application from the additive type references.
#[derive(Clone, PartialEq)]
pub(crate) struct ScalarApplication {
    pub borrowed_carriers: Vec<StructuralTypeId>,
    pub instance: DomainInstance,
    pub name: std::sync::Arc<str>,
    pub arguments: Vec<u64>,
    pub carrier: ScalarType,
    pub clauses: Vec<semantic_vocabulary::Proposition>,
}

impl ScalarApplication {
    /// Scalar domain handles store the zero-based slot of the selected declaration.
    pub(crate) fn declaration_symbol(&self) -> symbol_resolved_trees::side_table::SymbolId {
        symbol_resolved_trees::side_table::SymbolId::from_zero_based(
            self.instance.declaration.arena_index() as usize,
        )
    }

    pub(crate) fn label(&self) -> String {
        let mut label = self.name.as_ref().to_owned();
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
                label: label.into_boxed_str(),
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
            .and_then(|raw_index| usize::try_from(raw_index).ok())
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
            .and_then(|raw_index| usize::try_from(raw_index).ok())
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
            .and_then(|raw_index| usize::try_from(raw_index).ok())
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
            let entry_slot = self.issuer_slots[slot_position];
            if entry_slot == EMPTY_SLOT {
                return None;
            }
            let (issuer, declared, route) = self.issuers[entry_slot as usize];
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
            let entry_slot = self.structural_issuer_slots[slot_position];
            if entry_slot == EMPTY_SLOT {
                return None;
            }
            let (issuer, declared, route) = self.structural_issuers[entry_slot as usize];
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
            let entry_slot = self.scalar_set_slots[slot_position];
            if entry_slot == EMPTY_SLOT {
                return None;
            }
            let set = &self.catalog.sets[entry_slot as usize];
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
            let entry_slot = self.domain_slots[slot_position];
            if entry_slot == EMPTY_SLOT {
                return None;
            }
            let (declared, id) = self.domains[entry_slot as usize];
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
            let entry_slot = self.structural_domain_slots[slot_position];
            if entry_slot == EMPTY_SLOT {
                return None;
            }
            let (declared, actual, id) = self.structural_domains[entry_slot as usize];
            if declared == instance && actual == carrier {
                return Some(id);
            }
            slot_position = (slot_position + 1) & mask;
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
                if self
                    .structural
                    .iter()
                    .find(|row| row.id == domain)
                    .and_then(|row| row.access_policy.as_ref())
                    .is_some_and(|plan| plan.has_operation_rules())
                {
                    return Err(refuse(
                        machine,
                        Construct::Machine,
                        Unserved::Contract(
                            "runtime contract membership governed by an access policy",
                        ),
                    ));
                }
                terminal_psi::RuntimeDomainMembership::Structural {
                    root: *root,
                    path: path.to_vec(),
                    version: *version,
                    domain,
                }
            }
        })
    }

    /// Use the same module-local IDs and issuer tables as the declaration reader.
    pub fn declare(identities: TerminalIdentityTable, structural: StructuralDomains) -> Self {
        let mut domain_sources = arena::IdTable::default();
        let mut initial_semantic: Vec<_> = structural
            .declarations
            .iter()
            .map(|domain| {
                let application = structural
                    .source_bindings
                    .iter()
                    .find_map(|(instance, _, id)| (*id == domain.id).then_some(*instance))
                    .unwrap_or(DomainInstance {
                        declaration: symbols::SymbolHandle::invalid(),
                        identity: semantic_vocabulary::SemanticDomainId(0),
                    });
                let label = identities
                    .text(domain.identity)
                    .map(|name| format!("`{name}`"))
                    .unwrap_or_else(|| format!("domain {}", domain.semantic_domain.get()));
                (
                    domain.semantic_domain.get(),
                    DomainSource {
                        application,
                        label: label.into_boxed_str(),
                    },
                )
            })
            .collect();
        initial_semantic.sort_by_key(|(semantic, _)| *semantic);
        for (_, source) in initial_semantic {
            domain_sources.push(source);
        }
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
            domain_sources,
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
        result
    }

    pub(crate) fn declare_issued_domains(
        &mut self,
        diagnostic: MachineId,
        domains: &[crate::side_table_lowering::access::IssuedDomain],
        declarations: &[crate::side_table_lowering::PlannedDeclaration],
        records: &arena::IdTable<StructuralTypeId, crate::body::RecordType>,
        structural_types: &mut [terminal_psi::StructuralTypeDeclaration],
    ) -> Checked<()> {
        use crate::side_table_lowering::access::{AccessRule, Issuer, PolicyRegion, RouteKind};
        // An access grant must name the same entry as an issuance grant for
        // that requirement, including its declaring source owner.
        let boundary_route = |identities: &mut TerminalIdentityTableBuilder,
                              issuer: &Issuer,
                              requirement_identity| {
            let state = issuer
                .declaration
                .as_deref()
                .map(|text| identities.intern(text))
                .unwrap_or_else(|| identities.intern(&format!("{}::entry", issuer.name)));
            StructuralEstablishmentRoute::BoundaryRequirement {
                declaration: NominalDeclarationIdentity::new(state),
                requirement_identity,
            }
        };
        let foreign = |detail| identity(diagnostic, detail);
        let unsupported = || {
            refuse(
                diagnostic,
                Construct::Machine,
                Unserved::Contract("runtime contract membership governed by an access policy"),
            )
        };
        for domain in domains {
            let semantic_domain = self.next_semantic_domain(&foreign)?;
            let label = &domain.name;
            let identity = self.identities.intern(label);
            let mut ordered = Vec::new();
            for issuer in &domain.routes {
                let name = self.identities.intern(&issuer.name);
                let declaration = NominalDeclarationIdentity::new(name);
                match issuer.kind {
                    RouteKind::Boundary { ref applications } => {
                        let semantic = self
                            .identities
                            .intern(&format!("side_table::boundary::{}", issuer.name));
                        let mut add_route = |machine_identity| {
                            ordered.push((
                                StructuralEstablishmentRoute::ExactMachine {
                                    declaration: NominalDeclarationIdentity::new(semantic),
                                    machine_identity,
                                },
                                Vec::new(),
                            ));
                        };
                        if applications.is_empty() {
                            add_route(name);
                        } else {
                            for application in applications {
                                add_route(self.identities.intern(application));
                            }
                        }
                    }
                    RouteKind::Exact => {
                        if issuer.bodies.is_empty() {
                            let path = issuer
                                .exact_path
                                .as_deref()
                                .map(std::borrow::Cow::Borrowed)
                                .unwrap_or_else(|| {
                                    std::borrow::Cow::Owned(format!(
                                        "side_table::unselected::{}",
                                        issuer.name
                                    ))
                                });
                            let semantic = self.identities.intern(&path);
                            let machine_identity =
                                self.identities.intern(&format!("machine {path}"));
                            ordered.push((
                                StructuralEstablishmentRoute::ExactMachine {
                                    declaration: NominalDeclarationIdentity::new(semantic),
                                    machine_identity,
                                },
                                Vec::new(),
                            ));
                        } else {
                            for &body in &issuer.bodies {
                                let (semantic, machine_identity) = declarations
                                    .get(body.get() as usize - 1)
                                    .filter(|declaration| declaration.machine_id() == body)
                                    .ok_or_else(|| foreign("missing issuer declaration"))?
                                    .identities(&mut self.identities);
                                ordered.push((
                                    StructuralEstablishmentRoute::ExactMachine {
                                        declaration: NominalDeclarationIdentity::new(semantic),
                                        machine_identity,
                                    },
                                    vec![body],
                                ));
                            }
                        }
                    }
                    RouteKind::Requirement { boundary: true } => {
                        ordered.push((
                            boundary_route(&mut self.identities, issuer, name),
                            issuer.bodies.clone(),
                        ));
                    }
                    RouteKind::Requirement { boundary: false } => {
                        ordered.push((
                            StructuralEstablishmentRoute::CheckedRequirement {
                                declaration,
                                requirement_identity: name,
                            },
                            issuer.bodies.clone(),
                        ));
                    }
                }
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
            let has_memory_rules = !domain.readers.is_empty()
                || !domain.writers.is_empty()
                || !domain.observations.is_empty();
            let has_consumer_rules = !domain.consumers.is_empty() || domain.auto_cleanup.is_some();
            let has_operation_rules = has_memory_rules || has_consumer_rules;
            let bind_callers = |identities: &mut TerminalIdentityTableBuilder,
                                callers: &[Issuer]|
             -> Checked<
                Vec<(
                    schema_reflection::CallableDescription,
                    StructuralEstablishmentRoute,
                )>,
            > {
                let mut bound = Vec::with_capacity(callers.len());
                for caller in callers {
                    let name = identities.intern(&caller.name);
                    let (description, route) = match caller.kind {
                        RouteKind::Requirement { boundary: true } => (
                            (
                                true,
                                [
                                    format!("side_table::boundary::{}", caller.name).into_bytes(),
                                    caller.name.as_bytes().to_vec(),
                                    b"side-table-v1".to_vec(),
                                ],
                            ),
                            boundary_route(identities, caller, name),
                        ),
                        RouteKind::Requirement { boundary: false } => (
                            (
                                true,
                                [
                                    caller.name.as_bytes().to_vec(),
                                    caller.name.as_bytes().to_vec(),
                                    b"side-table-v1".to_vec(),
                                ],
                            ),
                            StructuralEstablishmentRoute::CheckedRequirement {
                                declaration: NominalDeclarationIdentity::new(name),
                                requirement_identity: name,
                            },
                        ),
                        RouteKind::Exact => {
                            use application_identity::type_identity::{
                                encoding::{atom, compound},
                                vocabulary::IndexForm,
                            };
                            let revision_bytes = caller
                                .revision_source
                                .as_deref()
                                .unwrap_or(b"side-table-v1");
                            if caller.bodies.is_empty() {
                                let owner_str =
                                    caller.declaration.as_deref().ok_or_else(unsupported)?;
                                let entry_str = owner_str.to_owned();
                                let path = caller
                                    .exact_path
                                    .as_deref()
                                    .map(std::borrow::Cow::Borrowed)
                                    .unwrap_or_else(|| {
                                        std::borrow::Cow::Owned(format!(
                                            "side_table::unselected::{}",
                                            caller.name
                                        ))
                                    });
                                let callable_str = format!("machine {path}");
                                let owner_id = identities.intern(owner_str);
                                let callable_id = identities.intern(&callable_str);
                                let applied = compound(
                                    IndexForm::StaticApplication,
                                    [
                                        atom(IndexForm::ConstName, owner_str),
                                        atom(IndexForm::ConstName, &entry_str),
                                        atom(IndexForm::ConstName, &callable_str),
                                    ],
                                );
                                bound.push((
                                    (
                                        false,
                                        [
                                            path.as_bytes().to_vec(),
                                            applied.into_bytes(),
                                            revision_bytes.to_vec(),
                                        ],
                                    ),
                                    StructuralEstablishmentRoute::ExactMachine {
                                        declaration: NominalDeclarationIdentity::new(owner_id),
                                        machine_identity: callable_id,
                                    },
                                ));
                            } else {
                                for &body in &caller.bodies {
                                    let declaration = declarations
                                        .get(body.get() as usize - 1)
                                        .filter(|declaration| declaration.machine_id() == body)
                                        .ok_or_else(|| foreign("missing caller declaration"))?;
                                    let (
                                        owner_str,
                                        entry_str,
                                        semantic_str,
                                        callable_str,
                                        owner_id,
                                        callable_id,
                                    ) = declaration
                                        .caller_identities(identities)
                                        .ok_or_else(unsupported)?;
                                    let applied = compound(
                                        IndexForm::StaticApplication,
                                        [
                                            atom(IndexForm::ConstName, &owner_str),
                                            atom(IndexForm::ConstName, &entry_str),
                                            atom(IndexForm::ConstName, &callable_str),
                                        ],
                                    );
                                    bound.push((
                                        (
                                            false,
                                            [
                                                semantic_str.into_bytes(),
                                                applied.into_bytes(),
                                                revision_bytes.to_vec(),
                                            ],
                                        ),
                                        StructuralEstablishmentRoute::ExactMachine {
                                            declaration: NominalDeclarationIdentity::new(owner_id),
                                            machine_identity: callable_id,
                                        },
                                    ));
                                }
                            }
                            continue;
                        }
                        RouteKind::Boundary { ref applications } => {
                            use application_identity::type_identity::{
                                encoding::{atom, compound},
                                vocabulary::IndexForm,
                            };
                            let owner_str =
                                caller.declaration.as_deref().ok_or_else(unsupported)?;
                            let owner_id = identities.intern(owner_str);
                            let semantic_str = format!("side_table::boundary::{}", caller.name);
                            let revision_bytes = caller
                                .revision_source
                                .as_deref()
                                .unwrap_or(b"side-table-v1");
                            let mut add_boundary_caller = |callable_str: &str| {
                                let callable_id = identities.intern(callable_str);
                                let applied = compound(
                                    IndexForm::StaticApplication,
                                    [
                                        atom(IndexForm::ConstName, owner_str),
                                        atom(IndexForm::ConstName, owner_str),
                                        atom(IndexForm::ConstName, callable_str),
                                    ],
                                );
                                bound.push((
                                    (
                                        false,
                                        [
                                            semantic_str.as_bytes().to_vec(),
                                            applied.into_bytes(),
                                            revision_bytes.to_vec(),
                                        ],
                                    ),
                                    StructuralEstablishmentRoute::ExactMachine {
                                        declaration: NominalDeclarationIdentity::new(owner_id),
                                        machine_identity: callable_id,
                                    },
                                ));
                            };
                            if applications.is_empty() {
                                add_boundary_caller(&caller.name);
                            } else {
                                for application in applications {
                                    add_boundary_caller(application);
                                }
                            }
                            continue;
                        }
                    };
                    bound.push((description, route));
                }
                bound.sort_unstable_by(|left, right| left.0.cmp(&right.0));
                bound.dedup_by(|left, right| left.0 == right.0);
                Ok(bound)
            };
            let proposition = domain.predicate.clone();
            match domain.carrier {
                ValueType::Scalar(carrier, _) => {
                    if has_memory_rules {
                        return Err(unsupported());
                    }
                    let access_policy = if has_consumer_rules {
                        use application_identity::type_identity::{
                            compiler_type_identity, compiler_type_name,
                        };
                        use schema_reflection::{
                            BuiltinTypeAtom, DeclarationDescription, SchemaNode, SchemaNodeHandle,
                            SchemaQueryAuthority, SchemaShape, SemanticSchemaGraph,
                        };
                        use semantic_vocabulary::{IeeeFloatFormat, IntegerSign, IntegerWidth};
                        let atom = match carrier {
                            semantic_vocabulary::ScalarType::UnsizedBoolean
                            | semantic_vocabulary::ScalarType::BooleanBits(_) => {
                                Some(BuiltinTypeAtom::Bool)
                            }
                            semantic_vocabulary::ScalarType::Integer(integer) => {
                                if integer.is_address() {
                                    (integer.sign() == IntegerSign::Unsigned)
                                        .then_some(BuiltinTypeAtom::Address)
                                } else {
                                    match integer.width() {
                                        Some(IntegerWidth::Bits(bits)) => {
                                            let sign = match integer.sign() {
                                                IntegerSign::Signed => {
                                                    numerics::integer_carrier::IntegerSign::Signed
                                                }
                                                IntegerSign::Unsigned => {
                                                    numerics::integer_carrier::IntegerSign::Unsigned
                                                }
                                            };
                                            numerics::integer_carrier::FixedInteger::new(
                                                sign,
                                                bits.into(),
                                            )
                                            .map(BuiltinTypeAtom::Integer)
                                        }
                                        _ => None,
                                    }
                                }
                            }
                            semantic_vocabulary::ScalarType::IeeeFloat(
                                IeeeFloatFormat::Binary32,
                            ) => Some(BuiltinTypeAtom::F32),
                            semantic_vocabulary::ScalarType::IeeeFloat(
                                IeeeFloatFormat::Binary64,
                            ) => Some(BuiltinTypeAtom::F64),
                            semantic_vocabulary::ScalarType::Callable(_) => None,
                        }
                        .ok_or_else(unsupported)?;
                        let type_identity = atom.identity();
                        let owner_identity: std::sync::Arc<str> =
                            compiler_type_name(&type_identity).into();
                        let declaration = DeclarationDescription {
                            owner_identity: std::sync::Arc::clone(&owner_identity),
                            identity_is_hermetic: true,
                            name: atom.symbol_name().as_ref().into(),
                            shape: SchemaShape::Primitive(atom),
                            supply: "".into(),
                            multiplicity: "Copy".into(),
                            type_parameters: Vec::new(),
                            lifetime_parameters: Vec::new(),
                            application_identity: Some(
                                compiler_type_identity(&type_identity).into(),
                            ),
                            parameter_references: Vec::new(),
                            members: Vec::new(),
                            retired_identities: Vec::new(),
                        };
                        let schema = SemanticSchemaGraph::from_nodes(
                            vec![SchemaNode::Invalid, SchemaNode::Declaration(declaration)],
                            SchemaNodeHandle::from_index(1),
                            SchemaQueryAuthority::ForeignScope {
                                requester_identity: owner_identity,
                            },
                            Vec::new(),
                        )
                        .map_err(|_| unsupported())?;
                        let mut consumers = Vec::with_capacity(domain.consumers.len());
                        for row in &domain.consumers {
                            consumers.push(bind_callers(&mut self.identities, row)?);
                        }
                        consumers.sort_unstable_by(|left, right| {
                            left.iter()
                                .map(|caller| &caller.0)
                                .cmp(right.iter().map(|caller| &caller.0))
                        });
                        consumers.dedup_by(|left, right| {
                            left.len() == right.len()
                                && left.iter().zip(right.iter()).all(
                                    |(left_caller, right_caller)| left_caller.0 == right_caller.0,
                                )
                        });
                        let auto_cleanup = domain
                            .auto_cleanup
                            .as_ref()
                            .map(|cleanup| {
                                let mut bound = bind_callers(
                                    &mut self.identities,
                                    std::slice::from_ref(cleanup),
                                )?;
                                bound.pop().ok_or_else(unsupported)
                            })
                            .transpose()?;
                        Some(terminal_psi::StructuralDomainAccessPlan {
                            schema,
                            issuance: None,
                            readers: Vec::new(),
                            writers: Vec::new(),
                            consumers,
                            auto_cleanup,
                            observations: Vec::new(),
                            reach: access_vocabulary::BoundaryReach::from_services([]),
                        })
                    } else {
                        None
                    };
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
                        access_policy,
                        establishment_routes: domain.restricted.then_some(routes),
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
                    // Only([]) has no direct route to carry the policy's
                    // issuance decision. Retain the evaluated empty list so
                    // consumers can distinguish it from a missing policy.
                    let sealed_without_routes = domain.restricted && domain.routes.is_empty();
                    let access_policy = if has_operation_rules
                        || sealed_without_routes
                        || has_consumer_rules
                    {
                        use schema_reflection::{
                            DeclarationDescription, FieldDescription, SchemaNode, SchemaNodeHandle,
                            SchemaQueryAuthority, SchemaShape, SemanticSchemaGraph,
                        };
                        let carrier_type = structural_types
                            .iter_mut()
                            .find(|ty| ty.id == carrier)
                            .ok_or_else(|| foreign("missing structural carrier declaration"))?;
                        if carrier_type.declaration_identity
                            == terminal_psi::TerminalIdentityIndex::ABSENT
                        {
                            carrier_type.declaration_identity = carrier_type.identity;
                        }
                        let schema_shape = match &mut carrier_type.shape {
                            terminal_psi::StructuralTypeShape::Record { fields, .. } => {
                                for field in fields.iter_mut() {
                                    if field.declaration_identity
                                        == terminal_psi::TerminalIdentityIndex::ABSENT
                                    {
                                        field.declaration_identity = field.identity;
                                    }
                                }
                                SchemaShape::Record
                            }
                            terminal_psi::StructuralTypeShape::Sum { cases } => {
                                for case in cases.iter_mut() {
                                    if case.declaration_identity
                                        == terminal_psi::TerminalIdentityIndex::ABSENT
                                    {
                                        case.declaration_identity = case.identity;
                                    }
                                    for field in case.fields.iter_mut() {
                                        if field.declaration_identity
                                            == terminal_psi::TerminalIdentityIndex::ABSENT
                                        {
                                            field.declaration_identity = field.identity;
                                        }
                                    }
                                }
                                SchemaShape::Sum
                            }
                            terminal_psi::StructuralTypeShape::FixedArray { .. }
                            | terminal_psi::StructuralTypeShape::ElementView { .. }
                            | terminal_psi::StructuralTypeShape::ByteSequence(_)
                            | terminal_psi::StructuralTypeShape::Opaque
                            | terminal_psi::StructuralTypeShape::BorrowingOpaque { .. } => {
                                SchemaShape::Empty
                            }
                            _ => return Err(unsupported()),
                        };
                        let owner_identity: std::sync::Arc<str> = self
                            .identities
                            .text(carrier_type.declaration_identity)
                            .map(std::sync::Arc::from)
                            .unwrap_or_else(|| std::sync::Arc::clone(&record.identity));
                        let mut nodes = vec![SchemaNode::Invalid];
                        let root = SchemaNodeHandle::from_index(1);
                        nodes.push(SchemaNode::Declaration(DeclarationDescription {
                            owner_identity,
                            identity_is_hermetic: true,
                            name: std::sync::Arc::clone(&record.identity),
                            shape: schema_shape,
                            supply: "".into(),
                            multiplicity: match record.multiplicity {
                                terminal_psi::StructuralMultiplicity::Unrestricted => "copy",
                                terminal_psi::StructuralMultiplicity::Affine => "affine",
                                terminal_psi::StructuralMultiplicity::Linear => "linear",
                            }
                            .into(),
                            type_parameters: Vec::new(),
                            lifetime_parameters: Vec::new(),
                            application_identity: Some(std::sync::Arc::clone(&record.identity)),
                            parameter_references: Vec::new(),
                            members: Vec::new(),
                            retired_identities: Vec::new(),
                        }));
                        let mut member_handles = Vec::new();
                        let mut field_coords: Vec<(
                            String,
                            SchemaNodeHandle,
                            Option<Vec<terminal_psi::StructuralPathSegment>>,
                        )> = Vec::new();
                        let mut position = 0u32;
                        match &carrier_type.shape {
                            terminal_psi::StructuralTypeShape::Record { fields, .. } => {
                                let carrier_field_identities: Vec<std::sync::Arc<str>> = fields
                                    .iter()
                                    .map(|field| {
                                        std::sync::Arc::from(
                                            self.identities
                                                .text(field.declaration_identity)
                                                .unwrap_or(""),
                                        )
                                    })
                                    .collect();
                                for (field_index, field) in record.fields().iter().enumerate() {
                                    let member_identity = carrier_field_identities
                                        .get(field_index)
                                        .filter(|id| !id.is_empty())
                                        .cloned()
                                        .unwrap_or_else(|| std::sync::Arc::clone(&field.identity));
                                    let handle = SchemaNodeHandle::from_index(nodes.len() as u32);
                                    nodes.push(SchemaNode::Field(FieldDescription {
                                        name: std::sync::Arc::clone(&field.identity),
                                        member_identity,
                                        declaration_position: position,
                                        stable_number: None,
                                        qualified_type: "".into(),
                                        nominal_references: Vec::new(),
                                        owner_case: SchemaNodeHandle::invalid(),
                                        erased: false,
                                    }));
                                    position += 1;
                                    member_handles.push(handle);
                                    let field_id = self.identities.intern(&field.identity);
                                    field_coords.push((
                                        field.identity.as_ref().to_owned(),
                                        handle,
                                        Some(vec![terminal_psi::StructuralPathSegment::Field(
                                            field_id,
                                        )]),
                                    ));
                                }
                                for erased in record.erased.iter() {
                                    if erased.case.is_some() {
                                        return Err(unsupported());
                                    }
                                    let handle = SchemaNodeHandle::from_index(nodes.len() as u32);
                                    nodes.push(SchemaNode::Field(FieldDescription {
                                        name: std::sync::Arc::clone(&erased.identity),
                                        member_identity: std::sync::Arc::clone(&erased.identity),
                                        declaration_position: position,
                                        stable_number: None,
                                        qualified_type: "".into(),
                                        nominal_references: Vec::new(),
                                        owner_case: SchemaNodeHandle::invalid(),
                                        erased: true,
                                    }));
                                    position += 1;
                                    member_handles.push(handle);
                                    field_coords.push((
                                        erased.identity.as_ref().to_owned(),
                                        handle,
                                        None,
                                    ));
                                }
                            }
                            terminal_psi::StructuralTypeShape::Sum { cases } => {
                                let case_rows: Vec<(
                                    semantic_vocabulary::StructuralCaseId,
                                    std::sync::Arc<str>,
                                    std::sync::Arc<str>,
                                    Vec<(
                                        terminal_psi::TerminalIdentityIndex,
                                        std::sync::Arc<str>,
                                        std::sync::Arc<str>,
                                    )>,
                                )> = cases
                                    .iter()
                                    .map(|case| {
                                        let case_name: std::sync::Arc<str> = self
                                            .identities
                                            .text(case.identity)
                                            .unwrap_or("")
                                            .into();
                                        let case_declaration = self
                                            .identities
                                            .text(case.declaration_identity)
                                            .filter(|name| !name.is_empty())
                                            .map(std::sync::Arc::from)
                                            .unwrap_or_else(|| std::sync::Arc::clone(&case_name));
                                        let payload = case
                                            .fields
                                            .iter()
                                            .map(|field| {
                                                let fname: std::sync::Arc<str> = self
                                                    .identities
                                                    .text(field.identity)
                                                    .unwrap_or("")
                                                    .into();
                                                let fdecl = self
                                                    .identities
                                                    .text(field.declaration_identity)
                                                    .filter(|name| !name.is_empty())
                                                    .map(std::sync::Arc::from)
                                                    .unwrap_or_else(|| {
                                                        std::sync::Arc::clone(&fname)
                                                    });
                                                (field.identity, fname, fdecl)
                                            })
                                            .collect();
                                        (case.id, case_name, case_declaration, payload)
                                    })
                                    .collect();
                                for (case_id, case_name, case_declaration, payload) in case_rows {
                                    let case_handle =
                                        SchemaNodeHandle::from_index(nodes.len() as u32);
                                    nodes.push(SchemaNode::Case(
                                        schema_reflection::CaseDescription {
                                            member_identity: case_declaration,
                                            name: std::sync::Arc::clone(&case_name),
                                            declaration_position: position,
                                            stable_number: None,
                                            payload_fields: Vec::new(),
                                            retired_payload_identities: Vec::new(),
                                        },
                                    ));
                                    position += 1;
                                    member_handles.push(case_handle);
                                    let mut payload_handles = Vec::with_capacity(payload.len());
                                    for (payload_pos, (field_id, field_name, field_decl)) in
                                        payload.into_iter().enumerate()
                                    {
                                        let fhandle =
                                            SchemaNodeHandle::from_index(nodes.len() as u32);
                                        nodes.push(SchemaNode::Field(FieldDescription {
                                            name: std::sync::Arc::clone(&field_name),
                                            member_identity: field_decl,
                                            declaration_position: payload_pos as u32,
                                            stable_number: None,
                                            qualified_type: "".into(),
                                            nominal_references: Vec::new(),
                                            owner_case: case_handle,
                                            erased: false,
                                        }));
                                        payload_handles.push(fhandle);
                                        field_coords.push((
                                            format!("{case_name}::{field_name}"),
                                            fhandle,
                                            Some(vec![
                                                terminal_psi::StructuralPathSegment::Case(case_id),
                                                terminal_psi::StructuralPathSegment::Field(
                                                    field_id,
                                                ),
                                            ]),
                                        ));
                                    }
                                    if let SchemaNode::Case(case_node) =
                                        &mut nodes[case_handle.index()]
                                    {
                                        case_node.payload_fields = payload_handles;
                                    }
                                }
                            }
                            terminal_psi::StructuralTypeShape::Opaque
                            | terminal_psi::StructuralTypeShape::BorrowingOpaque { .. }
                            | terminal_psi::StructuralTypeShape::Reference { .. }
                            | terminal_psi::StructuralTypeShape::PrimitiveScalar(_)
                            | terminal_psi::StructuralTypeShape::ByteSequence(_)
                            | terminal_psi::StructuralTypeShape::ElementView { .. }
                            | terminal_psi::StructuralTypeShape::FixedArray { .. }
                            | terminal_psi::StructuralTypeShape::Mixed { .. }
                            | terminal_psi::StructuralTypeShape::TargetSum { .. }
                            | terminal_psi::StructuralTypeShape::AtomicCell(_)
                            | terminal_psi::StructuralTypeShape::TypeParameter => {}
                        }
                        if let SchemaNode::Declaration(decl) = &mut nodes[root.index()] {
                            decl.members = member_handles;
                        }
                        let schema = SemanticSchemaGraph::from_nodes(
                            nodes,
                            root,
                            SchemaQueryAuthority::OwningScope {
                                requester_identity: std::sync::Arc::clone(&record.identity),
                            },
                            b"side-table-v1".to_vec(),
                        )
                        .map_err(|_| unsupported())?;
                        let bind_rules = |identities: &mut TerminalIdentityTableBuilder,
                                          rules: &[AccessRule]|
                         -> Checked<
                            Vec<(
                                (
                                    SchemaNodeHandle,
                                    Option<Vec<terminal_psi::StructuralPathSegment>>,
                                ),
                                Vec<(
                                    schema_reflection::CallableDescription,
                                    StructuralEstablishmentRoute,
                                )>,
                            )>,
                        > {
                            let mut rows = Vec::with_capacity(rules.len());
                            for rule in rules {
                                let region = match &rule.region {
                                    PolicyRegion::Subject => (root, Some(Vec::new())),
                                    PolicyRegion::Field { field, .. } => {
                                        let &(_, handle, ref path) = field_coords
                                            .iter()
                                            .find(|(name, _, _)| *name == field.as_ref())
                                            .ok_or_else(unsupported)?;
                                        (handle, path.clone())
                                    }
                                };
                                let callers = bind_callers(identities, &rule.callers)?;
                                rows.push((region, callers));
                            }
                            rows.sort_unstable_by(|left, right| {
                                left.0.0.cmp(&right.0.0).then_with(|| {
                                    left.1
                                        .iter()
                                        .map(|caller| &caller.0)
                                        .cmp(right.1.iter().map(|caller| &caller.0))
                                })
                            });
                            rows.dedup_by(|left, right| {
                                left.0.0 == right.0.0
                                    && left.1.len() == right.1.len()
                                    && left.1.iter().zip(&right.1).all(
                                        |(left_caller, right_caller)| {
                                            left_caller.0 == right_caller.0
                                        },
                                    )
                            });
                            Ok(rows)
                        };
                        let issuance = (domain.restricted
                            && domain
                                .routes
                                .iter()
                                .all(|route| !matches!(route.kind, RouteKind::Exact)))
                        .then(|| bind_callers(&mut self.identities, &domain.routes))
                        .transpose()?;
                        let readers = bind_rules(&mut self.identities, &domain.readers)?;
                        let writers = bind_rules(&mut self.identities, &domain.writers)?;
                        let mut consumers = Vec::with_capacity(domain.consumers.len());
                        for row in &domain.consumers {
                            consumers.push(bind_callers(&mut self.identities, row)?);
                        }
                        consumers.sort_unstable_by(|left, right| {
                            left.iter()
                                .map(|caller| &caller.0)
                                .cmp(right.iter().map(|caller| &caller.0))
                        });
                        consumers.dedup_by(|left, right| {
                            left.len() == right.len()
                                && left.iter().zip(right.iter()).all(
                                    |(left_caller, right_caller)| left_caller.0 == right_caller.0,
                                )
                        });
                        let auto_cleanup = domain
                            .auto_cleanup
                            .as_ref()
                            .map(|cleanup| {
                                let mut bound = bind_callers(
                                    &mut self.identities,
                                    std::slice::from_ref(cleanup),
                                )?;
                                bound.pop().ok_or_else(unsupported)
                            })
                            .transpose()?;
                        let mut observations = Vec::with_capacity(domain.observations.len());
                        for obs in &domain.observations {
                            let region = match &obs.region {
                                PolicyRegion::Subject => (root, Some(Vec::new())),
                                PolicyRegion::Field { field, .. } => {
                                    let &(_, handle, ref path) = field_coords
                                        .iter()
                                        .find(|(name, _, _)| *name == field.as_ref())
                                        .ok_or_else(unsupported)?;
                                    (handle, path.clone())
                                }
                            };
                            observations.push((region, obs.demand));
                        }
                        observations.sort_unstable_by(|left, right| {
                            left.0.0.cmp(&right.0.0).then_with(|| left.1.cmp(&right.1))
                        });
                        observations.dedup();
                        Some(terminal_psi::StructuralDomainAccessPlan {
                            schema,
                            issuance,
                            readers,
                            writers,
                            consumers,
                            auto_cleanup,
                            observations,
                            reach: access_vocabulary::BoundaryReach::from_services([]),
                        })
                    } else {
                        None
                    };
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
                        access_policy,
                        establishment_routes: domain.restricted.then_some(routes),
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
            }
            let source = self.domain_sources.push(DomainSource {
                application: domain.instance,
                label: format!("`{label}`").into_boxed_str(),
            });
            if source != semantic_domain {
                return Err(foreign("issued domain source identity mismatch"));
            }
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

    /// Computes scalar return and cast-completion qualification entries for
    /// `machine` without mutating `self`, so workers can evaluate them in parallel.
    pub fn compute_return_qualifications(
        &self,
        machine: &terminal_psi::TerminalMachine,
        coercions: &[terminal_psi::ScalarQualificationCoercion],
    ) -> Checked<Vec<terminal_psi::ScalarReturnQualification>> {
        use terminal_psi::{
            ScalarReturnOrigin, ScalarReturnQualification, ScalarReturnSite, Terminator,
        };
        if coercions.is_empty()
            && machine
                .result
                .scalar_ref()
                .is_none_or(|result| result.qualifications.is_empty())
        {
            return Ok(Vec::new());
        }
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
        Ok(returns)
    }

    pub fn append_return_qualifications(
        &mut self,
        returns: Vec<terminal_psi::ScalarReturnQualification>,
    ) {
        self.catalog.returns.extend(returns);
    }

    /// Records scalar return and cast-completion qualification entries for
    /// `machine` so the checker can verify each domain against its issuer rules.
    pub fn complete(
        &mut self,
        machine: &terminal_psi::TerminalMachine,
        coercions_start: usize,
    ) -> Checked<()> {
        let coercions = self
            .catalog
            .coercions
            .get(coercions_start..)
            .ok_or_else(|| identity(machine.id, "qualification slice is outside its producer"))?;
        let returns = self.compute_return_qualifications(machine, coercions)?;
        self.catalog.returns.extend(returns);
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
            let Some(domain) = self.structural_domain_row(*id) else {
                continue;
            };
            let Some(routes) = domain.establishment_routes.as_deref() else {
                continue;
            };
            let Some(route) = self.find_structural_issuer_route(machine, *id) else {
                // Non-issuers claim no route; the checker must prove the domain
                // already holds on the cast source.
                continue;
            };
            if domain.content_projection.is_some()
                && !matches!(
                    routes.get(route as usize),
                    Some(StructuralEstablishmentRoute::BoundaryRequirement { .. })
                )
            {
                // A cast can transfer existing content, even in an issuer, but
                // only an admitted boundary requirement or installed entry can
                // introduce a fresh root.
                continue;
            }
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

    /// Returns the declared predicates (remapped to `destination`) for every
    /// scalar domain added when coercing `original` to `updated`, so the
    /// coercion header invariant always retains its arrival proof obligations.
    pub(crate) fn added_scalar_domain_predicates(
        &self,
        machine: MachineId,
        carrier: ScalarType,
        original: Qualification,
        updated: Qualification,
        destination: semantic_vocabulary::ValueId,
    ) -> Checked<Vec<semantic_vocabulary::Proposition>> {
        if original == updated || updated.is_none() {
            return Ok(Vec::new());
        }
        let (before, before_len) = if original.is_none() {
            let sentinel = ScalarDomainId::new(1)
                .ok_or_else(|| identity(machine, "scalar domain sentinel"))?;
            ([sentinel; DomainSet::CAPACITY], 0)
        } else {
            self.resolve_scalar_domains(machine, carrier, original)?
        };
        let (after, after_len) = self.resolve_scalar_domains(machine, carrier, updated)?;
        let before_slice = &before[..before_len];
        let mut predicates = Vec::new();
        for &domain_id in &after[..after_len] {
            if before_slice.binary_search(&domain_id).is_ok() {
                continue;
            }
            if let Some(domain) = self.scalar_domain_row(domain_id)
                && let Some(predicate) = &domain.predicate
            {
                let expected = predicate
                    .proposition
                    .clone()
                    .remapped_value_ids(|_| destination)
                    .map_err(|detail| identity(machine, detail))?;
                predicates.push(expected);
            }
        }
        Ok(predicates)
    }

    /// Resolves an already-interned scalar qualification set without mutating `self`.
    /// Returns `Ok(None)` when a new policy domain or qualification set must be interned
    /// serially in deterministic machine order.
    pub fn lookup_scalar_read_only(
        &self,
        machine: MachineId,
        carrier: ScalarType,
        qualification: Qualification,
    ) -> Checked<Option<ScalarQualificationSetId>> {
        let foreign = |detail| identity(machine, detail);
        if qualification.policy.is_none() && qualification.domains.is_empty() {
            return Ok(Some(ScalarQualificationSetId::ZERO));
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
            let Some(&(_, _, id)) = self
                .policies
                .iter()
                .find(|(ty, declared, _)| *ty == carrier && *declared == policy)
            else {
                let ScalarType::Integer(_) = carrier else {
                    return Err(foreign("arithmetic policy on a noninteger carrier"));
                };
                return Ok(None);
            };
            domains[len] = id;
            len += 1;
        }
        let resolved = &mut domains[..len];
        if resolved.len() > 1 && !resolved.is_sorted() {
            resolved.sort_unstable();
        }
        Ok(self.find_scalar_set_id(resolved))
    }

    pub fn scalar(
        &mut self,
        machine: MachineId,
        carrier: ScalarType,
        qualification: Qualification,
    ) -> Checked<ScalarQualificationSetId> {
        let foreign = |detail| identity(machine, detail);
        if qualification.policy.is_none() && qualification.domains.is_empty() {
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
                    let source = self.domain_sources.push(DomainSource {
                        application: DomainInstance {
                            declaration: symbols::SymbolHandle::invalid(),
                            identity: semantic_vocabulary::SemanticDomainId(0),
                        },
                        label: format!("`{identity}`").into_boxed_str(),
                    });
                    if source != semantic_domain {
                        return Err(foreign("scalar policy source identity mismatch"));
                    }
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

    /// Mirrors arithmetic-policy and user scalar domains onto `PrimitiveScalar` storage
    /// records (including element carriers of qualified `FixedArray`/`ElementView` records
    /// and declared primitive scalar homes) so scalar element and reference checks find the
    /// exact structural domain corresponding to each scalar qualification.
    pub(crate) fn mirror_policy_primitive_domains(
        &mut self,
        applications: &[ScalarApplication],
        machine: MachineId,
        records: &arena::IdTable<StructuralTypeId, crate::RecordType>,
        primitive_homes: &[(ValueType, std::sync::Arc<str>, StructuralTypeId)],
    ) -> Checked<()> {
        let mut pending: Vec<(
            StructuralTypeId,
            ScalarType,
            Option<DomainInstance>,
            ScalarDomainId,
        )> = Vec::new();
        let mut collect = |carrier_id: StructuralTypeId,
                           scalar_type: ScalarType,
                           qualification: Qualification| {
            if let Some(policy) = qualification.policy
                && let Some(&(_, _, scalar_id)) = self
                    .policies
                    .iter()
                    .find(|&&(ty, declared, _)| ty == scalar_type && declared == policy)
            {
                pending.push((carrier_id, scalar_type, None, scalar_id));
            }
            for instance in qualification.domains.members() {
                if let Some(&(_, scalar_id)) = self
                    .domains
                    .iter()
                    .find(|&&(declared, _)| declared == instance)
                {
                    pending.push((carrier_id, scalar_type, Some(instance), scalar_id));
                }
            }
        };
        for (carrier_id, record) in records.iter() {
            match record.shape {
                crate::StorageShape::PrimitiveScalar {
                    scalar_type,
                    qualification,
                } => collect(carrier_id, scalar_type, qualification),

                crate::StorageShape::FixedArray {
                    element,
                    qualification,
                    ..
                }
                | crate::StorageShape::ElementView {
                    element,
                    qualification,
                    ..
                } => {
                    if let Some(elem_record) = records.get(element)
                        && let crate::StorageShape::PrimitiveScalar { scalar_type, .. } =
                            elem_record.shape
                    {
                        collect(element, scalar_type, qualification);
                    }
                }
                crate::StorageShape::Opaque
                | crate::StorageShape::BorrowingOpaque { .. }
                | crate::StorageShape::Record(_)
                | crate::StorageShape::Sum(_)
                | crate::StorageShape::ByteSequence(_)
                | crate::StorageShape::Reference { .. }
                | crate::StorageShape::AtomicCell(..) => {}
            }
        }
        // Plain primitive scalar homes live in `declared.records.primitives`
        // rather than `records`, and still serve as `StorageShape::Reference`
        // referents when lending qualified primitive locals.
        for (value_type, _, carrier_id) in primitive_homes {
            let carrier_id = *carrier_id;
            if records.get(carrier_id).is_some() {
                continue;
            }
            if let ValueType::Scalar(scalar_type, qualification) = *value_type {
                collect(carrier_id, scalar_type, qualification);
            }
        }
        drop(collect);
        for (_, record) in records.iter() {
            let target_scalar_record = match record.shape {
                crate::StorageShape::Reference { referent, .. } => Some(referent),
                crate::StorageShape::ElementView { element, .. }
                | crate::StorageShape::FixedArray { element, .. } => Some(element),
                _ => None,
            };
            if let Some(target) = target_scalar_record
                && let Some(ref_record) = records.get(target)
                && let crate::StorageShape::PrimitiveScalar { scalar_type, .. } = ref_record.shape
            {
                for &(instance, scalar_id) in &self.domains {
                    if self
                        .scalar_domain_row(scalar_id)
                        .is_some_and(|row| row.carrier == scalar_type)
                    {
                        pending.push((target, scalar_type, Some(instance), scalar_id));
                    }
                }
            }
        }
        for (value_type, _, carrier_id) in primitive_homes {
            let carrier_id = *carrier_id;
            if records.get(carrier_id).is_some() {
                continue;
            }
            if let ValueType::Scalar(scalar_type, _) = *value_type {
                for &(instance, scalar_id) in &self.domains {
                    if self
                        .scalar_domain_row(scalar_id)
                        .is_some_and(|row| row.carrier == scalar_type)
                    {
                        pending.push((carrier_id, scalar_type, Some(instance), scalar_id));
                    }
                }
            }
        }
        // A cast on a loan qualifies the original storage path. Declare
        // only those applications actually used by borrowed scalar casts.
        for application in applications {
            for &carrier in &application.borrowed_carriers {
                let Some(&(_, domain)) = self
                    .domains
                    .iter()
                    .find(|(instance, _)| *instance == application.instance)
                else {
                    return Err(identity(machine, "missing borrowed scalar application"));
                };
                pending.push((
                    carrier,
                    application.carrier,
                    Some(application.instance),
                    domain,
                ));
            }
        }
        for (carrier_id, scalar_type, instance_opt, scalar_id) in pending {
            let carrier_identity = if let Some(record) = records.get(carrier_id) {
                record.identity.as_ref()
            } else if let Some((_, home, _)) =
                primitive_homes.iter().find(|&&(_, _, id)| id == carrier_id)
            {
                home.as_ref()
            } else {
                continue;
            };
            let Some(scalar_row) = self.scalar_domain_row(scalar_id).cloned() else {
                continue;
            };
            let closure = scalar_row
                .required_domain_closure(&self.catalog.domains)
                .map(|rows| rows.into_iter().cloned().collect::<Vec<_>>())
                .unwrap_or_else(|| vec![scalar_row.clone()]);
            for row in closure {
                let semantic_domain = row.semantic_domain;
                let existing_id = self
                    .structural
                    .iter()
                    .find(|existing| {
                        existing.carrier == carrier_id
                            && existing.semantic_domain == semantic_domain
                    })
                    .map(|existing| existing.id);
                let struct_id = if let Some(existing_id) = existing_id {
                    existing_id
                } else {
                    let struct_id = StructuralDomainId::new(self.structural.len() as u64 + 1)
                        .ok_or_else(|| {
                            crate::publication::identity(
                                machine,
                                "primitive policy domain identity overflow",
                            )
                        })?;
                    let subject = crate::body::self_place().ok_or_else(|| {
                        crate::publication::identity(
                            machine,
                            "primitive policy domain subject identity",
                        )
                    })?;
                    let predicate = match &row.predicate {
                        Some(pred) => {
                            let Ok(proposition) =
                                terminal_semantics::lift_scalar_predicate_to_primitive_place(
                                    scalar_type,
                                    pred.subject,
                                    subject,
                                    &pred.proposition,
                                )
                            else {
                                continue;
                            };
                            Some(StructuralDomainPredicate {
                                subject,
                                proposition,
                            })
                        }
                        None if row.establishment_routes.is_none()
                            && row.has_no_required_memberships() =>
                        {
                            Some(StructuralDomainPredicate {
                                subject,
                                proposition: semantic_vocabulary::Proposition::Truth,
                            })
                        }
                        None => None,
                    };
                    let subject_identity = self.identities.intern(carrier_identity);
                    let identity = match self.identities.text(row.identity) {
                        Some(family) => {
                            let qualified =
                                terminal_psi::StructuralDomainDeclaration::carrier_qualified_identity(
                                    family,
                                    carrier_identity,
                                );
                            self.identities.intern(&qualified)
                        }
                        None => row.identity,
                    };
                    self.structural.push(StructuralDomainDeclaration {
                        subject_identity,
                        access_policy: row.access_policy.clone(),
                        required_memberships: row.required_memberships.clone(),
                        complete_predicate_theory: predicate.is_some(),
                        predicate,
                        id: struct_id,
                        semantic_domain,
                        identity,
                        carrier: carrier_id,
                        content_projection: None,
                        byte_predicate: None,
                        establishment_routes: row.establishment_routes.clone(),
                    });
                    struct_id
                };
                if row.id == scalar_id
                    && let Some(instance) = instance_opt
                    && !self
                        .structural_domains
                        .iter()
                        .any(|&(inst, car, _)| inst == instance && car == carrier_id)
                {
                    self.structural_domains
                        .push((instance, carrier_id, struct_id));
                    let entries = &self.structural_domains;
                    ensure_open_slots(
                        &mut self.structural_domain_slots,
                        entries.len(),
                        |entry_index| {
                            qualification_hash(&(entries[entry_index].0, entries[entry_index].1))
                        },
                    );
                    let mirrored_issuers: Vec<_> = self
                        .issuers
                        .iter()
                        .filter_map(|&(issuer_machine, dom, route)| {
                            (dom == scalar_id).then_some((issuer_machine, route))
                        })
                        .collect();
                    for (issuer_machine, route) in mirrored_issuers {
                        self.push_structural_issuer(issuer_machine, struct_id, route);
                    }
                }
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::body::{Policy, Qualification};
    use semantic_vocabulary::{IntegerSign, IntegerType, ScalarType};

    fn empty_qualifications() -> Qualifications {
        Qualifications::declare(
            TerminalIdentityTable::default(),
            StructuralDomains::default(),
        )
    }

    #[test]
    fn multiple_scalar_policies_keep_domain_sources_aligned() {
        let machine = MachineId::new(1).expect("machine id");
        let mut qualifications = empty_qualifications();
        let u32_carrier = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 32).unwrap());
        let u64_carrier = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());

        let first = qualifications
            .scalar(
                machine,
                u32_carrier,
                Qualification::of_policy(Policy::Wrapping),
            )
            .expect("first scalar policy should register cleanly");
        let second = qualifications
            .scalar(
                machine,
                u64_carrier,
                Qualification::of_policy(Policy::Wrapping),
            )
            .expect("second scalar policy carrier must not desync domain_sources");
        let third = qualifications
            .scalar(
                machine,
                u32_carrier,
                Qualification::of_policy(Policy::Saturating),
            )
            .expect("distinct policy on same carrier must stay aligned");
        let cached = qualifications
            .scalar(
                machine,
                u64_carrier,
                Qualification::of_policy(Policy::Wrapping),
            )
            .expect("repeated scalar policy lookup should reuse existing set");

        assert_ne!(first, second);
        assert_ne!(first, third);
        assert_eq!(second, cached);
        assert_eq!(qualifications.domain_sources.len(), 3);
    }

    #[test]
    fn scalar_policy_on_noninteger_carrier_refuses_as_foreign_identity() {
        let machine = MachineId::new(1).expect("machine id");
        let mut qualifications = empty_qualifications();

        let refusal = qualifications
            .scalar(
                machine,
                ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                Qualification::of_policy(Policy::Wrapping),
            )
            .expect_err("noninteger carrier with arithmetic policy must fail closed");

        assert_eq!(
            refusal.reason,
            terminal_check_tables::RefusalReason::ForeignIdentity
        );
    }
}
