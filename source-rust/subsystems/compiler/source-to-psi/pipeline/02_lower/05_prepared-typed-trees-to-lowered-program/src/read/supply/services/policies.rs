//! Declaration reach/effect policies, known-axis tracking, and requirement retention.

use arena::IdTable;
use semantic_vocabulary::{ContractId, MachineId, ServiceReachId};
use terminal_check_tables::Checked;
use terminal_psi::TerminalCallableTermination;

use super::call_collector::Use;
use super::{invocations, termination, unavailable};
use crate::body::CallTarget;
use crate::publication::identity as foreign;
use crate::publication::reach::{SourceEnvelope, SourceInvocation as Invocation};
use crate::read::Program;
use crate::source_state::signature::StateSignature;

impl Program<'_> {
    pub(super) fn declaration_axes(
        &self,
        caller: MachineId,
        contract: ContractId,
        policies: &IdTable<ContractId, Policy>,
        known: &IdTable<MachineId, KnownAxes>,
    ) -> Checked<KnownAxes> {
        let policy = policies
            .get(contract)
            .ok_or_else(|| foreign(caller, "selected public contract lost its declared policy"))?;
        match self.declarations.get(contract).map(|row| &row.selection) {
            Some(Some(selection)) => known
                .get(selection.body)
                .map(|axes| axes.with_policy(policy))
                .ok_or_else(|| {
                    foreign(
                        caller,
                        "selected public contract lost its implementation bounds",
                    )
                }),
            Some(None) => Ok(KnownAxes::of_policy(policy)),
            None => Err(foreign(
                caller,
                "public contract lost its selection coordinate",
            )),
        }
    }

    pub(super) fn declaration_policies(&self) -> Checked<IdTable<ContractId, Policy>> {
        let diagnostic = MachineId::new(1).expect("nonzero diagnostic identity");
        let mut policies = IdTable::default();
        for (contract, declaration) in self.declarations.iter() {
            let signature = &declaration.signature;
            let envelope = &declaration.envelope;
            let policy = Policy {
                reach: (declaration.selection.is_none()
                    && matches!(signature.reaches, crate::Ceiling::Authored(_)))
                .then(|| envelope.service_reach.clone()),
                invokes: matches!(signature.invokes, crate::Ceiling::Authored(_))
                    .then(|| envelope.invocations.clone()),
                suspends: signature.operational.suspension,
                blocks: signature.operational.blocking,
                termination: envelope.termination.clone(),
            };
            if declaration.selection.is_none()
                && (policy.reach.is_none()
                    || policy.invokes.is_none()
                    || policy.suspends.is_none()
                    || policy.blocks.is_none())
            {
                return Err(unavailable(
                    diagnostic,
                    "unselected public contract retains an open operational axis",
                ));
            }
            if policies.push(policy) != contract {
                return Err(foreign(
                    diagnostic,
                    "public contract policy lost its exact coordinate",
                ));
            }
        }
        Ok(policies)
    }

    pub(in crate::read) fn retain_requirement_policy(
        &mut self,
        id: MachineId,
        signature: &StateSignature,
        source_owner: symbols::SymbolHandle,
    ) -> Checked<()> {
        let parameters = self
            .typed
            .state_parameters
            .span(signature.parameters)
            .ok_or_else(|| foreign(id, "requirement policy has a stale parameter span"))?;
        let authored = self
            .typed
            .signature_invokes
            .span(signature.invokes)
            .ok_or_else(|| foreign(id, "requirement policy has a stale invocation span"))?;
        // A requirement's written reach is a ceiling on admitted
        // implementations (`effects.md`, `conformances.md`). A concrete
        // member keeps its own authored ceiling or inferred body reach,
        // while the requirement itself keeps its declared bound.
        let reach = if source_owner != signature.symbol {
            crate::publication::reach::written_ceiling(self.typed, id, source_owner)?
        } else {
            crate::publication::reach::authored_source_ceiling(
                self.typed,
                id,
                signature.symbol,
                signature.service_reach_row,
            )?
        };
        let policy = Policy {
            reach,
            invokes: Some(invocations(self.typed, id, authored, parameters)?),
            suspends: Some(signature.suspends),
            blocks: Some(signature.blocks),
            termination: termination(id, &signature.termination_guarantee)?,
        };
        while self.declared_envelope_policies.len() < id.get() as usize {
            self.declared_envelope_policies.push(None);
        }
        let saved = self
            .declared_envelope_policies
            .get_mut(id)
            .ok_or_else(|| foreign(id, "requirement policy has no exact callable row"))?;
        if saved.is_some() {
            return Err(foreign(id, "requirement policy was already retained"));
        }
        *saved = Some(policy);
        Ok(())
    }

    pub(in crate::read) fn retain_pure_requirement_policy(&mut self, id: MachineId) -> Checked<()> {
        let policy = Policy {
            reach: Some(Vec::new()),
            invokes: Some(Vec::new()),
            suspends: Some(false),
            blocks: Some(false),
            termination: TerminalCallableTermination::Terminates {
                premises: Vec::new(),
            },
        };
        while self.declared_envelope_policies.len() < id.get() as usize {
            self.declared_envelope_policies.push(None);
        }
        let saved = self
            .declared_envelope_policies
            .get_mut(id)
            .ok_or_else(|| foreign(id, "requirement policy has no exact callable row"))?;
        if saved.is_some() {
            return Err(foreign(id, "requirement policy was already retained"));
        }
        *saved = Some(policy);
        Ok(())
    }

    pub(crate) fn retain_requirement_schema(&mut self, id: MachineId) -> Checked<()> {
        use crate::callables::static_contracts::{
            SourceSchema, SourceSchemaRequirement, SourceServiceCeiling, StaticSourceEnvelope,
        };
        if !self.requirements.contains(&id) {
            return Err(foreign(
                id,
                "an abstract schema names no actual requirement",
            ));
        }
        let policy = self
            .declared_envelope_policies
            .get(id)
            .and_then(Option::as_ref)
            .ok_or_else(|| foreign(id, "abstract requirement lost its source policy"))?;
        let signature = self.machine_signature(id)?;
        let declaration = self.machine_symbol(id)?;
        let abstract_types = signature
            .parameters
            .iter()
            .copied()
            .chain(signature.result)
            .filter_map(|value| match value {
                crate::body::ValueType::Rigid(rigid) => Some(rigid.0),
                _ => None,
            })
            .max()
            .map_or(Some(0), |last| last.checked_add(1))
            .ok_or_else(|| foreign(id, "abstract requirement type namespace overflow"))?;
        let nominal_requirement = match self.typed.retained_static_machine_contract(declaration) {
            Some(crate::source_state::data::MachineParameterContractView::Nominal {
                requirement,
                ..
            }) => Some(requirement.symbol),
            _ => None,
        };
        let source = SourceSchemaRequirement {
            instance: Some((id, nominal_requirement)),
            declaration,
            abstract_types,
            signature: Some(signature.clone()),
            envelope: StaticSourceEnvelope {
                service_reach: match &policy.reach {
                    Some(row) => SourceServiceCeiling::Closed(row.clone()),
                    None => SourceServiceCeiling::Open,
                },
                invocations: policy
                    .invokes
                    .clone()
                    .ok_or_else(|| foreign(id, "abstract requirement lost its invocation bound"))?,
                suspends: policy
                    .suspends
                    .ok_or_else(|| foreign(id, "abstract requirement lost its suspension bound"))?,
                blocks: policy
                    .blocks
                    .ok_or_else(|| foreign(id, "abstract requirement lost its blocking bound"))?,
                termination: policy.termination.clone(),
            },
        };
        let key = |symbol: symbols::SymbolHandle| (symbol.arena_index(), symbol.generation());
        match self
            .static_contracts
            .schemas
            .binary_search_by_key(&key(declaration), |schema| key(schema.declaration))
        {
            Ok(position) => {
                let schema = &mut self.static_contracts.schemas[position];
                if schema
                    .requirements
                    .last()
                    .is_some_and(|row| row.instance.is_some_and(|(earlier, _)| earlier >= id))
                {
                    return Err(foreign(
                        id,
                        "abstract requirement schema was already retained",
                    ));
                }
                schema.requirements.push(source);
            }
            Err(position) => self.static_contracts.schemas.insert(
                position,
                SourceSchema {
                    declaration,
                    requirements: vec![source],
                    bindings: Vec::new(),
                },
            ),
        }
        Ok(())
    }
}

pub(super) fn call_terminates(
    program: &Program<'_>,
    invocation: &Use<'_>,
    named: &IdTable<MachineId, bool>,
) -> bool {
    if let Some(required) = invocation.required_contract {
        return program.declarations.get(required).is_some_and(|contract| {
            matches!(
                contract.envelope.termination,
                TerminalCallableTermination::Terminates { .. }
            )
        });
    }
    match invocation.target {
        CallTarget::Machine(machine) => named.get(*machine) == Some(&true),
        CallTarget::Selected { contract, .. } => program
            .callables
            .contracts
            .get(*contract)
            .is_some_and(|row| {
                matches!(
                    row.envelope.termination,
                    TerminalCallableTermination::Terminates { .. }
                )
            }),
        CallTarget::Boundary { boundary, .. } => {
            program.boundaries.row(*boundary).is_some_and(|row| {
                matches!(
                    row.envelope.termination,
                    TerminalCallableTermination::Terminates { .. }
                )
            })
        }
    }
}

/// A false bit means the corresponding inferred value is still unknown.
/// Body cycles start known and lose knowledge only through an open dependency;
/// the numeric/set fixed point remains separate from this completeness check.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) struct KnownAxes {
    pub(super) reach: bool,
    pub(super) invokes: bool,
    pub(super) suspends: bool,
    pub(super) blocks: bool,
}

impl KnownAxes {
    pub(super) const ALL: Self = Self {
        reach: true,
        invokes: true,
        suspends: true,
        blocks: true,
    };

    pub(super) fn of_policy(policy: &Policy) -> Self {
        Self {
            reach: policy.reach.is_some(),
            invokes: policy.invokes.is_some(),
            suspends: policy.suspends.is_some(),
            blocks: policy.blocks.is_some(),
        }
    }

    pub(super) fn intersect(&mut self, dependency: Self) {
        self.reach &= dependency.reach;
        self.invokes &= dependency.invokes;
        self.suspends &= dependency.suspends;
        self.blocks &= dependency.blocks;
    }

    pub(super) fn with_policy(self, policy: &Policy) -> Self {
        let authored = Self::of_policy(policy);
        Self {
            reach: self.reach || authored.reach,
            invokes: self.invokes || authored.invokes,
            suspends: self.suspends || authored.suspends,
            blocks: self.blocks || authored.blocks,
        }
    }

    pub(super) fn is_complete(self) -> bool {
        self == Self::ALL
    }
}

#[derive(Clone)]
pub(in crate::read) struct Policy {
    pub(super) reach: Option<Vec<ServiceReachId>>,
    pub(super) invokes: Option<Vec<Invocation>>,
    pub(super) suspends: Option<bool>,
    pub(super) blocks: Option<bool>,
    pub(super) termination: TerminalCallableTermination,
}
impl Policy {
    pub(super) fn initial(&self) -> SourceEnvelope {
        SourceEnvelope {
            service_reach: self.reach.clone().unwrap_or_default(),
            invocations: self.invokes.clone().unwrap_or_default(),
            suspends: self.suspends.unwrap_or(false),
            blocks: self.blocks.unwrap_or(false),
            termination: self.termination.clone(),
        }
    }
    pub(super) fn complete(&self, reached: SourceEnvelope) -> SourceEnvelope {
        // Keep authored bounds even when a call exceeds them. The lowered-form
        // checker rejects that actual call at its source position on every axis.
        SourceEnvelope {
            service_reach: self.reach.clone().unwrap_or(reached.service_reach),
            invocations: self.invokes.clone().unwrap_or(reached.invocations),
            suspends: self.suspends.unwrap_or(reached.suspends),
            blocks: self.blocks.unwrap_or(reached.blocks),
            termination: self.termination.clone(),
        }
    }
}
pub(super) fn empty() -> SourceEnvelope {
    SourceEnvelope {
        service_reach: Vec::new(),
        invocations: Vec::new(),
        suspends: false,
        blocks: false,
        termination: TerminalCallableTermination::NotGuaranteed,
    }
}

pub(super) fn union_services(destination: &mut Vec<ServiceReachId>, source: &[ServiceReachId]) {
    union(destination, source);
}

// Keep the original row searchable and stage only absent members in its
// spare tail. Cloning an invocation can also allocate its projection path.
pub(super) fn union<T: Clone + Ord>(destination: &mut Vec<T>, source: &[T]) {
    match source {
        [] => return,
        [value] => {
            if let Err(position) = destination.binary_search(value) {
                destination.insert(position, value.clone());
            }
            return;
        }
        [first, ..]
            if destination.last().is_none_or(|last| last < first)
                && source.windows(2).all(|pair| pair[0] < pair[1]) =>
        {
            destination.extend_from_slice(source);
            return;
        }
        _ => {}
    }

    let original_count = destination.len();
    let mut first_change = original_count;
    for value in source {
        let Err(position) = destination[..original_count].binary_search(value) else {
            continue;
        };
        let staged = &destination[original_count..];
        if staged.last().is_none_or(|last| last < value) {
            destination.push(value.clone());
        } else if let Err(offset) = staged.binary_search(value) {
            destination.insert(original_count + offset, value.clone());
        } else {
            continue;
        }
        first_change = first_change.min(position);
    }

    if first_change == original_count {
        return;
    }
    if destination.len() - original_count == 1 {
        destination[first_change..].rotate_right(1);
    } else {
        destination[first_change..].sort_unstable();
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn overlapping_rows_only_need_room_for_missing_members() {
        let mut services = Vec::with_capacity(5);
        services.extend([1, 3, 5, 7].map(ServiceReachId));
        let capacity = services.capacity();
        union_services(&mut services, &[1, 3, 4, 5, 7].map(ServiceReachId));
        assert_eq!(services, [1, 3, 4, 5, 7].map(ServiceReachId));
        assert_eq!(services.capacity(), capacity);
    }

    #[test]
    fn repeated_invocations_clone_only_the_new_projection() {
        use std::sync::atomic::{AtomicUsize, Ordering};

        static CLONES: AtomicUsize = AtomicUsize::new(0);

        #[derive(PartialEq, Eq, PartialOrd, Ord)]
        struct Projection(u32);

        impl Clone for Projection {
            fn clone(&self) -> Self {
                CLONES.fetch_add(1, Ordering::Relaxed);
                Self(self.0)
            }
        }

        let mut destination = vec![Projection(2), Projection(5)];
        let source = [5, 3, 2, 3].map(Projection);
        union(&mut destination, &source);
        union(&mut destination, &source);
        assert_eq!(CLONES.load(Ordering::Relaxed), 1);
    }

    #[test]
    fn union_matches_all_small_sets_in_both_source_orders() {
        for destination_mask in 0..32 {
            for source_mask in 0..32 {
                let members = |mask: u32| {
                    (0..5)
                        .filter(move |bit| mask & (1 << bit) != 0)
                        .collect::<Vec<_>>()
                };
                let expected = members(destination_mask | source_mask);
                let mut source = members(source_mask);
                let mut destination = members(destination_mask);
                union(&mut destination, &source);
                assert_eq!(destination, expected);

                source.reverse();
                source.extend_from_within(..);
                let mut destination = members(destination_mask);
                union(&mut destination, &source);
                assert_eq!(destination, expected);
            }
        }
    }

    #[test]
    fn sorted_unions_keep_empty_single_and_multi_sets_canonical() {
        let mut services = Vec::new();
        union_services(&mut services, &[]);
        assert!(services.is_empty());
        union_services(&mut services, &[ServiceReachId(5)]);
        union_services(&mut services, &[ServiceReachId(2)]);
        union_services(&mut services, &[ServiceReachId(5)]);
        union_services(
            &mut services,
            &[ServiceReachId(9), ServiceReachId(2), ServiceReachId(7)],
        );
        union_services(&mut services, &[ServiceReachId(2), ServiceReachId(7)]);
        assert_eq!(
            services,
            vec![
                ServiceReachId(2),
                ServiceReachId(5),
                ServiceReachId(7),
                ServiceReachId(9),
            ]
        );

        let mut values = Vec::new();
        union(&mut values, &[]);
        union(&mut values, &[4u32]);
        union(&mut values, &[1u32]);
        union(&mut values, &[4u32]);
        union(&mut values, &[3u32, 1u32, 2u32]);
        union(&mut values, &[2u32, 3u32]);
        assert_eq!(values, vec![1u32, 2u32, 3u32, 4u32]);
    }
}
