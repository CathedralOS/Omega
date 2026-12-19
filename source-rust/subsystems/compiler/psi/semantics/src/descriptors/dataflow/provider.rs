// Substitutes and queries `DescriptorProviderOrigin` values, flattening transitive
// lifetime dependencies across provider and produced-contents boundaries.

use super::engine::{DescriptorReadDepth, Origin, OriginSet, State, Value};
use super::*;

impl<Dependency> DescriptorProviderOrigin<Dependency> {
    pub(crate) fn map_dependencies<Mapped>(
        &self,
        mut map: impl FnMut(&Dependency) -> Option<Mapped>,
    ) -> Option<DescriptorProviderOrigin<Mapped>> {
        Some(DescriptorProviderOrigin {
            boundary: self.boundary,
            output: self.output.clone(),
            invocations: self.invocations.clone(),
            projection: self.projection.clone(),
            lifetime_dependencies: self
                .lifetime_dependencies
                .iter()
                .map(|debt| {
                    Some(DescriptorLifetimeDebt {
                        origin: map(&debt.origin)?,
                        access: debt.access,
                    })
                })
                .collect::<Option<_>>()?,
            is_access_view: self.is_access_view,
        })
    }
}

impl DescriptorAnalysis<'_> {
    /// The permission of a provider-returned descriptor immediately before
    /// this action. Earlier cleanups on the same edge may have replaced it.
    pub fn provider_access_at_invocation(
        &mut self,
        module: &terminal_psi::TerminalModule,
        machine: &terminal_psi::TerminalMachine,
        position: DescriptorPosition,
        action: DescriptorInvocationOwner,
        descriptor: &DescriptorLocation,
    ) -> Result<Option<terminal_psi::StructuralAccess>, &'static str> {
        self.dataflow
            .prepare_states(machine.id)
            .ok_or("provider descriptor has no checked snapshots")?;
        let body = self
            .dataflow
            .machine(machine.id)
            .ok_or("provider descriptor machine is absent")?;
        let state = self
            .dataflow
            .invocation_state(machine.id, position, action)
            .ok_or("provider descriptor action has no reachable prestate")?;
        let Some(origins) = self
            .dataflow
            .read(body, state, descriptor)
            .and_then(|value| self.dataflow.symbolic(body, value))
        else {
            return Ok(None);
        };
        self.provider_access_for_origins(module, machine, descriptor, &origins)
    }

    /// Check a provider's grant independently of storage alternatives at a join.
    /// The caller supplies the provider origins of this exact descriptor.
    pub fn provider_access_for_origins(
        &self,
        module: &terminal_psi::TerminalModule,
        machine: &terminal_psi::TerminalMachine,
        descriptor: &DescriptorLocation,
        origins: &[DescriptorSourceOrigin],
    ) -> Result<Option<terminal_psi::StructuralAccess>, &'static str> {
        crate::references::reference_completion::provider_loan_access_indexed(
            module,
            &self.dataflow.type_index,
            machine,
            descriptor,
            origins,
        )
    }
}

impl DescriptorDataflow<'_> {
    pub(crate) fn substitute_lifetime_dependencies(
        &self,
        machine: &DescriptorMachine,
        state: &State,
        call: &DescriptorInvocation,
        stored: &[DescriptorLifetimeDebt<DescriptorStoredOrigin>],
        reads: &DescriptorReadDepth<'_>,
    ) -> Option<Vec<DescriptorLifetimeDebt<Origin>>> {
        if stored.is_empty() {
            return Some(Vec::new());
        }
        let mut dependencies = Vec::new();
        for dependency in stored {
            for captured in
                self.substitute_with_depth(machine, state, call, &dependency.origin, reads)?
            {
                match captured {
                    // Flatten nested provider/produced-contents debts into this provider's
                    // dependency list so downstream loan checks see every underlying lender directly.
                    Origin::Provider(previous) => {
                        dependencies.extend(previous.lifetime_dependencies);
                    }
                    Origin::ProducedContents(previous) => {
                        dependencies.extend(previous.lifetime_dependencies);
                    }
                    ordinary => {
                        dependencies.push(DescriptorLifetimeDebt {
                            origin: ordinary,
                            access: dependency.access,
                        });
                    }
                }
            }
        }
        if dependencies.len() > 1 && dependencies.windows(2).any(|pair| pair[0] >= pair[1]) {
            dependencies.sort();
            dependencies.dedup();
        }
        Some(dependencies)
    }

    pub(crate) fn substitute_provider_with_depth(
        &self,
        machine: &DescriptorMachine,
        state: &State,
        call: &DescriptorInvocation,
        provider: &DescriptorProviderOrigin<DescriptorStoredOrigin>,
        reads: &DescriptorReadDepth<'_>,
    ) -> Value {
        let lifetime_dependencies = self.substitute_lifetime_dependencies(
            machine,
            state,
            call,
            &provider.lifetime_dependencies,
            reads,
        )?;
        let mut invocations = Vec::with_capacity(1 + provider.invocations.len());
        invocations.push(DescriptorInvocationSite {
            machine: machine.id,
            owner: call.owner,
        });
        invocations.extend_from_slice(&provider.invocations);
        Some(OriginSet::singleton(Origin::Provider(
            DescriptorProviderOrigin {
                boundary: provider.boundary,
                output: provider.output.clone(),
                invocations,
                projection: provider.projection.clone(),
                lifetime_dependencies,
                is_access_view: provider.is_access_view,
            },
        )))
    }

    pub(crate) fn source_origin(origin: &DescriptorSourceOrigin) -> Option<Origin> {
        Some(match origin {
            DescriptorSourceOrigin::Provider(provider) => {
                Origin::Provider(provider.map_dependencies(Self::source_origin)?)
            }
            DescriptorSourceOrigin::OwnerBacking(held) => {
                Origin::OwnerBacking(held.map_owner(Self::source_origin)?)
            }
            DescriptorSourceOrigin::Backing(origin) => Origin::Backing(origin.clone()),
            DescriptorSourceOrigin::IncomingSlot(location) => Origin::Incoming(location.clone()),
            DescriptorSourceOrigin::IncomingContents { query, projection } => {
                Origin::IncomingContents(query.clone(), projection.clone())
            }
        })
    }
}
