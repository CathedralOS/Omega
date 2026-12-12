//! Static schemas retain open bounds explicitly. Their conformance questions
//! name real selected bodies, independently of runtime callable construction.

use arena::IdTable;
use semantic_vocabulary::MachineId;
use semantic_vocabulary::ServiceReachId;
use symbols::SymbolHandle;
use terminal_check_tables::Checked;
use terminal_psi::{TerminalCallableTermination, TerminalModule};

use crate::Signature;
use crate::publication::identity as foreign;
use crate::publication::reach::{ServiceMap, SourceInvocation};

pub use terminal_check_tables::contracts::{
    StaticCallableEnvelope, StaticConformanceQuestion, StaticImplementation,
    StaticProviderCandidate, StaticRequirementInstance, StaticRequirementSchema,
    StaticSchemaQuestion, StaticServiceCeiling,
};

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum SourceServiceCeiling {
    Open,
    Closed(Vec<ServiceReachId>),
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct StaticSourceEnvelope {
    pub service_reach: SourceServiceCeiling,
    pub invocations: Vec<SourceInvocation>,
    pub suspends: bool,
    pub blocks: bool,
    pub termination: TerminalCallableTermination,
}
impl StaticSourceEnvelope {
    pub(crate) fn publish(
        &self,
        context: MachineId,
        services: &ServiceMap,
    ) -> Checked<StaticCallableEnvelope> {
        let service_reach = match &self.service_reach {
            SourceServiceCeiling::Open => StaticServiceCeiling::Open,
            SourceServiceCeiling::Closed(row) => {
                StaticServiceCeiling::Closed(services.row(context, row)?)
            }
        };
        let invocations = if self.invocations.is_empty() {
            Vec::new()
        } else {
            let mut invocations = self
                .invocations
                .iter()
                .map(|invocation| invocation.try_map_service(|id| services.service(context, *id)))
                .collect::<Checked<Vec<_>>>()?;
            if invocations.len() > 1 {
                if !invocations.is_sorted() {
                    invocations.sort();
                }
                invocations.dedup();
            }
            invocations
        };
        Ok(StaticCallableEnvelope {
            service_reach,
            invocations,
            suspends: self.suspends,
            blocks: self.blocks,
            termination: self.termination.clone(),
        })
    }
    fn service_roots(&self, roots: &mut Vec<ServiceReachId>) {
        if let SourceServiceCeiling::Closed(row) = &self.service_reach {
            roots.extend_from_slice(row);
        }
        roots.extend(
            self.invocations
                .iter()
                .filter_map(|invocation| invocation.service().copied()),
        );
    }
}
#[derive(Debug, Clone)]
pub(crate) struct SourceSchemaRequirement {
    pub instance: Option<(MachineId, Option<SymbolHandle>)>,
    pub declaration: SymbolHandle,
    pub abstract_types: u32,
    /// `None` for a template requirement (`StaticRequirementSchema::signature`).
    pub signature: Option<Signature>,
    pub envelope: StaticSourceEnvelope,
}
#[derive(Debug, Clone)]
pub(crate) struct SourceSchema {
    pub declaration: SymbolHandle,
    pub requirements: Vec<SourceSchemaRequirement>,
    pub bindings: Vec<SourceRecordBinding>,
}
#[derive(Debug, Clone)]
pub(crate) struct SourceRecordBinding {
    pub account: terminal_check_tables::contracts::StaticRecordBinding,
    /// Applied signatures stay with the prepared schema; calls only select a member.
    pub signatures: Vec<crate::source_state::signature::StateSignature>,
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum SourceImplementation {
    Machine(MachineId),
    Parameter(terminal_psi::static_reach::StaticReachParameter),
    Requirement(MachineId),
    Native(SymbolHandle),
}
#[derive(Debug, Clone)]
pub(crate) struct SourceConformance {
    pub declaration: SymbolHandle,
    pub requirement: SymbolHandle,
    pub application: String,
    pub implementation: SourceImplementation,
    /// Checking formals supplied by the selected machine application after its ordinary inputs.
    pub captured_scalars: Vec<semantic_vocabulary::ScalarType>,
    pub signature: Signature,
    pub envelope: StaticSourceEnvelope,
    pub provider: Option<StaticProviderCandidate<SymbolHandle>>,
}
#[derive(Debug, Clone, Copy)]
struct RecordBindingLocation {
    parameter: SymbolHandle,
    schema: SymbolHandle,
    binding: usize,
}

#[derive(Debug, Clone, Default)]
pub(crate) struct StaticContracts {
    pub schemas: Vec<SourceSchema>,
    pub conformances: Vec<SourceConformance>,
    pub formed: Vec<FormedConformance>,
    /// Only prepared record binders are indexed; scalar formals need no rows.
    record_bindings: Vec<RecordBindingLocation>,
}

#[derive(Debug, Clone)]
pub(crate) struct FormedConformance {
    pub declaration: SymbolHandle,
    pub application: Option<String>,
    pub questions: std::ops::Range<usize>,
}

impl StaticContracts {
    pub(crate) fn conformance_position(
        &self,
        declaration: SymbolHandle,
        application: Option<&str>,
    ) -> Result<usize, usize> {
        self.formed.binary_search_by(|row| {
            (symbol_key(row.declaration), row.application.as_deref())
                .cmp(&(symbol_key(declaration), application))
        })
    }

    pub(crate) fn conformance_questions(
        &self,
        declaration: SymbolHandle,
        application: Option<&str>,
    ) -> Option<&[SourceConformance]> {
        let row = self.conformance_position(declaration, application).ok()?;
        self.conformances.get(self.formed[row].questions.clone())
    }
}

fn symbol_key(symbol: SymbolHandle) -> (u32, u32) {
    (symbol.arena_index(), symbol.generation())
}

impl StaticContracts {
    fn record_binding_position(&self, parameter: SymbolHandle) -> Option<(usize, usize)> {
        let position = self
            .record_bindings
            .binary_search_by_key(&symbol_key(parameter), |binding| {
                symbol_key(binding.parameter)
            })
            .ok()?;
        let location = &self.record_bindings[position];
        let schema = self
            .schemas
            .binary_search_by_key(&symbol_key(location.schema), |schema| {
                symbol_key(schema.declaration)
            })
            .ok()?;
        Some((schema, location.binding))
    }

    pub(crate) fn record_binding(&self, parameter: SymbolHandle) -> Option<&SourceRecordBinding> {
        let (schema, binding) = self.record_binding_position(parameter)?;
        self.schemas[schema].bindings.get(binding)
    }

    pub(crate) fn record_binding_mut(
        &mut self,
        parameter: SymbolHandle,
    ) -> Option<&mut SourceRecordBinding> {
        let (schema, binding) = self.record_binding_position(parameter)?;
        self.schemas[schema].bindings.get_mut(binding)
    }

    pub(crate) fn insert_record_binding(
        &mut self,
        declaration: SymbolHandle,
        binding: SourceRecordBinding,
    ) -> Result<(), &'static str> {
        let schema = self
            .schemas
            .binary_search_by_key(&symbol_key(declaration), |schema| {
                symbol_key(schema.declaration)
            })
            .map_err(|_| "static record lost its formed complete schema")?;
        let parameter = binding.account.parameter;
        let parameter_key = symbol_key(parameter);
        let position = match self.record_bindings.last() {
            Some(last) => match symbol_key(last.parameter).cmp(&parameter_key) {
                std::cmp::Ordering::Less => self.record_bindings.len(),
                std::cmp::Ordering::Equal => {
                    return Err("static record binder already has its prepared schema");
                }
                std::cmp::Ordering::Greater => match self
                    .record_bindings
                    .binary_search_by_key(&parameter_key, |binding| symbol_key(binding.parameter))
                {
                    Ok(_) => return Err("static record binder already has its prepared schema"),
                    Err(position) => position,
                },
            },
            None => 0,
        };
        // Schema insertion can move its row; its full handle stays stable. Binding
        // rows are append-only, so their ordinal stays valid as instances are added.
        let location = RecordBindingLocation {
            parameter,
            schema: declaration,
            binding: self.schemas[schema].bindings.len(),
        };
        self.schemas[schema].bindings.push(binding);
        if position == self.record_bindings.len() {
            self.record_bindings.push(location);
        } else {
            self.record_bindings.insert(position, location);
        }
        Ok(())
    }

    pub(crate) fn service_roots(&self, roots: &mut Vec<ServiceReachId>) {
        for schema in &self.schemas {
            for requirement in &schema.requirements {
                requirement.envelope.service_roots(roots);
            }
        }
        for conformance in &self.conformances {
            conformance.envelope.service_roots(roots);
        }
    }
    pub(crate) fn publish(
        &self,
        context: MachineId,
        signatures: &IdTable<MachineId, Signature>,
        outcomes: &IdTable<MachineId, crate::Outcome>,
        records: &crate::lower::places::Records<'_>,
        callables: &crate::callables::CallableNamespace,
        boundaries: &crate::declare::boundaries::BoundaryNamespace,
        services: &ServiceMap,
        qualifications: &mut crate::qualifications::Qualifications,
        module: &mut TerminalModule,
        source_reader: Option<&crate::read::Program<'_>>,
        native: &[crate::ExternalProviderCandidate],
    ) -> Checked<(Vec<StaticSchemaQuestion>, Vec<StaticConformanceQuestion>)> {
        if self.schemas.is_empty() && self.conformances.is_empty() {
            return Ok((Vec::new(), Vec::new()));
        }
        qualifications.identities = std::mem::take(&mut module.identities).into_builder();
        let schemas = self
            .schemas
            .iter()
            .map(|schema| {
                Ok(StaticSchemaQuestion {
                    declaration: schema.declaration,
                    bindings: schema
                        .bindings
                        .iter()
                        .map(|binding| binding.account.clone())
                        .collect(),
                    requirements: schema
                        .requirements
                        .iter()
                        .map(|requirement| {
                            let instance = requirement
                                .instance
                                .map(|(machine, nominal_requirement)| {
                                    // Earlier declaration contracts can shift this contract
                                    // away from the machine ID. Read its allocated ID
                                    // from the machine rows, which are stored in ID order.
                                    let contract = usize::try_from(machine.get() - 1)
                                        .ok()
                                        .and_then(|position| module.machines.get(position))
                                        .filter(|published| published.id == machine)
                                        .ok_or_else(|| {
                                            foreign(
                                                machine,
                                                "requirement lost its published machine contract",
                                            )
                                        })?
                                        .contract
                                        .id;
                                    let signature =
                                        requirement.signature.as_ref().ok_or_else(|| {
                                            foreign(
                                                machine,
                                                "requirement instance lost its source signature",
                                            )
                                        })?;
                                    let reader = source_reader.ok_or_else(|| {
                                        foreign(
                                            machine,
                                            "requirement instance lost its source identity owner",
                                        )
                                    })?;
                                    let member = crate::declare::semantic_identity(
                                        reader.typed,
                                        requirement.declaration,
                                        &mut qualifications.identities,
                                    )
                                    .map_err(|reason| foreign(machine, reason))?;
                                    crate::lower::static_signature_header(
                                        machine,
                                        contract,
                                        signature,
                                        signatures,
                                        outcomes,
                                        records,
                                        callables,
                                        boundaries,
                                        qualifications,
                                    )
                                    .map(|header| {
                                        StaticRequirementInstance {
                                            machine,
                                            nominal_requirement,
                                            member,
                                            scoped_addresses: reader.scoped_input_addresses(
                                                requirement.declaration,
                                                signature,
                                            ),
                                            header,
                                        }
                                    })
                                })
                                .transpose()?;
                            Ok(StaticRequirementSchema {
                                instance,
                                declaration: requirement.declaration,
                                abstract_types: requirement.abstract_types,
                                signature: requirement
                                    .signature
                                    .as_ref()
                                    .map(Signature::static_signature),
                                // An instance read at a call's type arguments
                                // publishes its reach at those arguments, as its
                                // ceiling row does.
                                envelope: requirement.envelope.publish(
                                    requirement.instance.map_or(context, |(machine, _)| machine),
                                    services,
                                )?,
                            })
                        })
                        .collect::<Checked<Vec<_>>>()?,
                })
            })
            .collect::<Checked<Vec<_>>>()?;
        let mut conformances = Vec::with_capacity(self.conformances.len());
        let mut native_index: Option<Vec<((u32, u32), usize)>> = None;
        for source in &self.conformances {
            // A conformance signature has no published machine contract.
            // Keep its proof tied to this local context.
            let required = crate::lower::static_signature_header(
                context,
                semantic_vocabulary::ContractId::new(context.get())
                    .expect("a machine context is nonzero"),
                &source.signature,
                signatures,
                outcomes,
                records,
                callables,
                boundaries,
                qualifications,
            )?;
            let implementation = match source.implementation {
                SourceImplementation::Machine(machine) => {
                    if module.machine(machine).is_none() {
                        return Err(foreign(context, "conformance lost its exact selected body"));
                    }
                    StaticImplementation::Machine(machine)
                }
                SourceImplementation::Parameter(parameter) => {
                    StaticImplementation::Parameter(parameter)
                }
                SourceImplementation::Requirement(requirement) => {
                    if module.machine(requirement).is_none() {
                        return Err(foreign(
                            context,
                            "conformance lost its exact supplying requirement",
                        ));
                    }
                    StaticImplementation::Requirement(requirement)
                }
                SourceImplementation::Native(source) => {
                    let candidate = if native.len() <= 8 {
                        native
                            .iter()
                            .position(|candidate| candidate.source == source)
                    } else {
                        let index = native_index.get_or_insert_with(|| {
                            let mut entries: Vec<((u32, u32), usize)> = native
                                .iter()
                                .enumerate()
                                .map(|(position, candidate)| {
                                    (symbol_key(candidate.source), position)
                                })
                                .collect();
                            entries.sort_unstable();
                            entries.dedup_by_key(|(key, _)| *key);
                            entries
                        });
                        index
                            .binary_search_by_key(&symbol_key(source), |(key, _)| *key)
                            .ok()
                            .map(|pos| index[pos].1)
                    }
                    .ok_or_else(|| {
                        foreign(context, "conformance lost its exact selected native header")
                    })?;
                    StaticImplementation::Native { source, candidate }
                }
            };
            conformances.push(StaticConformanceQuestion {
                declaration: source.declaration,
                requirement: source.requirement,
                application: source.application.clone(),
                implementation,
                captured_scalars: source.captured_scalars.clone(),
                required,
                envelope: source.envelope.publish(context, services)?,
                provider: source
                    .provider
                    .as_ref()
                    .map(|provider| -> Checked<StaticProviderCandidate> {
                        let reader = source_reader.ok_or_else(|| {
                            foreign(
                                context,
                                "static provider lost its immutable source declaration table",
                            )
                        })?;
                        let sources = reader.exact_toolchain_sources().map_err(|_| {
                            foreign(
                                context,
                                "static provider lost its exact toolchain source identities",
                            )
                        })?;
                        let identity = crate::declare::nominal(
                            reader.typed,
                            sources,
                            provider.declaration,
                            &mut qualifications.identities,
                        )
                        .map_err(|reason| foreign(context, reason))?;
                        Ok(StaticProviderCandidate {
                            boundary: provider.boundary,
                            declaration: terminal_psi::NominalDeclarationIdentity::new(identity),
                            provider_identity: provider.provider_identity.clone(),
                            source_requirement: provider.source_requirement.clone(),
                            source_candidate: provider.source_candidate.clone(),
                            package: provider.package,
                        })
                    })
                    .transpose()?,
            });
        }
        module.identities = std::mem::take(&mut qualifications.identities).build();
        Ok((schemas, conformances))
    }
}
