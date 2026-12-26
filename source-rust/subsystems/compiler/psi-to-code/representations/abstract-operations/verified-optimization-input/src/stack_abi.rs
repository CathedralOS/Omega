//! Freeze Wasm import signatures, export order and return conventions during admission.
use super::VerifiedPsiOptimizationInput;
use semantic_vocabulary::{BoundaryMachineId, InvocationSite};
use target_vocabulary::{CompilerBuiltinExecution, FixedActivationCall};

use semantic_vocabulary::{ForeignLocatorCandidate, MachineId};
use target_vocabulary::{BoundarySettlementRealization, NormalizedForeignCallMechanism};
use terminal_psi::{BoundaryMachineResult, BoundaryParameterKind};
use terminal_semantics::inhabitation::{Inhabitation, Status, TerminalContracts};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StackAbi {
    builtins: Vec<(BoundaryMachineId, CompilerBuiltinExecution)>,
    fixed: Vec<(BoundaryMachineId, FixedActivationCall)>,
    installed: Vec<(MachineId, InvocationSite, BoundaryMachineId, MachineId)>,
    imports: Vec<StackImport>,
    functions: Vec<(MachineId, Vec<BoundaryParameterKind>, bool)>,
}

use host_provider_inputs::wasm::{StackImport, StackParameter};
impl StackAbi {
    pub fn builtins(&self) -> &[(BoundaryMachineId, CompilerBuiltinExecution)] {
        &self.builtins
    }
    pub fn fixed(&self) -> &[(BoundaryMachineId, FixedActivationCall)] {
        &self.fixed
    }
    pub fn installed(&self) -> &[(MachineId, InvocationSite, BoundaryMachineId, MachineId)] {
        &self.installed
    }
    pub fn imports(&self) -> &[StackImport] {
        &self.imports
    }
    pub fn function(&self, machine: MachineId) -> Option<(&[BoundaryParameterKind], bool)> {
        let index = self
            .functions
            .binary_search_by_key(&machine, |row| row.0)
            .ok()?;
        let (_, order, empty) = &self.functions[index];
        Some((order, *empty))
    }
}

impl VerifiedPsiOptimizationInput {
    pub fn stack_abi(&self) -> Option<&StackAbi> {
        self.stack_abi.as_deref()
    }

    pub fn bind_stack_abi(
        &mut self,
        providers: &provider_admission::AdmittedNativeProviders<'_>,
    ) -> Result<(), &'static str> {
        let module = self.context().module();
        let contracts = TerminalContracts::new(&module.types.structural_types);
        let inhabitation = Inhabitation::prepare(&contracts)
            .map_err(|_| "cannot establish Wasm return conventions")?;
        let mut functions = Vec::with_capacity(self.plan.functions.len());
        for function in &self.plan.functions {
            let order = &module
                .machine(function.machine)
                .ok_or("missing Wasm callable contract")?
                .contract
                .parameter_order;
            if order.len() != function.parameters.len() + function.structural_parameters.len()
                || order
                    .iter()
                    .filter(|kind| **kind == BoundaryParameterKind::Scalar)
                    .count()
                    != function.parameters.len()
            {
                return Err("Wasm callable order differs from abstract parameters");
            }
            let empty = matches!(&function.result,abstract_operations::AbstractFunctionResult::Structural(result) if inhabitation.status(result.structural_type)==Status::ProvedEmpty);
            functions.push((function.machine, order.clone(), empty));
        }
        functions.sort_unstable_by_key(|row| row.0);
        let mut imports = Vec::new();
        let mut builtins = Vec::new();
        let mut fixed = Vec::new();
        let installed = providers
            .installation
            .as_ref()
            .into_iter()
            .flat_map(|installation| installation.installed_provider_calls())
            .map(|call| {
                (
                    call.caller,
                    call.invocation_site,
                    call.boundary,
                    call.provider.candidate,
                )
            })
            .collect();
        for settlement in &providers.settlements {
            if let provider_admission::AdmittedBoundaryExecution::CompilerBuiltin(builtin) =
                settlement.execution
            {
                builtins.push((settlement.boundary, builtin.execution()));
            }
            let BoundarySettlementRealization::NormalizedForeignCall(binding) =
                &settlement.realization
            else {
                continue;
            };
            if let NormalizedForeignCallMechanism::FixedActivation(call) = &binding.mechanism {
                fixed.push((settlement.boundary, *call));
                continue;
            }
            let Some(locator) = binding.foreign_import_locator() else {
                continue;
            };
            let ForeignLocatorCandidate::WasmImport { module, name } = locator.locator() else {
                return Err("non-Wasm import on stack target");
            };
            let module = std::str::from_utf8(module)
                .map_err(|_| "invalid Wasm import module")?
                .to_owned();
            let name = std::str::from_utf8(name)
                .map_err(|_| "invalid Wasm import name")?
                .to_owned();
            let provider = host_provider_inputs::wasm::WasmProvider::for_import(&module, &name);
            let declaration = self
                .plan
                .boundary_machine(settlement.boundary)
                .ok_or("missing Wasm import declaration")?;
            let mut scalars = declaration.scalar_parameters.iter();
            let mut structures = declaration.structural_parameters.iter();
            let mut parameters = Vec::new();
            for kind in &declaration.parameter_order {
                parameters.push(match kind {
                    BoundaryParameterKind::Scalar => StackParameter::Scalar(
                        *scalars.next().ok_or("missing Wasm scalar parameter")?,
                    ),
                    BoundaryParameterKind::Structural => {
                        structures
                            .next()
                            .ok_or("missing Wasm structural parameter")?;
                        StackParameter::Address
                    }
                });
            }
            if scalars.next().is_some() || structures.next().is_some() {
                return Err("incomplete Wasm import order");
            }
            let result = match &declaration.result {
                BoundaryMachineResult::Unit => None,
                BoundaryMachineResult::Scalar(value) => Some(value.scalar_type),
                BoundaryMachineResult::Structural(value) => {
                    if inhabitation.status(value.structural_type) != Status::ProvedEmpty {
                        parameters.push(StackParameter::Address);
                    }
                    None
                }
            };
            imports.push(StackImport {
                boundary: settlement.boundary,
                module: module.into(),
                name: name.into(),
                provider,
                parameters,
                result,
            });
        }
        self.stack_abi = Some(std::sync::Arc::new(StackAbi {
            imports,
            functions,
            builtins,
            fixed,
            installed,
        }));
        Ok(())
    }
}
