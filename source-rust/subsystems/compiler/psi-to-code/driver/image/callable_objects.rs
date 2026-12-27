//! Advance private callables with their admitted object facts and pipeline observation.
use super::plan_callables::CallableTargetProduct;
use crate::driver::register::compile_body::{self, BodyEmissionError};
use diagnostics::Diagnostic;
use provider_admission::realization_error;

pub(super) struct CallableObjectProduct {
    pub stage_originals:
        Option<std::sync::Arc<published_object_verification::RetainedPhysicalInputs>>, // Present only when audit input retention was requested.
    pub projection: native_artifact::FragmentObjectProjection,
}

pub(super) struct CallableProduct<Body> {
    pub body: Body,
    custody: CallableCustody,
}

struct CallableCustody {
    observation: crate::driver::observations::NativePipelineObservation, // Completed on `publish_object`; flushed on `Drop` if a stage fails.
    architecture: target::Architecture,
}

pub(super) type CallablePhysicalProduct = CallableProduct<compile_body::PreparedPhysicalBody>;
pub(super) type BoundCallable = CallableProduct<compile_body::BoundPhysicalBody>;
pub(super) type EncodedCallable = CallableProduct<compile_body::EncodedBody>;

fn callable_error(architecture: target::Architecture, error: BodyEmissionError) -> Vec<Diagnostic> {
    match error {
        BodyEmissionError::Physical(error) => match error.unimplemented_optimization() {
            Some(optimization) => {
                compile_body::unimplemented_optimization(optimization, architecture)
            }
            None => realization_error("callable physical pipeline", error),
        },
        BodyEmissionError::Installation(reason) => {
            realization_error("callable installation binding", reason)
        }
        BodyEmissionError::Object(diagnostics) => diagnostics,
    }
}

pub(super) fn prepare_callable_physical(
    prepared: CallableTargetProduct,
    execution: Option<provider_admission::AdmittedInstalledEntryExecution>,
    requirements: Vec<installation_conditions::InstalledInterruptStackRequirement>,
) -> Result<CallablePhysicalProduct, Vec<Diagnostic>> {
    let CallableTargetProduct {
        target: optimized_target,
        observation,
    } = prepared;
    let architecture = optimized_target
        .plan
        .execution_plan()
        .plan()
        .target
        .architecture;
    let body = compile_body::prepare_physical_body(
        optimized_target,
        execution,
        requirements,
        &observation,
    )
    .map_err(|error| callable_error(architecture, error))?;
    Ok(CallableProduct {
        body,
        custody: CallableCustody {
            observation,
            architecture,
        },
    })
}

impl CallablePhysicalProduct {
    pub(super) fn bind(
        self,
        handlers: &entry_planning::RetainedHandlerMeasurements,
    ) -> Result<BoundCallable, Vec<Diagnostic>> {
        Ok(CallableProduct {
            body: self.body.bind(handlers, None)?,
            custody: self.custody,
        })
    }
}
impl BoundCallable {
    pub(super) fn encode(self) -> Result<EncodedCallable, Vec<Diagnostic>> {
        let body = compile_body::encode_physical_body(self.body, &self.custody.observation)
            .map_err(|error| callable_error(self.custody.architecture, error))?;
        Ok(CallableProduct {
            body,
            custody: self.custody,
        })
    }
}

impl EncodedCallable {
    pub(super) fn publish_object(
        self,
        pcc_index: &native_pcc_verifier::PsiVerificationIndex,
    ) -> Result<CallableObjectProduct, Vec<Diagnostic>> {
        let CallableCustody {
            observation,
            architecture,
        } = self.custody;
        let compile_body::BodyObject {
            projection,
            originals,
            ..
        } = compile_body::publish_encoded_body_with_index(self.body, pcc_index, &observation)
            .map_err(|error| callable_error(architecture, error))?;
        observation.complete();
        Ok(CallableObjectProduct {
            stage_originals: originals,
            projection,
        })
    }
}
