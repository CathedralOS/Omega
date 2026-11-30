//! Closed semantic records and their issuance-time admission.
pub use target_vocabulary::publication::{
    DescriptorProducer, DescriptorProducerFact, EmissionAdmission, EmissionFunctionFacts,
    EmissionOperationProvenance, EmissionProgramFacts, OptimizedProgramProjection,
    PrimitiveLocalFact, RamObligation, RamSource, ScalarCallOrigin, ScalarCallResultFact,
    SemanticEmissionFacts,
};

pub mod target_replay;
