use crate::boundary::effects::results::TerminalEffectResult;
use crate::boundary::effects::{TerminalEffect, TerminalEffectHandler, TerminalEffectRejection};
use crate::boundary::values::TerminalScalarValue;
use semantic_vocabulary::{ScalarType, StructuralDomainId, StructuralTypeId};
use terminal_psi::{
    BoundaryCompletion, BoundaryMachineDeclaration, BoundaryMachineResult, ExternalCompletionKind,
    StructuralAccess, StructuralMultiplicity, StructuralPathQualification,
};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TerminalImportSignature {
    pub completion: BoundaryCompletion,
    pub scalar_parameters: Vec<ScalarType>,
    pub structural_parameters: Vec<TerminalImportStructuralParameter>,
    pub result: BoundaryMachineResult,
    pub result_reference_regions: Vec<terminal_psi::TerminalDynamicReferenceRegion>,
    pub result_lifetimes: Option<Vec<terminal_psi::DeclaredResultLifetime>>,
    pub normal_qualifications: Vec<terminal_psi::StructuralDomainRequirement>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TerminalImportStructuralParameter {
    pub structural_type: StructuralTypeId,
    pub multiplicity: StructuralMultiplicity,
    pub access: StructuralAccess,
    pub qualifications: Vec<StructuralDomainId>,
    pub projected_qualifications: Vec<StructuralPathQualification>,
}

impl From<&BoundaryMachineDeclaration> for TerminalImportSignature {
    fn from(declaration: &BoundaryMachineDeclaration) -> Self {
        Self {
            completion: declaration.completion,
            scalar_parameters: declaration.scalar_parameters.clone(),
            structural_parameters: declaration
                .structural_parameters
                .iter()
                .map(|parameter| TerminalImportStructuralParameter {
                    structural_type: parameter.structural_type,
                    multiplicity: parameter.multiplicity,
                    access: parameter.access,
                    qualifications: parameter.qualifications.clone(),
                    projected_qualifications: parameter.projected_qualifications.clone(),
                })
                .collect(),
            result: declaration.result.clone(),
            result_reference_regions: declaration.result_reference_regions.clone(),
            result_lifetimes: declaration.result_lifetimes.clone(),
            normal_qualifications: declaration.normal_qualifications.clone(),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TerminalAdapterError {
    ExternalCompletionUnsupported { kind: ExternalCompletionKind },
    StructuralParametersUnsupported,
    ResultKindUnsupported,
}

impl std::fmt::Display for TerminalAdapterError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::ExternalCompletionUnsupported { kind } => write!(
                formatter,
                "external completion {kind:?} is outside this normal-return adapter's contract"
            ),
            Self::StructuralParametersUnsupported => write!(
                formatter,
                "import declares structural parameters outside this adapter's contract"
            ),
            Self::ResultKindUnsupported => write!(
                formatter,
                "import result kind is outside this adapter's contract"
            ),
        }
    }
}

impl std::error::Error for TerminalAdapterError {}

pub trait TerminalImportAdapter: TerminalEffectHandler {
    fn implemented_signature(&self) -> TerminalImportSignature;

    /// Whether this adapter may serve a guest the host admitted without
    /// producer trust. Only an adapter that enforces every permission,
    /// limit, custody and value condition it relies on dynamically may
    /// answer yes; a contained instance refuses any other.
    fn serves_contained_execution(&self) -> bool {
        false
    }
}

pub struct TerminalScalarImport<F> {
    signature: TerminalImportSignature,
    result_scalar_type: ScalarType,
    function: F,
    contained: bool,
}

impl<F> TerminalScalarImport<F>
where
    F: FnMut(&[TerminalScalarValue]) -> Result<TerminalScalarValue, TerminalEffectRejection>,
{
    pub fn for_import(
        import: &BoundaryMachineDeclaration,
        function: F,
    ) -> Result<Self, TerminalAdapterError> {
        require_normal_completion(import.completion)?;
        if !import.structural_parameters.is_empty() {
            return Err(TerminalAdapterError::StructuralParametersUnsupported);
        }
        let result_scalar_type = import
            .result
            .scalar()
            .ok_or(TerminalAdapterError::ResultKindUnsupported)?;
        Ok(Self {
            signature: TerminalImportSignature::from(import),
            result_scalar_type,
            function,
            contained: false,
        })
    }

    /// Offer this import to contained execution. The host asserts that
    /// its function enforces what it relies on for any argument values.
    #[must_use]
    pub fn for_contained_execution(mut self) -> Self {
        self.contained = true;
        self
    }
}

impl<F> TerminalImportAdapter for TerminalScalarImport<F>
where
    F: FnMut(&[TerminalScalarValue]) -> Result<TerminalScalarValue, TerminalEffectRejection>,
{
    fn implemented_signature(&self) -> TerminalImportSignature {
        self.signature.clone()
    }

    fn serves_contained_execution(&self) -> bool {
        self.contained
    }
}

impl<F> TerminalEffectHandler for TerminalScalarImport<F>
where
    F: FnMut(&[TerminalScalarValue]) -> Result<TerminalScalarValue, TerminalEffectRejection>,
{
    fn handle_effect(&mut self, _effect: &TerminalEffect) -> Result<(), TerminalEffectRejection> {
        Err(TerminalEffectRejection::new(
            "scalar-result import requires the result-aware dispatch",
        ))
    }

    fn handle_effect_result(
        &mut self,
        effect: &TerminalEffect,
    ) -> Result<TerminalEffectResult, TerminalEffectRejection> {
        let TerminalEffect::BoundaryCall { arguments, .. } = effect else {
            return Err(TerminalEffectRejection::new(
                "scalar import received a non-boundary effect",
            ));
        };
        check_scalar_arguments(&self.signature, arguments)?;
        let value = (self.function)(arguments)?;
        if value.scalar_type() != self.result_scalar_type {
            return Err(TerminalEffectRejection::new(
                "host result scalar does not match the bound signature",
            ));
        }
        Ok(TerminalEffectResult::Scalar(value))
    }
}

pub struct TerminalUnitImport<F> {
    signature: TerminalImportSignature,
    function: F,
    contained: bool,
}

impl<F> TerminalUnitImport<F>
where
    F: FnMut(&[TerminalScalarValue]) -> Result<(), TerminalEffectRejection>,
{
    pub fn for_import(
        import: &BoundaryMachineDeclaration,
        function: F,
    ) -> Result<Self, TerminalAdapterError> {
        require_normal_completion(import.completion)?;
        if !import.structural_parameters.is_empty() {
            return Err(TerminalAdapterError::StructuralParametersUnsupported);
        }
        if !import.result.is_unit() {
            return Err(TerminalAdapterError::ResultKindUnsupported);
        }
        Ok(Self {
            signature: TerminalImportSignature::from(import),
            function,
            contained: false,
        })
    }

    /// Offer this import to contained execution. The host asserts that
    /// its function enforces what it relies on for any argument values.
    #[must_use]
    pub fn for_contained_execution(mut self) -> Self {
        self.contained = true;
        self
    }
}

impl<F> TerminalImportAdapter for TerminalUnitImport<F>
where
    F: FnMut(&[TerminalScalarValue]) -> Result<(), TerminalEffectRejection>,
{
    fn implemented_signature(&self) -> TerminalImportSignature {
        self.signature.clone()
    }

    fn serves_contained_execution(&self) -> bool {
        self.contained
    }
}

impl<F> TerminalEffectHandler for TerminalUnitImport<F>
where
    F: FnMut(&[TerminalScalarValue]) -> Result<(), TerminalEffectRejection>,
{
    fn handle_effect(&mut self, effect: &TerminalEffect) -> Result<(), TerminalEffectRejection> {
        let TerminalEffect::BoundaryCall { arguments, .. } = effect else {
            return Err(TerminalEffectRejection::new(
                "unit import received a non-boundary effect",
            ));
        };
        check_scalar_arguments(&self.signature, arguments)?;
        (self.function)(arguments)
    }
}

fn require_normal_completion(completion: BoundaryCompletion) -> Result<(), TerminalAdapterError> {
    match completion {
        BoundaryCompletion::NormalReturn => Ok(()),
        BoundaryCompletion::External(kind) => {
            Err(TerminalAdapterError::ExternalCompletionUnsupported { kind })
        }
    }
}

fn check_scalar_arguments(
    signature: &TerminalImportSignature,
    arguments: &[TerminalScalarValue],
) -> Result<(), TerminalEffectRejection> {
    if arguments.len() == signature.scalar_parameters.len()
        && arguments
            .iter()
            .zip(&signature.scalar_parameters)
            .all(|(argument, expected)| argument.scalar_type() == *expected)
    {
        Ok(())
    } else {
        Err(TerminalEffectRejection::new(
            "boundary call arguments do not match the bound signature",
        ))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn scalar_declaration() -> BoundaryMachineDeclaration {
        BoundaryMachineDeclaration {
            completion: BoundaryCompletion::NormalReturn,
            parameter_order: vec![terminal_psi::BoundaryParameterKind::Scalar],
            scalar_parameters: vec![ScalarType::Boolean],
            structural_parameters: Vec::new(),
            result: BoundaryMachineResult::Scalar(ScalarType::Boolean.into()),
            ..crate::boundary::effects::boundary_predicates::tests::idle_boundary()
        }
    }

    #[test]
    fn scalar_import_for_contained_execution_reports_contained_flag() {
        let declaration = scalar_declaration();
        let default_adapter = TerminalScalarImport::for_import(&declaration, |_| {
            Ok(TerminalScalarValue::Boolean(true))
        })
        .unwrap();
        assert!(!default_adapter.serves_contained_execution());

        let contained_adapter = default_adapter.for_contained_execution();
        assert!(contained_adapter.serves_contained_execution());

        let mut external_declaration = scalar_declaration();
        external_declaration.completion =
            BoundaryCompletion::External(ExternalCompletionKind::ProcessExit);
        assert!(matches!(
            TerminalScalarImport::for_import(&external_declaration, |_| {
                Ok(TerminalScalarValue::Boolean(true))
            }),
            Err(TerminalAdapterError::ExternalCompletionUnsupported {
                kind: ExternalCompletionKind::ProcessExit
            })
        ));
        assert!(matches!(
            TerminalUnitImport::for_import(&declaration, |_| Ok(())),
            Err(TerminalAdapterError::ResultKindUnsupported)
        ));
    }
}
