// Canonical structure validation for external executable supply rows and signatures.

use crate::record::package::callable_policy::validation::signature::{
    Result, operator, owned_pair, text, value_type,
};
use crate::record::public_policy::validation::{
    scope,
    signatures::{bounds, parameters},
};
use crate::record::{
    PackagePolicyExternalBinding, PackagePolicyExternalCallableSignature,
    PackagePolicyExternalExecutableSupply, PackagePolicyExternalRequirement,
    PackageReviewNominalOwner,
};

impl PackagePolicyExternalExecutableSupply {
    pub(crate) fn validate_canonical_structure(&self) -> Result {
        self.target_context.validate_canonical_structure()?;
        self.callable.validate_resolved()?;
        signature(&self.signature)?;
        match &self.requirement {
            PackagePolicyExternalRequirement::Trait(value) => {
                owned_pair(&value.trait_identity, &value.requirement_identity)?;
                if value
                    .trait_lifetime_arguments
                    .iter()
                    .any(|ordinal| *ordinal as usize >= self.signature.lifetime_parameter_count)
                {
                    return Err("external requirement lifetime escapes the callable telescope");
                }
                if value.requirement_lifetime_partition.len()
                    != value.trait_lifetime_arguments.len()
                {
                    return Err(
                        "external requirement lifetime partition differs from its actual arguments",
                    );
                }
                let mut seen = Vec::new();
                for (&ordinal, &actual) in value
                    .trait_lifetime_arguments
                    .iter()
                    .zip(&value.requirement_lifetime_partition)
                {
                    let index = match seen.iter().position(|prior| *prior == ordinal) {
                        Some(index) => index,
                        None => {
                            seen.push(ordinal);
                            seen.len() - 1
                        }
                    };
                    let expected = u32::try_from(index)
                        .map_err(|_| "external lifetime partition overflows")?;
                    if actual != expected {
                        return Err(
                            "external requirement lifetime partition differs from its actual arguments",
                        );
                    }
                }
                for argument in &value.arguments {
                    value_type(argument)?;
                }
            }
            PackagePolicyExternalRequirement::Operator { coordinate, .. } => operator(coordinate)?,
            PackagePolicyExternalRequirement::TopLevelRequirement {
                identity,
                signature: value,
                ..
            } => {
                identity.validate_resolved()?;
                signature(value)?;
            }
        }
        if let Some(alias) = self.requirement.alias() {
            text(alias)?;
        }
        if let PackagePolicyExternalBinding::NormalizedImport { producer, .. }
        | PackagePolicyExternalBinding::NormalizedSyscall { producer, .. } = &self.binding
        {
            producer.declaration().validate_resolved()?;
            text(producer.callable_identity())?;
            if let Some(package) = producer.package()
                && producer.declaration().owner() != PackageReviewNominalOwner::Package(package)
            {
                return Err("external producer package differs from its exact declaration");
            }
        }
        Ok(())
    }
}

fn signature(value: &PackagePolicyExternalCallableSignature) -> Result {
    let mut scope = scope(&value.static_parameters, value.lifetime_parameter_count);
    scope.parameters = value.parameters.len();
    scope.result = value.return_type.is_some();
    parameters(&scope, 0)?;
    bounds(&value.conformance_bounds, &scope)?;
    for parameter in &value.parameters {
        value_type(&parameter.type_identity)?;
    }
    if let Some(value) = &value.return_type {
        value_type(value)?;
    }
    Ok(())
}
