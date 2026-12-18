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
                // Verify that `requirement_lifetime_partition` is the canonical first-occurrence
                // numbering of `trait_lifetime_arguments`; a 32-slot stack buffer avoids heap
                // allocation for ordinary lifetime telescopes.
                let mut stack_seen = [u32::MAX; 32];
                let mut heap_seen;
                let seen_partition: &mut [u32] = if self.signature.lifetime_parameter_count <= 32 {
                    &mut stack_seen[..self.signature.lifetime_parameter_count]
                } else {
                    heap_seen = vec![u32::MAX; self.signature.lifetime_parameter_count];
                    &mut heap_seen
                };
                let mut next_partition = 0u32;
                for (&ordinal, &actual) in value
                    .trait_lifetime_arguments
                    .iter()
                    .zip(&value.requirement_lifetime_partition)
                {
                    let slot = &mut seen_partition[ordinal as usize];
                    let expected = if *slot != u32::MAX {
                        *slot
                    } else {
                        let assigned = next_partition;
                        next_partition = next_partition
                            .checked_add(1)
                            .ok_or("external lifetime partition overflows")?;
                        *slot = assigned;
                        assigned
                    };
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
