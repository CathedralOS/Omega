// Validation that generic terminal service methods bind their schema arguments directly to the service's own declaration telescope without heap allocation.

use super::PackagePolicyTerminalService;
use crate::record::public_policy::validation::scope;
use std::fmt::Write;

pub(super) fn validate(service: &PackagePolicyTerminalService) -> Result<(), &'static str> {
    let scope = scope(
        &service.static_parameters,
        service.lifetime_parameter_count as usize,
    );
    crate::record::public_policy::validation::signatures::parameters(&scope, 0)?;
    for method in &service.methods {
        // Generic terminal services have no concrete monomorphized receiver, so
        // they cannot carry concrete `calling` plans (`!static_parameters.is_empty() && !calling.is_empty()`).
        if method.signature.schema_lifetime_parameter_count != service.lifetime_parameter_count
            || method.signature.application_lifetime_parameter_count != 0
            || method
                .signature
                .schema_lifetime_arguments
                .iter()
                .copied()
                .ne(0..service.lifetime_parameter_count)
            || method.signature.schema_arguments.len() != service.static_parameters.len()
            || (!service.static_parameters.is_empty() && !method.calling.is_empty())
            || method
                .parameter_type_identities
                .iter()
                .map(String::as_str)
                .ne(method
                    .signature
                    .parameters
                    .iter()
                    .map(|parameter| parameter.type_identity.canonical.as_str()))
            || method.result_type_identity.as_deref()
                != method
                    .signature
                    .result
                    .as_ref()
                    .map(|result| result.canonical.as_str())
        {
            return Err("terminal permission method changes its service declaration telescope");
        }
        for (ordinal, argument) in method.signature.schema_arguments.iter().enumerate() {
            let mut comparison = IdentityComparison {
                remaining: &argument.canonical,
            };
            if write_service_parameter_identity(&mut comparison, ordinal).is_err()
                || !comparison.remaining.is_empty()
            {
                return Err(
                    "terminal permission root argument is not its exact declaration binder",
                );
            }
        }
    }
    Ok(())
}

impl crate::record::PackageReviewTypeIdentity {
    /// A service schema refers to its own declared static parameters by position.
    pub fn service_parameter(ordinal: usize) -> Result<Self, std::fmt::Error> {
        let mut canonical = String::new();
        write_service_parameter_identity(&mut canonical, ordinal)?;
        Ok(Self { canonical })
    }
}

// Formats `signature-type(named(name(service-parameter:{ordinal})),named)` using
// a 96-byte stack buffer so validation compares against `argument.canonical` via
// `IdentityComparison` with zero heap allocation.
fn write_service_parameter_identity(writer: &mut impl Write, ordinal: usize) -> std::fmt::Result {
    let mut runtime = StackIdentity {
        bytes: [0; 96],
        length: 0,
    };
    write!(runtime, "named(name(service-parameter:{ordinal}))")?;
    let runtime =
        std::str::from_utf8(&runtime.bytes[..runtime.length]).map_err(|_| std::fmt::Error)?;
    crate::record::write_framed_identity(writer, "signature-type", [runtime, "named"])
}

struct StackIdentity {
    bytes: [u8; 96],
    length: usize,
}

impl Write for StackIdentity {
    fn write_str(&mut self, value: &str) -> std::fmt::Result {
        let end = self
            .length
            .checked_add(value.len())
            .ok_or(std::fmt::Error)?;
        self.bytes
            .get_mut(self.length..end)
            .ok_or(std::fmt::Error)?
            .copy_from_slice(value.as_bytes());
        self.length = end;
        Ok(())
    }
}

struct IdentityComparison<'a> {
    remaining: &'a str,
}

impl Write for IdentityComparison<'_> {
    fn write_str(&mut self, value: &str) -> std::fmt::Result {
        self.remaining = self.remaining.strip_prefix(value).ok_or(std::fmt::Error)?;
        Ok(())
    }
}
