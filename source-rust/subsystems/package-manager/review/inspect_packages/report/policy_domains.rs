//! Show which domains and issuer routes a checked public domain requires.
use super::{Names, Output};
use review_evidence::record::{
    PackagePolicyDomainShape, PackageReviewDomainEstablishmentRoute,
    PackageReviewDomainRequirements,
};
use std::fmt::{self, Write};

impl Names<'_> {
    pub(super) fn domain(
        &self,
        output: &mut Output,
        domain: &PackagePolicyDomainShape,
    ) -> fmt::Result {
        writeln!(output, "  domain {}", self.name(&domain.identity))?;
        match &domain.requirements {
            PackageReviewDomainRequirements::Legacy(aliases) => {
                writeln!(output, "    declared issuance")?;
                self.domain_issuance(output, "      ", domain.issuance())?;
                if let Some(aliases) = aliases {
                    for alias in aliases {
                        writeln!(output, "    alias constituent {}", self.name(alias))?;
                    }
                }
                writeln!(
                    output,
                    "    inherited issuance unavailable in this review format"
                )?;
            }
            PackageReviewDomainRequirements::Alias(atoms)
            | PackageReviewDomainRequirements::Inherited(atoms) => {
                let direct = domain.issuance();
                if direct.is_some() || atoms.iter().any(|atom| atom.issuance.is_some()) {
                    writeln!(output, "    restricted issuance")?;
                    if direct.is_some() {
                        self.domain_issuance(output, "      ", direct)?;
                    }
                } else {
                    writeln!(output, "    unrestricted issuance")?;
                }
                for atom in atoms {
                    write!(output, "    requires {}", self.name(&atom.declaration))?;
                    if !atom.arguments.is_empty() {
                        write!(output, "<")?;
                        for (ordinal, argument) in atom.arguments.iter().enumerate() {
                            if ordinal != 0 {
                                write!(output, ", ")?;
                            }
                            write!(output, "{}", argument.canonical())?;
                        }
                        write!(output, ">")?;
                    }
                    writeln!(output)?;
                    self.domain_issuance(output, "      ", atom.issuance.as_deref())?;
                }
            }
        }
        Ok(())
    }

    fn domain_issuance(
        &self,
        output: &mut Output,
        indent: &str,
        routes: Option<&[PackageReviewDomainEstablishmentRoute]>,
    ) -> fmt::Result {
        match routes {
            None => writeln!(output, "{indent}unrestricted issuance"),
            Some([]) => writeln!(output, "{indent}no permitted issuer"),
            Some(routes) => {
                writeln!(output, "{indent}issuance requires one of")?;
                for route in routes {
                    match route {
                        PackageReviewDomainEstablishmentRoute::CheckedRequirement {
                            requirement_identity,
                            ..
                        } => writeln!(
                            output,
                            "{indent}  checked requirement {}",
                            self.name(requirement_identity)
                        )?,
                        PackageReviewDomainEstablishmentRoute::BoundaryRequirement {
                            requirement_identity,
                            ..
                        } => writeln!(
                            output,
                            "{indent}  boundary requirement {}",
                            self.name(requirement_identity)
                        )?,
                        PackageReviewDomainEstablishmentRoute::ExactMachine {
                            machine_identity,
                        } => writeln!(output, "{indent}  machine {}", self.name(machine_identity))?,
                    }
                }
                Ok(())
            }
        }
    }
}
