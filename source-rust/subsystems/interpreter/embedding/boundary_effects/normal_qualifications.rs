// Captures declared normal-return structural qualifications before a host call
// and verifies that mutable storage loans and sum-case switches preserve them.

use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::boundary::values::{StructuralRuntimePlace, TerminalStructuralValue};
use crate::engine::execution::TerminalExecution;
use semantic_vocabulary::{StructuralCaseId, StructuralDomainId, StructuralTypeId};
use terminal_psi::{StructuralAccess, StructuralPathQualification, StructuralPathSegment};

#[derive(Debug, Clone)]
pub(crate) struct CapturedNormalQualification {
    pub(crate) path: Vec<StructuralPathSegment>,
    subject: CapturedQualificationSubject,
    carrier: StructuralTypeId,
    domain: StructuralDomainId,
}

impl CapturedNormalQualification {
    fn key(
        &self,
    ) -> (
        StructuralDomainId,
        StructuralTypeId,
        &CapturedQualificationSubject,
    ) {
        (self.domain, self.carrier, &self.subject)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
enum CapturedQualificationSubject {
    Active(StructuralRuntimePlace), // Path was active on entry and its exact runtime place held the domain.
    Inactive {
        guard: StructuralRuntimePlace, // Enclosing sum place whose discriminator excluded this case on entry.
        guard_carrier: StructuralTypeId,
        suffix: Vec<StructuralPathSegment>, // Path starting at the inactive `Case` segment.
    },
}

enum NormalQualificationSubject {
    Active(TerminalStructuralValue),
    Inactive(CapturedQualificationSubject),
}

impl NormalQualificationSubject {
    fn captured(&self) -> CapturedQualificationSubject {
        match self {
            Self::Active(value) => {
                CapturedQualificationSubject::Active(StructuralRuntimePlace::from(value))
            }
            Self::Inactive(subject) => subject.clone(),
        }
    }
}

impl TerminalExecution<'_> {
    pub(crate) fn normal_qualifications_cover(
        &self,
        value: &TerminalStructuralValue,
        whole: &[StructuralDomainId],
        projected: &[StructuralPathQualification],
        captured: &[CapturedNormalQualification],
    ) -> Result<bool, TerminalInterpretError> {
        for domain in whole {
            if !self.normal_qualification_is_covered(value, &[], *domain, captured)? {
                return Ok(false);
            }
        }
        for row in projected {
            if !self.normal_qualification_is_covered(value, &row.path, row.domain, captured)? {
                return Ok(false);
            }
        }
        Ok(true)
    }
    pub(crate) fn capture_normal_qualifications(
        &self,
        owner: &TerminalStructuralValue,
        parameter: &terminal_psi::StructuralParameterDeclaration,
        boundary: &terminal_psi::BoundaryMachineDeclaration,
        argument_index: usize,
    ) -> Result<Vec<CapturedNormalQualification>, TerminalInterpretError> {
        let mut captured = Vec::new();
        let mut capture = |path: &[StructuralPathSegment],
                           domain: StructuralDomainId,
                           required_on_entry: bool| {
            let carrier = terminal_semantics::qualification_path_carrier(
                self.structural_types(),
                owner.structural_type,
                path,
            )
            .ok_or(malformed())?;
            if !self
                .program
                .catalogs
                .types
                .structural_domains
                .iter()
                .any(|row| row.id == domain && row.carrier == carrier)
            {
                return Err(malformed());
            }
            self.every_qualification_path(owner, path, domain, &mut |exact| {
                if let Some(row) = self.existing_normal_qualification(
                    owner,
                    exact,
                    domain,
                    carrier,
                    required_on_entry,
                )? {
                    captured.push(row);
                }
                Ok(true)
            })
            .map(|_| ())
        };
        for guarantee in &boundary.normal_qualifications {
            if guarantee.argument_index as usize == argument_index {
                capture(&guarantee.path, guarantee.domain, true)?;
            }
        }
        if parameter.access == StructuralAccess::MutableBorrow {
            // The borrowed type declares these descendant memberships on entry and
            // handback. Extra input qualifications have no such guarantee.
            for row in &parameter.projected_qualifications {
                capture(&row.path, row.domain, true)?;
            }
            for membership in &boundary.membership_ensures {
                if let terminal_psi::RuntimeDomainMembership::Structural {
                    root,
                    path,
                    version: semantic_vocabulary::ContentPlaceVersion::Current,
                    domain,
                } = membership
                    && *root == parameter.place
                {
                    let storage = terminal_semantics::canonical_structural_storage_path(
                        self.structural_types(),
                        parameter.structural_type,
                        path,
                    )
                    .ok_or(malformed())?;
                    capture(&storage, *domain, false)?;
                }
            }
        }
        if captured.len() > 1 && !captured.is_sorted_by(|left, right| left.key() <= right.key()) {
            captured.sort_unstable_by(|left, right| left.key().cmp(&right.key()));
        }
        Ok(captured)
    }

    fn existing_normal_qualification(
        &self,
        owner: &TerminalStructuralValue,
        path: &[StructuralPathSegment],
        domain: StructuralDomainId,
        carrier: StructuralTypeId,
        required_on_entry: bool,
    ) -> Result<Option<CapturedNormalQualification>, TerminalInterpretError> {
        let subject = self.normal_qualification_subject(owner, path)?;
        if let NormalQualificationSubject::Active(value) = &subject {
            if value.structural_type != carrier {
                return Err(malformed());
            }
            if !value.qualifications.contains(&domain) {
                // A normal-return guarantee may establish a new membership.
                // Only an existing membership can cover storage lent to the host.
                return if required_on_entry {
                    Err(TerminalInterpretError::UnsupportedSemanticVariant(
                        "normal host preservation lacks the exact original input membership",
                    ))
                } else {
                    Ok(None)
                };
            }
        }
        Ok(Some(CapturedNormalQualification {
            path: path.to_vec(),
            subject: subject.captured(),
            carrier,
            domain,
        }))
    }

    pub(crate) fn normal_qualification_is_covered(
        &self,
        value: &TerminalStructuralValue,
        path: &[StructuralPathSegment],
        domain: StructuralDomainId,
        captured: &[CapturedNormalQualification],
    ) -> Result<bool, TerminalInterpretError> {
        self.every_qualification_path(value, path, domain, &mut |path| {
            let subject = self.normal_qualification_subject(value, path)?;
            let carrier = terminal_semantics::qualification_path_carrier(
                self.structural_types(),
                value.structural_type,
                path,
            )
            .ok_or(malformed())?;
            let subject = subject.captured();
            let target = (domain, carrier, &subject);
            let Some(first) = captured.first() else {
                return Ok(false);
            };
            match target.cmp(&first.key()) {
                std::cmp::Ordering::Less => return Ok(false),
                std::cmp::Ordering::Equal => return Ok(true),
                std::cmp::Ordering::Greater => {}
            }
            let last_index = captured.len() - 1;
            if last_index == 0 {
                return Ok(false);
            }
            match target.cmp(&captured[last_index].key()) {
                std::cmp::Ordering::Greater => return Ok(false),
                std::cmp::Ordering::Equal => return Ok(true),
                std::cmp::Ordering::Less => {}
            }
            if last_index <= 1 {
                return Ok(false);
            }
            Ok(captured[1..last_index]
                .binary_search_by(|row| row.key().cmp(&target))
                .is_ok())
        })
    }

    fn every_qualification_path(
        &self,
        value: &TerminalStructuralValue,
        path: &[StructuralPathSegment],
        domain: StructuralDomainId,
        visit: &mut impl FnMut(&[StructuralPathSegment]) -> Result<bool, TerminalInterpretError>,
    ) -> Result<bool, TerminalInterpretError> {
        if self.normal_qualification_is_intrinsic(value, path, domain) {
            return Ok(true);
        }
        let Some(position) = path
            .iter()
            .position(|step| *step == StructuralPathSegment::AllElements)
        else {
            return visit(path);
        };
        let NormalQualificationSubject::Active(collection) =
            self.normal_qualification_subject(value, &path[..position])?
        else {
            // The inactive case guards the entire suffix, including this collection.
            return visit(path);
        };
        let carrier = terminal_semantics::qualification_path_carrier(
            self.structural_types(),
            value.structural_type,
            &path[..position],
        )
        .ok_or(malformed())?;
        let length = match self.structural_declaration(carrier)?.shape {
            terminal_psi::StructuralTypeShape::FixedArray {
                length: terminal_psi::ArrayExtent::Literal(length),
                ..
            } => length,
            terminal_psi::StructuralTypeShape::ElementView { .. } => {
                u64::try_from(self.element_view_at_resolved_home(&collection)?.len())
                    .map_err(|_| malformed())?
            }
            terminal_psi::StructuralTypeShape::Opaque
            | terminal_psi::StructuralTypeShape::BorrowingOpaque { .. }
            | terminal_psi::StructuralTypeShape::Reference { .. }
            | terminal_psi::StructuralTypeShape::PrimitiveScalar(_)
            | terminal_psi::StructuralTypeShape::ByteSequence(_)
            | terminal_psi::StructuralTypeShape::Record { .. }
            | terminal_psi::StructuralTypeShape::FixedArray { .. }
            | terminal_psi::StructuralTypeShape::Sum { .. }
            | terminal_psi::StructuralTypeShape::Mixed { .. }
            | terminal_psi::StructuralTypeShape::TargetSum { .. }
            | terminal_psi::StructuralTypeShape::AtomicCell(_)
            | terminal_psi::StructuralTypeShape::TypeParameter => return Err(malformed()),
        };
        let mut exact = path.to_vec();
        for index in 0..length {
            exact[position] = StructuralPathSegment::FixedIndex(index);
            if !self.every_qualification_path(value, &exact, domain, visit)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    // Reject any sum-case switch that activates a branch whose qualification
    // was inactive on entry, because the host cannot manufacture an uncaptured
    // normal membership merely by flipping a discriminator.
    pub(crate) fn validate_normal_case_preservation(
        &self,
        owner: &TerminalStructuralValue,
        captured: &[CapturedNormalQualification],
        changed: &[(&StructuralRuntimePlace, StructuralCaseId)],
    ) -> Result<(), TerminalInterpretError> {
        for row in captured
            .iter()
            .filter(|row| matches!(row.subject, CapturedQualificationSubject::Inactive { .. }))
        {
            for (position, segment) in row.path.iter().enumerate() {
                let StructuralPathSegment::Case(expected) = segment else {
                    continue;
                };
                let carrier = self
                    .resolve_reference_storage_projection(
                        owner,
                        &row.path[..position],
                        StructuralAccess::SharedBorrow,
                    )?
                    .ok_or(malformed())?
                    .value;
                let home = StructuralRuntimePlace::from(&carrier);
                let actual = self.require_case(&home)?;
                if actual.structural_type != carrier.structural_type {
                    return Err(malformed());
                }
                let returned = changed
                    .iter()
                    .find(|(place, _)| **place == home)
                    .map_or(actual.case, |(_, case)| *case);
                if actual.case != *expected {
                    if returned == *expected {
                        return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                            "case replacement cannot establish an uncaptured normal membership",
                        ));
                    }
                    break;
                }
                if returned != *expected {
                    break;
                }
            }
        }
        Ok(())
    }

    fn normal_qualification_is_intrinsic(
        &self,
        value: &TerminalStructuralValue,
        path: &[StructuralPathSegment],
        domain: StructuralDomainId,
    ) -> bool {
        self.program.intrinsic_memberships().entails(
            self.structural_types(),
            value.structural_type,
            path,
            domain,
        )
    }

    fn normal_qualification_subject(
        &self,
        value: &TerminalStructuralValue,
        path: &[StructuralPathSegment],
    ) -> Result<NormalQualificationSubject, TerminalInterpretError> {
        for (position, segment) in path.iter().enumerate() {
            match segment {
                StructuralPathSegment::AllElements => {
                    return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                        "normal host membership preservation needs an exact captured element",
                    ));
                }
                StructuralPathSegment::Case(expected) => {
                    let carrier = self
                        .resolve_reference_storage_projection(
                            value,
                            &path[..position],
                            StructuralAccess::SharedBorrow,
                        )?
                        .ok_or(malformed())?
                        .value;
                    let actual = self
                        .case_at(&StructuralRuntimePlace::from(&carrier))
                        .ok_or(malformed())?;
                    if actual.structural_type != carrier.structural_type {
                        return Err(malformed());
                    }
                    if actual.case != *expected {
                        return Ok(NormalQualificationSubject::Inactive(
                            CapturedQualificationSubject::Inactive {
                                guard: StructuralRuntimePlace::from(&carrier),
                                guard_carrier: carrier.structural_type,
                                suffix: path[position..].to_vec(),
                            },
                        ));
                    }
                }
                StructuralPathSegment::Field(_)
                | StructuralPathSegment::FixedIndex(_)
                | StructuralPathSegment::FixedRange { .. }
                | StructuralPathSegment::RuntimeIndex { .. }
                | StructuralPathSegment::RepresentationView { .. }
                | StructuralPathSegment::Referent => {}
            }
        }
        if path.is_empty() {
            return Ok(NormalQualificationSubject::Active(value.clone()));
        }
        self.resolve_reference_storage_projection(value, path, StructuralAccess::SharedBorrow)?
            .map(|projection| NormalQualificationSubject::Active(projection.value))
            .ok_or(malformed())
    }
}
