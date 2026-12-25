// Target-bound `FoldedConstantClosure` commitments and validation against provider candidates and plan digests.

use crate::{NominalDeclarationIdentity, TerminalIdentityIndex, TerminalModule};
use semantic_vocabulary::{BoundaryMachineId, MachineId};
use std::sync::Arc;

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct FoldedConstantClosure {
    pub target: Option<Arc<str>>, // Must be `Some(non-empty)` iff `dependencies` is non-empty.
    pub dependencies: Vec<FoldedConstantDependency>, // Strictly ascending canonical order; no duplicates.
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct FoldedConstantDependency {
    pub target: Arc<str>,
    pub requirement: TerminalIdentityIndex,
    pub plan: [u8; 32], // Non-zero content digest of the normalized realization plan.
    pub candidate: Option<FoldedConstantCandidate>,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct FoldedConstantCandidate {
    pub boundary: BoundaryMachineId,
    pub machine: MachineId,
    pub declaration: NominalDeclarationIdentity,
}

impl FoldedConstantClosure {
    pub fn validate_plan_inputs(
        &self,
        target: &str,
        inputs: &[Vec<u8>],
    ) -> Result<(), &'static str> {
        if target.is_empty() || self.target.as_deref() != Some(target) {
            return Err("folded constant closure belongs to another target");
        }
        let mut expected = Vec::new();
        for dependency in self
            .dependencies
            .iter()
            .filter(|dependency| dependency.target.as_ref() == target)
        {
            if dependency.plan == [0; 32] {
                return Err("folded constant dependency has incomplete realization identity");
            }
            expected.push(dependency.plan);
        }
        if expected.len() > 1 {
            if !expected.is_sorted() {
                expected.sort_unstable();
            }
            expected.dedup();
        }
        if inputs.len() != expected.len() {
            return Err("folded constant selected realization closure is incomplete or repeated");
        }
        if inputs.is_empty() {
            return Ok(());
        }
        let mut supplied: Vec<[u8; 32]> = inputs
            .iter()
            .map(|preimage| crate::digest_encoder::content_identity(preimage))
            .collect();
        if supplied.len() > 1 {
            if !supplied.is_sorted() {
                supplied.sort_unstable();
            }
            supplied.dedup();
        }
        if supplied.len() != inputs.len() || supplied != expected {
            return Err(
                "folded constant normalized plan input differs from its retained commitment",
            );
        }
        Ok(())
    }

    pub fn validate(&self, module: &TerminalModule) -> Result<(), &'static str> {
        if self.dependencies.is_empty() {
            return if self.target.is_none() {
                Ok(())
            } else {
                Err("folded constant target has no realization dependencies")
            };
        }
        if self.target.as_deref().is_none_or(str::is_empty) {
            return Err("folded constant dependencies have no primary target closure");
        }
        if self.dependencies.windows(2).any(|pair| pair[0] >= pair[1]) {
            return Err("folded constant dependencies are repeated or out of canonical order");
        }
        // Use binary search only when the candidate table is sorted and large enough to beat a scan;
        // `.take(2).count()` checks exact uniqueness (must be 1) without scanning the rest of the bucket.
        let candidates = &module.interfaces.provider_candidates;
        let candidates_sorted =
            candidates.len() > 8 && candidates.is_sorted_by_key(|candidate| candidate.boundary);
        for dependency in &self.dependencies {
            if dependency.target.is_empty()
                || dependency.plan == [0; 32]
                || module
                    .identities
                    .text(dependency.requirement)
                    .is_none_or(str::is_empty)
            {
                return Err("folded constant dependency has incomplete realization identity");
            }
            let Some(association) = &dependency.candidate else {
                continue;
            };
            let count = if candidates_sorted {
                if association.boundary < candidates[0].boundary
                    || association.boundary > candidates[candidates.len() - 1].boundary
                {
                    0
                } else {
                    let start = if association.boundary == candidates[0].boundary {
                        0
                    } else {
                        1 + candidates[1..]
                            .partition_point(|candidate| candidate.boundary < association.boundary)
                    };
                    candidates[start..]
                        .iter()
                        .take_while(|candidate| candidate.boundary == association.boundary)
                        .filter(|candidate| {
                            candidate.candidate == association.machine
                                && candidate.provider_declaration == association.declaration
                                && candidate.source_requirement_identity == dependency.requirement
                        })
                        .take(2)
                        .count()
                }
            } else {
                candidates
                    .iter()
                    .filter(|candidate| {
                        candidate.boundary == association.boundary
                            && candidate.candidate == association.machine
                            && candidate.provider_declaration == association.declaration
                            && candidate.source_requirement_identity == dependency.requirement
                    })
                    .take(2)
                    .count()
            };
            if count != 1 {
                return Err(
                    "folded constant dependency lost its exact checked candidate association",
                );
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn validate_plan_inputs_rejects_empty_target_and_zero_plan_digest() {
        let preimage = b"normalized-plan".to_vec();
        let digest = crate::digest_encoder::content_identity(&preimage);
        let valid = FoldedConstantClosure {
            target: Some("linux_x86_64".into()),
            dependencies: vec![FoldedConstantDependency {
                target: "linux_x86_64".into(),
                requirement: TerminalIdentityIndex::ABSENT,
                plan: digest,
                candidate: None,
            }],
        };
        assert_eq!(
            valid.validate_plan_inputs("linux_x86_64", std::slice::from_ref(&preimage)),
            Ok(())
        );

        let empty_target = FoldedConstantClosure {
            target: Some(Arc::from("")),
            dependencies: Vec::new(),
        };
        assert_eq!(
            empty_target.validate_plan_inputs("", &[]),
            Err("folded constant closure belongs to another target")
        );

        let zero_plan = FoldedConstantClosure {
            target: Some("linux_x86_64".into()),
            dependencies: vec![FoldedConstantDependency {
                target: "linux_x86_64".into(),
                requirement: TerminalIdentityIndex::ABSENT,
                plan: [0; 32],
                candidate: None,
            }],
        };
        assert_eq!(
            zero_plan.validate_plan_inputs("linux_x86_64", std::slice::from_ref(&preimage)),
            Err("folded constant dependency has incomplete realization identity")
        );
    }
}
