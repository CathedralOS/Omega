// We record the ordered dependency preparations observed during a checked Build
// activation and fold them into `NativeBuildEvaluation::identity_digest`.
use semantic_vocabulary::PackageKeyIdentity;
use source_provenance::DependencyScope;
use wire::digest_encoder::DomainDigestEncoder;

#[derive(Clone, Debug, PartialEq, Eq, record_storage::Record)]
struct DependencyPreparation {
    purpose: DependencyScope,    // `Product` or `Build` dependency edge.
    request_ordinal: usize,      // Call-order index within the Build activation.
    package: PackageKeyIdentity, // Resolved dependency package identity.
    inputs: [u8; 32],            // Commitment to the dependency's source inputs.
    child_build_source: Option<[u8; 32]>, // Commitment to the child Build source, if any.
    handoff: Option<[u8; 32]>,   // Commitment to the generated handoff tree, if selected.
}

#[derive(Clone, Debug, Default, PartialEq, Eq, record_storage::Record)]
pub struct DependencyPreparations {
    preparations: Vec<DependencyPreparation>,
}

impl DependencyPreparations {
    pub fn prepared(
        &mut self,
        purpose: DependencyScope,
        request_ordinal: usize,
        package: PackageKeyIdentity,
        inputs: [u8; 32],
        child_build_source: Option<[u8; 32]>,
        handoff: Option<[u8; 32]>,
    ) {
        self.preparations.push(DependencyPreparation {
            purpose,
            request_ordinal,
            package,
            inputs,
            child_build_source,
            handoff,
        });
    }

    // Encode in observed order with explicit presence bytes so reordering or
    // omitting a child build / handoff commitment always changes the digest.
    pub(super) fn write_identity(&self, digest: &mut DomainDigestEncoder) {
        digest.len(self.preparations.len());
        for event in &self.preparations {
            digest.byte(match event.purpose {
                DependencyScope::Product => 0,
                DependencyScope::Build => 1,
            });
            digest.len(event.request_ordinal);
            digest.raw(&event.package.digest());
            digest.raw(&event.inputs);
            for evidence in [&event.child_build_source, &event.handoff] {
                match evidence {
                    Some(commitment) => {
                        digest.byte(1);
                        digest.raw(commitment);
                    }
                    None => digest.byte(0),
                }
            }
        }
    }
}
