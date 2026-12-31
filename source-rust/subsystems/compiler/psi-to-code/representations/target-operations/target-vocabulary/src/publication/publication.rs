// Sealed publication rosters, entry custody facts, and emission provenance for
// native code generation. While target lowering still owns the source function,
// we snapshot its source-site ordinals, quoted byte literals, evaluated structural
// call targets, boundary owners and code catalogs into `NativePublicationFacts`. Sealing
// verifies strict ordering and alignment invariants, freezes the rows behind an
// `Arc` slice for cheap cloning across stages, and hashes the canonical byte
// encoding under `NATIVE_PUBLICATION_DOMAIN` into a 32-byte content identity.
// Lookup methods (`ordinal`, `byte_literal`, `call_target`, `function`) rely on
// that sealed sort order for binary search.

// Scope boundary: these records carry no executable bodies and no source lookup
// capability. Later stages consult this sealed roster and `NativeEntryFacts`
// instead of reopening earlier executable graphs to recover ordinals, quoted
// bytes, or deployment custody.

mod admission;
mod emission;
pub use admission::{EmissionAdmission, SemanticEmissionFacts};
pub use emission::{
    DescriptorProducer, DescriptorProducerFact, EmissionFunctionFacts, EmissionOperationProvenance,
    EmissionProgramFacts, OptimizedProgramProjection, PrimitiveLocalFact, RamObligation, RamSource,
    ScalarCallOrigin, ScalarCallResultFact,
};

pub use native_execution_reach::ExecutionReach;

use std::sync::Arc;

use ::wire::digest_encoder::DomainDigestEncoder;
pub use operation_evidence::provenance::PsiProvenance;
use semantic_vocabulary::{MachineId, OperationId, PlaceId};

/// Facts resolved while the admitted module and its target selection are available.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DeploymentEntryFacts {
    pub terminal: terminal_psi::TerminalPsiIdentity,
    pub profile: Result<target::TargetProfile, Arc<str>>, // `Err` carries the unrecognized deployment tag string.
    pub machine: Result<MachineId, &'static str>, // `Err` carries the entry-resolution failure reason.
}

/// Entry and execution facts projected from a checked program. The original
/// provider and interrupt admissions stay with installation planning.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NativeEntryFacts {
    pub terminal: terminal_psi::TerminalPsiIdentity,
    pub entry: MachineId,
    pub original_entry: Option<terminal_psi::TargetMachineCallable>,
    pub entry_has_body: bool,
    pub deployment: Option<DeploymentEntryFacts>,
    pub identities: terminal_psi::TerminalIdentityTable,
    pub entry_declaration: Option<terminal_psi::CheckedMachineDeclaration>,
    pub native_execution_scope: Option<std::sync::Arc<ExecutionReach>>,
    pub selected_provider_closure: Option<[u8; 32]>, // Digest binding the reach scope to one provider selection.
}

impl NativeEntryFacts {
    /// Check current entry custody without reopening an earlier executable graph.
    pub fn selected_terminal_entry(
        &self,
        identity: terminal_psi::TerminalPsiIdentity,
        entry: MachineId,
        native_target: target::NativeTarget,
    ) -> Result<Option<MachineId>, &'static str> {
        if self.terminal != identity || self.entry != entry {
            return Err("native object entry differs from its admitted executable input");
        }
        let Some(deployment) = &self.deployment else {
            return Ok(None);
        };
        let profile = deployment
            .profile
            .as_ref()
            .map_err(|_| "native object entry has an unknown admitted deployment tag")?;
        if profile.native_realization() != Some(native_target) {
            return Err("native object target differs from its admitted deployment profile");
        }
        deployment.machine.map(Some)
    }

    pub fn admits_hosted_entry(
        &self,
        identity: terminal_psi::TerminalPsiIdentity,
        entry: MachineId,
        profile: target::TargetProfile,
    ) -> bool {
        match &self.deployment {
            Some(deployment) => {
                deployment.terminal == identity
                    && deployment.profile.as_ref() == Ok(&profile)
                    && deployment.machine == Ok(entry)
            }
            None => {
                self.original_entry == Some(terminal_psi::TargetMachineCallable::Machine(entry))
            }
        }
    }

    pub const fn terminal(&self) -> terminal_psi::TerminalPsiIdentity {
        self.terminal
    }
    pub const fn entry(&self) -> MachineId {
        self.entry
    }
    pub fn has_entry_body(&self, entry: MachineId) -> bool {
        self.entry == entry && self.entry_has_body
    }

    pub const fn original_entry(&self) -> Option<terminal_psi::TargetMachineCallable> {
        self.original_entry
    }
    pub fn identities(&self) -> &terminal_psi::TerminalIdentityTable {
        &self.identities
    }
    pub fn entry_declaration(&self) -> Option<&terminal_psi::CheckedMachineDeclaration> {
        self.entry_declaration.as_ref()
    }
    pub fn native_execution_scope_for(
        &self,
        terminal: terminal_psi::TerminalPsiIdentity,
        target: target::NativeTarget,
        entry: MachineId,
        selected_provider_closure: [u8; 32],
    ) -> Result<Option<&ExecutionReach>, &'static str> {
        let Some(scope) = self.native_execution_scope.as_deref() else {
            return Ok(None);
        };
        let deployment = self
            .deployment
            .as_ref()
            .ok_or("native execution scope has no target selection custody")?;
        let profile = deployment
            .profile
            .as_ref()
            .map_err(|_| "native execution scope names an unknown target")?;
        if self.terminal != terminal
            || deployment.terminal != terminal
            || profile.native_target() != target
            || self.entry != entry
            || self.selected_provider_closure != Some(selected_provider_closure)
        {
            return Err(
                "native execution scope belongs to another artifact, target, entry or provider selection",
            );
        }
        Ok(Some(scope))
    }
}

pub const NATIVE_PUBLICATION_DOMAIN: &[u8] = b"omega.native-publication-facts.v4\0";

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NativeByteLiteral {
    pub operation: OperationId,
    pub place: PlaceId,
    pub alignment: u8, // Power of two in 1..=16; enforced by `NativePublicationFacts::seal`.
    pub bytes: Arc<[u8]>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NativeFunctionPublication {
    pub machine: MachineId,
    pub operation_count: u32, // Strict upper bound for every ordinal in `sites`.
    /// Ordered by site, with one exact original operation ordinal per site.
    /// Several control edges can belong to the same source operation.
    pub sites: Vec<(PsiProvenance, u32)>,
    /// Ordered by operation. Empty literals still have an explicit row.
    pub byte_literals: Vec<NativeByteLiteral>,
    /// The exact evaluated target of each source structural call, by operation.
    pub call_targets: Vec<(OperationId, crate::AbstractCallTarget)>,
}

impl NativeFunctionPublication {
    pub fn ordinal(&self, site: PsiProvenance) -> Option<u32> {
        self.sites
            .binary_search_by_key(&site, |row| row.0)
            .ok()
            .map(|position| self.sites[position].1)
    }

    pub fn byte_literal(&self, operation: OperationId) -> Option<&NativeByteLiteral> {
        self.byte_literals
            .binary_search_by_key(&operation, |row| row.operation)
            .ok()
            .map(|position| &self.byte_literals[position])
    }

    pub fn call_target(&self, operation: OperationId) -> Option<crate::AbstractCallTarget> {
        self.call_targets
            .binary_search_by_key(&operation, |row| row.0)
            .ok()
            .map(|position| self.call_targets[position].1)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NativePublicationFacts {
    functions: Arc<[NativeFunctionPublication]>, // Strictly sorted by `machine`; verified in `seal`.
    code_catalogs: crate::code_catalogs::NativeCodeCatalogs,
    boundary_owners: Arc<[MachineId]>, // Sorted subset of functions with a boundary call or external completion.
    identity: [u8; 32],                // Content digest of the canonical encoding.
}

impl NativePublicationFacts {
    pub fn seal(
        functions: Vec<NativeFunctionPublication>,
        code_catalogs: crate::code_catalogs::NativeCodeCatalogs,
    ) -> Result<Self, &'static str> {
        Self::seal_with_boundary_owners(functions, code_catalogs, Vec::new())
    }

    pub fn seal_with_boundary_owners(
        functions: Vec<NativeFunctionPublication>,
        code_catalogs: crate::code_catalogs::NativeCodeCatalogs,
        boundary_owners: Vec<MachineId>,
    ) -> Result<Self, &'static str> {
        if functions
            .windows(2)
            .any(|rows| rows[0].machine >= rows[1].machine)
        {
            return Err("publication functions are unordered or repeated");
        }
        let mut remaining = functions.iter();
        for &owner in &boundary_owners {
            if !remaining.any(|function| function.machine == owner) {
                return Err("publication boundary owners must be an ordered subset of functions");
            }
        }
        for function in &functions {
            let mut prev_site: Option<PsiProvenance> = None;
            for &(site, ordinal) in &function.sites {
                if let Some(prev) = prev_site
                    && prev >= site
                {
                    return Err("publication source sites are unordered or repeated");
                }
                if ordinal >= function.operation_count {
                    return Err("publication source ordinal exceeds its function");
                }
                prev_site = Some(site);
            }
            // `function.sites` is verified strictly sorted with all `Operation`
            // entries preceding `Edge` entries; validate sorted `call_targets`
            // and `byte_literals` with a monotonic O(N) scan instead of per-row
            // binary searches.
            let mut prev_call: Option<OperationId> = None;
            let mut call_site_cursor = 0usize;
            for &(operation, _) in &function.call_targets {
                if prev_call.is_some_and(|prev| prev >= operation) {
                    return Err(
                        "publication calls are repeated, unordered or have no source occurrence",
                    );
                }
                let target = PsiProvenance::Operation(operation);
                while call_site_cursor < function.sites.len()
                    && function.sites[call_site_cursor].0 < target
                {
                    call_site_cursor += 1;
                }
                if call_site_cursor >= function.sites.len()
                    || function.sites[call_site_cursor].0 != target
                {
                    return Err(
                        "publication calls are repeated, unordered or have no source occurrence",
                    );
                }
                prev_call = Some(operation);
            }
            let mut prev_literal: Option<OperationId> = None;
            let mut literal_site_cursor = 0usize;
            for literal in &function.byte_literals {
                if prev_literal.is_some_and(|prev| prev >= literal.operation) {
                    return Err("publication literals are unordered or repeated");
                }
                let target = PsiProvenance::Operation(literal.operation);
                while literal_site_cursor < function.sites.len()
                    && function.sites[literal_site_cursor].0 < target
                {
                    literal_site_cursor += 1;
                }
                if literal_site_cursor >= function.sites.len()
                    || function.sites[literal_site_cursor].0 != target
                {
                    return Err("publication literal has no source occurrence");
                }
                if !literal.alignment.is_power_of_two() || literal.alignment > 16 {
                    return Err("publication literal has unsupported alignment");
                }
                prev_literal = Some(literal.operation);
            }
        }
        // `encode` already prepends `NATIVE_PUBLICATION_DOMAIN`, so we pass an
        // empty domain here to keep `identity` equal to `content_identity(&encoded)`.
        // Buffer small canonical chunks on the stack so BLAKE3 hashes large SIMD
        // blocks instead of millions of 1â€“13 byte updates.
        let mut digest = DomainDigestEncoder::new(b"");
        let mut buffer = [0u8; 16_384];
        let mut buffered = 0usize;
        encode(&functions, &code_catalogs, &boundary_owners, |bytes| {
            if bytes.len() >= buffer.len() {
                if buffered != 0 {
                    digest.raw(&buffer[..buffered]);
                    buffered = 0;
                }
                digest.raw(bytes);
                return;
            }
            if buffered + bytes.len() > buffer.len() {
                digest.raw(&buffer[..buffered]);
                buffered = 0;
            }
            buffer[buffered..buffered + bytes.len()].copy_from_slice(bytes);
            buffered += bytes.len();
        });
        if buffered != 0 {
            digest.raw(&buffer[..buffered]);
        }
        Ok(Self {
            functions: functions.into(),
            boundary_owners: boundary_owners.into(),
            code_catalogs,
            identity: digest.finish(),
        })
    }

    pub fn functions(&self) -> &[NativeFunctionPublication] {
        &self.functions
    }

    pub const fn code_catalogs(&self) -> &crate::code_catalogs::NativeCodeCatalogs {
        &self.code_catalogs
    }

    pub fn owns_boundary(&self, machine: MachineId) -> bool {
        self.boundary_owners.binary_search(&machine).is_ok()
    }

    pub fn boundary_owners(&self) -> &[MachineId] {
        &self.boundary_owners
    }

    pub fn function(&self, machine: MachineId) -> Option<&NativeFunctionPublication> {
        self.functions
            .binary_search_by_key(&machine, |row| row.machine)
            .ok()
            .map(|position| &self.functions[position])
    }

    pub const fn identity_bytes(&self) -> [u8; 32] {
        self.identity
    }

    pub fn encode(&self, bytes: &mut Vec<u8>) {
        bytes.reserve(encoded_len(
            &self.functions,
            &self.code_catalogs,
            &self.boundary_owners,
        ));
        encode(
            &self.functions,
            &self.code_catalogs,
            &self.boundary_owners,
            |part| bytes.extend_from_slice(part),
        );
    }
}

impl Default for NativePublicationFacts {
    fn default() -> Self {
        Self::seal(Vec::new(), Default::default()).expect("the empty publication roster is ordered")
    }
}

// :PublicationWireLayout — `encoded_len` pre-sizes the output buffer in `encode`
// and must match the exact byte counts written by `encode` below.
fn encoded_len(
    functions: &[NativeFunctionPublication],
    code_catalogs: &crate::code_catalogs::NativeCodeCatalogs,
    boundary_owners: &[MachineId],
) -> usize {
    let mut total = NATIVE_PUBLICATION_DOMAIN.len()
        + 8
        + code_catalogs.encoded_len()
        + 8
        + 8 * boundary_owners.len();
    for function in functions {
        total += 8 + 4 + 8 + function.sites.len() * (1 + 8 + 4) + 8 + 8;
        for literal in &function.byte_literals {
            total += 8 + 8 + 1 + 8 + literal.bytes.len();
        }
        for (_, target) in &function.call_targets {
            total += 8 + match target {
                crate::AbstractCallTarget::Machine(_) => 9,
                crate::AbstractCallTarget::Callable { .. } => 17,
            };
        }
    }
    total
}

// :PublicationWireLayout
fn encode(
    functions: &[NativeFunctionPublication],
    code_catalogs: &crate::code_catalogs::NativeCodeCatalogs,
    boundary_owners: &[MachineId],
    mut write: impl FnMut(&[u8]),
) {
    write(NATIVE_PUBLICATION_DOMAIN);
    write(&(functions.len() as u64).to_le_bytes());
    for function in functions {
        let mut header = [0u8; 20];
        header[0..8].copy_from_slice(&function.machine.get().to_le_bytes());
        header[8..12].copy_from_slice(&function.operation_count.to_le_bytes());
        header[12..20].copy_from_slice(&(function.sites.len() as u64).to_le_bytes());
        write(&header);
        for (site, ordinal) in &function.sites {
            let (tag, identity) = match site {
                PsiProvenance::Operation(operation) => (0u8, operation.get()),
                PsiProvenance::Edge(edge) => (1u8, edge.get()),
            };
            let mut row = [0u8; 13];
            row[0] = tag;
            row[1..9].copy_from_slice(&identity.to_le_bytes());
            row[9..13].copy_from_slice(&ordinal.to_le_bytes());
            write(&row);
        }
        write(&(function.byte_literals.len() as u64).to_le_bytes());
        for literal in &function.byte_literals {
            let mut literal_header = [0u8; 25];
            literal_header[0..8].copy_from_slice(&literal.operation.get().to_le_bytes());
            literal_header[8..16].copy_from_slice(&literal.place.get().to_le_bytes());
            literal_header[16] = literal.alignment;
            literal_header[17..25].copy_from_slice(&(literal.bytes.len() as u64).to_le_bytes());
            write(&literal_header);
            write(&literal.bytes);
        }
        write(&(function.call_targets.len() as u64).to_le_bytes());
        for (operation, target) in &function.call_targets {
            write(&operation.get().to_le_bytes());
            target.visit_canonical_bytes(&mut write);
        }
    }
    write(&(boundary_owners.len() as u64).to_le_bytes());
    for owner in boundary_owners {
        write(&owner.get().to_le_bytes());
    }
    code_catalogs.encode(write);
}

#[cfg(test)]
mod tests;

#[cfg(test)]
mod buffered_seal_tests {
    use super::*;

    #[test]
    fn buffered_publication_seal_matches_encoded_identity_and_refuses_missing_site() {
        let machine = MachineId::new(42).unwrap();
        // Build >1,600 sites (>20 KiB encoded) so the 16 KiB stack hash buffer flushes multiple times.
        let site_count = 1_600u32;
        let mut sites = Vec::with_capacity(site_count as usize + 1);
        let mut call_targets = Vec::new();
        let mut byte_literals = Vec::new();
        for index in 0..site_count {
            let op = OperationId::new(u64::from(index) + 1).unwrap();
            sites.push((PsiProvenance::Operation(op), index));
            if index % 7 == 0 {
                call_targets.push((op, crate::AbstractCallTarget::Machine(machine)));
            }
            if index % 11 == 0 {
                byte_literals.push(NativeByteLiteral {
                    operation: op,
                    place: PlaceId::new(u64::from(index) + 100).unwrap(),
                    alignment: 4,
                    bytes: Arc::from(&[1u8, 2, 3, 4][..]),
                });
            }
        }
        sites.push((
            PsiProvenance::Edge(semantic_vocabulary::EdgeId::new(1).unwrap()),
            site_count,
        ));

        let valid_row = NativeFunctionPublication {
            machine,
            operation_count: site_count + 1,
            sites: sites.clone(),
            byte_literals: byte_literals.clone(),
            call_targets: call_targets.clone(),
        };
        let sealed = NativePublicationFacts::seal_with_boundary_owners(
            vec![valid_row],
            crate::code_catalogs::NativeCodeCatalogs::default(),
            vec![machine],
        )
        .expect("ordered large publication row seals cleanly");

        let mut encoded = Vec::new();
        sealed.encode(&mut encoded);
        assert!(
            encoded.len() > 16_384,
            "test must cross the 16 KiB hash buffer boundary"
        );
        let mut expected = DomainDigestEncoder::new(b"");
        expected.raw(&encoded);
        assert_eq!(
            sealed.identity_bytes(),
            expected.finish(),
            "buffered streaming seal identity must match full canonical byte encoding"
        );

        // Negative twin 1: call target referencing a missing site must fail closed.
        let mut missing_call_targets = call_targets;
        missing_call_targets.push((
            OperationId::new(u64::from(site_count) + 50).unwrap(),
            crate::AbstractCallTarget::Machine(machine),
        ));
        let bad_call_row = NativeFunctionPublication {
            machine,
            operation_count: site_count + 1,
            sites: sites.clone(),
            byte_literals: byte_literals.clone(),
            call_targets: missing_call_targets,
        };
        assert!(
            NativePublicationFacts::seal_with_boundary_owners(
                vec![bad_call_row],
                crate::code_catalogs::NativeCodeCatalogs::default(),
                vec![machine],
            )
            .is_err(),
            "monotonic cursor validation must refuse call targets absent from sites"
        );

        // Negative twin 2: byte literal referencing a missing site must fail closed.
        let mut missing_literals = byte_literals;
        missing_literals.push(NativeByteLiteral {
            operation: OperationId::new(u64::from(site_count) + 51).unwrap(),
            place: PlaceId::new(9999).unwrap(),
            alignment: 1,
            bytes: Arc::from(&[9u8][..]),
        });
        let bad_lit_row = NativeFunctionPublication {
            machine,
            operation_count: site_count + 1,
            sites,
            byte_literals: missing_literals,
            call_targets: Vec::new(),
        };
        assert!(
            NativePublicationFacts::seal_with_boundary_owners(
                vec![bad_lit_row],
                crate::code_catalogs::NativeCodeCatalogs::default(),
                vec![machine],
            )
            .is_err(),
            "monotonic cursor validation must refuse byte literals absent from sites"
        );
    }
}
