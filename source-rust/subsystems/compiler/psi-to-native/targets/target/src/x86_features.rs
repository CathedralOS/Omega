/*
We model closed target-feature requirements, explicit deployment feature claims,
and differential cancellation receipts for x86-64 scalar FMA (`Avx` and `Fma3`).
We bind every requirement and admitted provider receipt to its exact
`TargetProfile` without inferring hardware capabilities from the build host.
*/

use crate::digest_encoder::DomainDigestEncoder;

use crate::{Architecture, TargetProfile};

const X86_FEATURE_REQUIREMENT_SCHEMA: &[u8] = b"omega.x86-feature-requirement.v1";
const X86_DEPLOYMENT_FEATURES_SCHEMA: &[u8] = b"omega.x86-deployment-features.v1";
const X86_SCALAR_FMA_DIFFERENTIAL_SCHEMA: &[u8] = b"omega.x86-scalar-fma-differential.v1";
const X86_SCALAR_FMA_PROVIDER_SCHEMA: &[u8] = b"omega.x86-scalar-fma-provider.v1";

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub enum X86TargetFeature {
    Sse2,
    Sse3,
    Ssse3,
    Sse4_1,
    Sse4_2,
    Avx,
    Avx2,
    Fma3,
    Pclmulqdq,
    Avx512f,
    Avx512bw,
    Avx512dq,
    Avx512vl,
    F16c,
    AvxVnni,
    AesNi,
    ShaNi,
    CompareExchange16Bytes,
    Avx512Vnni,
}

impl X86TargetFeature {
    pub const fn source_case(self) -> &'static str {
        match self {
            Self::Sse2 => "Sse2",
            Self::Sse3 => "Sse3",
            Self::Ssse3 => "Ssse3",
            Self::Sse4_1 => "Sse4_1",
            Self::Sse4_2 => "Sse4_2",
            Self::Avx => "Avx",
            Self::Avx2 => "Avx2",
            Self::Fma3 => "Fma",
            Self::Pclmulqdq => "Pclmulqdq",
            Self::Avx512f => "Avx512f",
            Self::Avx512bw => "Avx512bw",
            Self::Avx512dq => "Avx512dq",
            Self::Avx512vl => "Avx512vl",
            Self::F16c => "F16c",
            Self::AvxVnni => "AvxVnni",
            Self::AesNi => "AesNi",
            Self::ShaNi => "ShaNi",
            Self::CompareExchange16Bytes => "CompareExchange16Bytes",
            Self::Avx512Vnni => "Avx512Vnni",
        }
    }

    pub const ALL: [Self; 19] = [
        Self::Sse2,
        Self::Sse3,
        Self::Ssse3,
        Self::Sse4_1,
        Self::Sse4_2,
        Self::Avx,
        Self::Avx2,
        Self::Fma3,
        Self::Pclmulqdq,
        Self::Avx512f,
        Self::Avx512bw,
        Self::Avx512dq,
        Self::Avx512vl,
        Self::F16c,
        Self::AvxVnni,
        Self::AesNi,
        Self::ShaNi,
        Self::CompareExchange16Bytes,
        Self::Avx512Vnni,
    ];

    pub const fn name(self) -> &'static str {
        match self {
            Self::Sse2 => "sse2",
            Self::Sse3 => "sse3",
            Self::Ssse3 => "ssse3",
            Self::Sse4_1 => "sse4_1",
            Self::Sse4_2 => "sse4_2",
            Self::Avx => "avx",
            Self::Avx2 => "avx2",
            Self::Fma3 => "fma3",
            Self::Pclmulqdq => "pclmulqdq",
            Self::Avx512f => "avx512f",
            Self::Avx512bw => "avx512bw",
            Self::Avx512dq => "avx512dq",
            Self::Avx512vl => "avx512vl",
            Self::F16c => "f16c",
            Self::AvxVnni => "avx_vnni",
            Self::Avx512Vnni => "avx512_vnni",
            Self::AesNi => "aes_ni",
            Self::ShaNi => "sha_ni",
            Self::CompareExchange16Bytes => "cmpxchg16b",
        }
    }

    // Preserves legacy scalar-FMA digest tags (`Avx = 1`, `Fma3 = 2`).
    pub const fn tag(self) -> u8 {
        match self {
            Self::Avx => 1,
            Self::Fma3 => 2,
            Self::Sse2 => 3,
            Self::Sse3 => 4,
            Self::Ssse3 => 5,
            Self::Sse4_1 => 6,
            Self::Sse4_2 => 7,
            Self::Avx2 => 8,
            Self::Pclmulqdq => 9,
            Self::Avx512f => 10,
            Self::Avx512bw => 11,
            Self::Avx512dq => 12,
            Self::Avx512vl => 13,
            Self::F16c => 14,
            Self::AvxVnni => 15,
            Self::Avx512Vnni => 19,
            Self::AesNi => 16,
            Self::ShaNi => 17,
            Self::CompareExchange16Bytes => 18,
        }
    }

    const fn bit(self) -> u32 {
        1u32 << (self.tag() - 1)
    }
}

/// Closed bitset of x86-64 CPU target features with ISA implication closure.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default, Hash)]
pub struct X86FeatureSet(u32);

impl X86FeatureSet {
    pub const EMPTY: Self = Self(0);
    /// Architectural x86-64 baseline (SSE2 is mandatory in 64-bit mode).
    pub const BASELINE_X86_64: Self = Self::from_feature(X86TargetFeature::Sse2);

    pub const fn from_feature(feature: X86TargetFeature) -> Self {
        Self(feature.bit())
    }

    pub const fn from_slice(features: &[X86TargetFeature]) -> Self {
        let mut feature_bits = 0u32;
        let mut feature_index = 0;
        while feature_index < features.len() {
            feature_bits |= features[feature_index].bit();
            feature_index += 1;
        }
        Self(feature_bits)
    }

    pub const fn is_empty(self) -> bool {
        self.0 == 0
    }

    pub const fn with(self, feature: X86TargetFeature) -> Self {
        Self(self.0 | feature.bit())
    }

    pub(crate) const fn without(self, feature: X86TargetFeature) -> Self {
        Self(self.0 & !feature.bit())
    }

    pub const fn union(self, other: Self) -> Self {
        Self(self.0 | other.0)
    }

    pub const fn contains(self, feature: X86TargetFeature) -> bool {
        (self.0 & feature.bit()) != 0
    }

    /// Expands this set with all features architecturally implied by its members.
    pub const fn with_implied(self) -> Self {
        let mut bits = self.0;
        if (bits
            & (X86TargetFeature::Avx512bw.bit()
                | X86TargetFeature::Avx512dq.bit()
                | X86TargetFeature::Avx512Vnni.bit()
                | X86TargetFeature::Avx512vl.bit()))
            != 0
        {
            bits |= X86TargetFeature::Avx512f.bit();
        }
        if (bits & X86TargetFeature::AvxVnni.bit()) != 0 {
            bits |= X86TargetFeature::Avx2.bit();
        }
        if (bits & X86TargetFeature::Avx512f.bit()) != 0 {
            bits |= X86TargetFeature::Avx2.bit() | X86TargetFeature::Fma3.bit();
        }
        if (bits
            & (X86TargetFeature::Avx2.bit()
                | X86TargetFeature::Fma3.bit()
                | X86TargetFeature::F16c.bit()))
            != 0
        {
            bits |= X86TargetFeature::Avx.bit();
        }
        if (bits & X86TargetFeature::Avx.bit()) != 0 {
            bits |= X86TargetFeature::Sse4_2.bit();
        }
        if (bits & X86TargetFeature::Sse4_2.bit()) != 0 {
            bits |= X86TargetFeature::Sse4_1.bit();
        }
        if (bits & X86TargetFeature::Sse4_1.bit()) != 0 {
            bits |= X86TargetFeature::Ssse3.bit();
        }
        if (bits & X86TargetFeature::Ssse3.bit()) != 0 {
            bits |= X86TargetFeature::Sse3.bit();
        }
        if (bits & (X86TargetFeature::Sse3.bit() | X86TargetFeature::Pclmulqdq.bit())) != 0 {
            bits |= X86TargetFeature::Sse2.bit();
        }
        Self(bits)
    }

    /// Returns true if this feature set (after implication closure) covers every
    /// feature required by `required`.
    pub const fn satisfies(self, required: Self) -> bool {
        let available_feature_bits = self.with_implied().0;
        let required_feature_bits = required.with_implied().0;
        (required_feature_bits & !available_feature_bits) == 0
    }

    /// Returns the required features not satisfied by this set.
    pub const fn missing_for(self, required: Self) -> Self {
        let available_feature_bits = self.with_implied().0;
        let required_feature_bits = required.with_implied().0;
        Self(required_feature_bits & !available_feature_bits)
    }

    pub fn iter(self) -> impl Iterator<Item = X86TargetFeature> {
        X86TargetFeature::ALL
            .into_iter()
            .filter(move |&feature| self.contains(feature))
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum X86ScalarFmaSlot {
    Binary32,
    Binary64,
}

impl X86ScalarFmaSlot {
    pub const ALL: [Self; 2] = [Self::Binary32, Self::Binary64];

    pub const fn requirement_identity(self) -> &'static str {
        match self {
            Self::Binary32 => "F32::fused_multiply_add",
            Self::Binary64 => "F64::fused_multiply_add",
        }
    }

    pub const fn realization_identity(self) -> &'static str {
        match self {
            Self::Binary32 => "x86_64::VFMADD132SS",
            Self::Binary64 => "x86_64::VFMADD132SD",
        }
    }
}

pub const X86_SCALAR_FMA_REQUIRED_FEATURES: [X86TargetFeature; 2] =
    [X86TargetFeature::Avx, X86TargetFeature::Fma3];

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct X86FeatureRequirement {
    profile: TargetProfile,
    features: [X86TargetFeature; 2],
    identity: [u8; 32],
}

impl X86FeatureRequirement {
    pub fn scalar_fma(profile: TargetProfile) -> Option<Self> {
        if profile.native_target().architecture != Architecture::X86_64 {
            return None;
        }
        let features = X86_SCALAR_FMA_REQUIRED_FEATURES;
        Some(Self {
            profile,
            features,
            identity: requirement_identity(profile, &features),
        })
    }

    pub const fn profile(self) -> TargetProfile {
        self.profile
    }

    pub const fn features(self) -> &'static [X86TargetFeature; 2] {
        &X86_SCALAR_FMA_REQUIRED_FEATURES
    }

    pub const fn identity(self) -> [u8; 32] {
        self.identity
    }

    pub fn has_canonical_identity(self) -> bool {
        self.features == X86_SCALAR_FMA_REQUIRED_FEATURES
            && self.identity == requirement_identity(self.profile, &self.features)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct X86DeploymentFeatures {
    profile: TargetProfile,
    features: [X86TargetFeature; 2],
    identity: [u8; 32],
}

impl X86DeploymentFeatures {
    pub fn scalar_fma(
        profile: TargetProfile,
        features: &[X86TargetFeature],
    ) -> Result<Self, X86ScalarFmaAdmissionError> {
        if profile.native_target().architecture != Architecture::X86_64 {
            return Err(X86ScalarFmaAdmissionError::UnsupportedProfile(profile));
        }
        if features != X86_SCALAR_FMA_REQUIRED_FEATURES {
            return Err(X86ScalarFmaAdmissionError::MissingExactFeatureSet);
        }
        let features = X86_SCALAR_FMA_REQUIRED_FEATURES;
        Ok(Self {
            profile,
            features,
            identity: deployment_features_identity(profile, &features),
        })
    }

    pub const fn profile(self) -> TargetProfile {
        self.profile
    }

    pub const fn features(self) -> &'static [X86TargetFeature; 2] {
        &X86_SCALAR_FMA_REQUIRED_FEATURES
    }

    pub const fn identity(self) -> [u8; 32] {
        self.identity
    }

    pub fn has_canonical_identity(self) -> bool {
        self.features == X86_SCALAR_FMA_REQUIRED_FEATURES
            && self.identity == deployment_features_identity(self.profile, &self.features)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct X86ScalarFmaDifferentialReceipt {
    slot: X86ScalarFmaSlot,
    operand_bits: [u64; 3],
    fused_result_bits: u64,
    multiply_then_add_result_bits: u64,
    identity: [u8; 32],
}

impl X86ScalarFmaDifferentialReceipt {
    pub fn admit(
        slot: X86ScalarFmaSlot,
        operand_bits: [u64; 3],
        fused_result_bits: u64,
        multiply_then_add_result_bits: u64,
    ) -> Result<Self, X86ScalarFmaAdmissionError> {
        let (expected_operands, expected_fused, expected_unfused) = differential_vector(slot);
        if operand_bits != expected_operands
            || fused_result_bits != expected_fused
            || multiply_then_add_result_bits != expected_unfused
            || fused_result_bits == multiply_then_add_result_bits
        {
            return Err(X86ScalarFmaAdmissionError::InvalidDifferentialReceipt(slot));
        }
        let identity = differential_identity(
            slot,
            &operand_bits,
            fused_result_bits,
            multiply_then_add_result_bits,
        );
        Ok(Self {
            slot,
            operand_bits,
            fused_result_bits,
            multiply_then_add_result_bits,
            identity,
        })
    }

    pub const fn slot(self) -> X86ScalarFmaSlot {
        self.slot
    }

    pub const fn operand_bits(self) -> [u64; 3] {
        self.operand_bits
    }

    pub const fn fused_result_bits(self) -> u64 {
        self.fused_result_bits
    }

    pub const fn multiply_then_add_result_bits(self) -> u64 {
        self.multiply_then_add_result_bits
    }

    pub const fn identity(self) -> [u8; 32] {
        self.identity
    }

    pub fn has_canonical_identity(self) -> bool {
        Self::admit(
            self.slot,
            self.operand_bits,
            self.fused_result_bits,
            self.multiply_then_add_result_bits,
        )
        .is_ok_and(|expected| expected == self)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct AdmittedX86ScalarFmaProvider {
    requirement: X86FeatureRequirement,
    deployment: X86DeploymentFeatures,
    differential_receipts: [X86ScalarFmaDifferentialReceipt; 2],
    identity: [u8; 32],
}

impl AdmittedX86ScalarFmaProvider {
    pub fn from_deployment_claim(
        profile: TargetProfile,
        features: &[X86TargetFeature],
    ) -> Result<Self, X86ScalarFmaAdmissionError> {
        let requirement = X86FeatureRequirement::scalar_fma(profile)
            .ok_or(X86ScalarFmaAdmissionError::UnsupportedProfile(profile))?;
        let deployment = X86DeploymentFeatures::scalar_fma(profile, features)?;
        let differential_receipts = X86ScalarFmaSlot::ALL.map(|slot| {
            let (operand_bits, fused_result_bits, multiply_then_add_result_bits) =
                differential_vector(slot);
            X86ScalarFmaDifferentialReceipt::admit(
                slot,
                operand_bits,
                fused_result_bits,
                multiply_then_add_result_bits,
            )
            .expect("closed scalar FMA semantic vector must remain canonical")
        });
        Self::admit(requirement, deployment, differential_receipts)
    }

    pub fn admit(
        requirement: X86FeatureRequirement,
        deployment: X86DeploymentFeatures,
        differential_receipts: [X86ScalarFmaDifferentialReceipt; 2],
    ) -> Result<Self, X86ScalarFmaAdmissionError> {
        if !requirement.has_canonical_identity() || !deployment.has_canonical_identity() {
            return Err(X86ScalarFmaAdmissionError::NonCanonicalIdentity);
        }
        if requirement.profile() != deployment.profile() {
            return Err(X86ScalarFmaAdmissionError::ProfileMismatch);
        }
        for (expected_slot, receipt) in X86ScalarFmaSlot::ALL.into_iter().zip(differential_receipts)
        {
            if receipt.slot() != expected_slot || !receipt.has_canonical_identity() {
                return Err(X86ScalarFmaAdmissionError::InvalidDifferentialReceipt(
                    expected_slot,
                ));
            }
        }
        let identity = provider_identity(requirement, deployment, &differential_receipts);
        Ok(Self {
            requirement,
            deployment,
            differential_receipts,
            identity,
        })
    }

    pub const fn profile(self) -> TargetProfile {
        self.requirement.profile()
    }

    pub const fn requirement(self) -> X86FeatureRequirement {
        self.requirement
    }

    pub const fn deployment(self) -> X86DeploymentFeatures {
        self.deployment
    }

    pub const fn selected_slots(self) -> &'static [X86ScalarFmaSlot; 2] {
        &X86ScalarFmaSlot::ALL
    }

    pub const fn differential_receipts(&self) -> &[X86ScalarFmaDifferentialReceipt; 2] {
        &self.differential_receipts
    }

    pub const fn identity(self) -> [u8; 32] {
        self.identity
    }

    pub fn admits(self, requirement: X86FeatureRequirement, slot: X86ScalarFmaSlot) -> bool {
        self.has_canonical_identity()
            && requirement == self.requirement
            && X86ScalarFmaSlot::ALL.contains(&slot)
    }

    pub fn has_canonical_identity(self) -> bool {
        Self::admit(
            self.requirement,
            self.deployment,
            self.differential_receipts,
        )
        .is_ok_and(|expected| expected == self)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum X86ScalarFmaAdmissionError {
    UnsupportedProfile(TargetProfile),
    MissingExactFeatureSet,
    ProfileMismatch,
    InvalidDifferentialReceipt(X86ScalarFmaSlot),
    NonCanonicalIdentity,
}

fn requirement_identity(profile: TargetProfile, features: &[X86TargetFeature; 2]) -> [u8; 32] {
    let mut digest =
        crate::digest_encoder::DomainDigestEncoder::new(X86_FEATURE_REQUIREMENT_SCHEMA);
    let profile = profile.identity().as_str().as_bytes();
    digest.bytes(profile);
    digest.u64(features.len() as u64);
    for feature in features {
        digest.byte(feature.tag());
    }
    digest.finish()
}

fn deployment_features_identity(
    profile: TargetProfile,
    features: &[X86TargetFeature; 2],
) -> [u8; 32] {
    let mut digest =
        crate::digest_encoder::DomainDigestEncoder::new(X86_DEPLOYMENT_FEATURES_SCHEMA);
    hash_profile_and_features(&mut digest, profile, features);
    digest.finish()
}

fn hash_profile_and_features(
    digest: &mut DomainDigestEncoder,
    profile: TargetProfile,
    features: &[X86TargetFeature; 2],
) {
    let profile = profile.identity().as_str().as_bytes();
    digest.bytes(profile);
    digest.u64(features.len() as u64);
    for feature in features {
        digest.byte(feature.tag());
    }
}

fn differential_vector(slot: X86ScalarFmaSlot) -> ([u64; 3], u64, u64) {
    match slot {
        X86ScalarFmaSlot::Binary32 => ([0x3f80_0001, 0x3f7f_fffe, 0xbf80_0000], 0xa880_0000, 0),
        X86ScalarFmaSlot::Binary64 => (
            [
                0x3ff0_0000_0000_0001,
                0x3fef_ffff_ffff_fffe,
                0xbff0_0000_0000_0000,
            ],
            0xb970_0000_0000_0000,
            0,
        ),
    }
}

fn differential_identity(
    slot: X86ScalarFmaSlot,
    operand_bits: &[u64; 3],
    fused_result_bits: u64,
    multiply_then_add_result_bits: u64,
) -> [u8; 32] {
    let mut digest =
        crate::digest_encoder::DomainDigestEncoder::new(X86_SCALAR_FMA_DIFFERENTIAL_SCHEMA);
    digest.byte(slot_tag(slot));
    for bits in operand_bits {
        digest.u64(*bits);
    }
    digest.u64(fused_result_bits);
    digest.u64(multiply_then_add_result_bits);
    digest.finish()
}

fn provider_identity(
    requirement: X86FeatureRequirement,
    deployment: X86DeploymentFeatures,
    differential_receipts: &[X86ScalarFmaDifferentialReceipt; 2],
) -> [u8; 32] {
    let mut digest =
        crate::digest_encoder::DomainDigestEncoder::new(X86_SCALAR_FMA_PROVIDER_SCHEMA);
    digest.raw(&requirement.identity());
    digest.raw(&deployment.identity());
    for (slot, receipt) in X86ScalarFmaSlot::ALL.into_iter().zip(differential_receipts) {
        digest.byte(slot_tag(slot));
        digest.raw(slot.requirement_identity().as_bytes());
        digest.raw(slot.realization_identity().as_bytes());
        digest.raw(&receipt.identity());
    }
    digest.finish()
}

const fn slot_tag(slot: X86ScalarFmaSlot) -> u8 {
    match slot {
        X86ScalarFmaSlot::Binary32 => 1,
        X86ScalarFmaSlot::Binary64 => 2,
    }
}

#[cfg(test)]
mod tests {
    use super::{
        AdmittedX86ScalarFmaProvider, TargetProfile, X86_SCALAR_FMA_REQUIRED_FEATURES,
        X86DeploymentFeatures, X86FeatureRequirement, X86ScalarFmaAdmissionError,
        X86ScalarFmaDifferentialReceipt, X86ScalarFmaSlot, X86TargetFeature,
    };

    fn differential_receipts() -> [X86ScalarFmaDifferentialReceipt; 2] {
        [
            X86ScalarFmaDifferentialReceipt::admit(
                X86ScalarFmaSlot::Binary32,
                [0x3f80_0001, 0x3f7f_fffe, 0xbf80_0000],
                0xa880_0000,
                0,
            )
            .unwrap(),
            X86ScalarFmaDifferentialReceipt::admit(
                X86ScalarFmaSlot::Binary64,
                [
                    0x3ff0_0000_0000_0001,
                    0x3fef_ffff_ffff_fffe,
                    0xbff0_0000_0000_0000,
                ],
                0xb970_0000_0000_0000,
                0,
            )
            .unwrap(),
        ]
    }

    #[test]
    fn scalar_fma_requires_exact_avx_and_fma3_without_host_inference() {
        for profile in [
            TargetProfile::LinuxX64,
            TargetProfile::WindowsX64,
            TargetProfile::UefiX64,
        ] {
            let requirement = X86FeatureRequirement::scalar_fma(profile).unwrap();
            assert_eq!(requirement.profile(), profile);
            assert_eq!(requirement.features(), &X86_SCALAR_FMA_REQUIRED_FEATURES);
            assert!(requirement.has_canonical_identity());
        }
        assert!(X86FeatureRequirement::scalar_fma(TargetProfile::LinuxArm64).is_none());
        assert!(X86FeatureRequirement::scalar_fma(TargetProfile::MacosArm64).is_none());
    }

    #[test]
    fn scalar_fma_requirement_identity_binds_exact_profile() {
        let linux = X86FeatureRequirement::scalar_fma(TargetProfile::LinuxX64).unwrap();
        let windows = X86FeatureRequirement::scalar_fma(TargetProfile::WindowsX64).unwrap();
        let uefi = X86FeatureRequirement::scalar_fma(TargetProfile::UefiX64).unwrap();
        assert_ne!(linux.identity(), windows.identity());
        assert_ne!(windows.identity(), uefi.identity());
        assert_ne!(linux.identity(), uefi.identity());
    }

    #[test]
    fn deployment_admission_selects_both_generic_slots_only_for_exact_features() {
        let profile = TargetProfile::LinuxX64;
        let requirement = X86FeatureRequirement::scalar_fma(profile).unwrap();
        let deployment = X86DeploymentFeatures::scalar_fma(
            profile,
            &[X86TargetFeature::Avx, X86TargetFeature::Fma3],
        )
        .unwrap();
        let admitted =
            AdmittedX86ScalarFmaProvider::admit(requirement, deployment, differential_receipts())
                .unwrap();

        assert!(admitted.has_canonical_identity());
        assert_eq!(admitted.selected_slots(), &X86ScalarFmaSlot::ALL);
        for slot in X86ScalarFmaSlot::ALL {
            assert!(admitted.admits(requirement, slot));
            assert!(slot.requirement_identity().contains("fused_multiply_add"));
            assert!(slot.realization_identity().contains("VFMADD132"));
        }
        assert_eq!(
            X86DeploymentFeatures::scalar_fma(profile, &[X86TargetFeature::Avx]),
            Err(X86ScalarFmaAdmissionError::MissingExactFeatureSet)
        );
        assert_eq!(
            X86DeploymentFeatures::scalar_fma(
                profile,
                &[X86TargetFeature::Fma3, X86TargetFeature::Avx],
            ),
            Err(X86ScalarFmaAdmissionError::MissingExactFeatureSet)
        );
    }

    #[test]
    fn admission_rejects_cross_profile_and_incomplete_differential_evidence() {
        let linux_requirement = X86FeatureRequirement::scalar_fma(TargetProfile::LinuxX64).unwrap();
        let windows_deployment = X86DeploymentFeatures::scalar_fma(
            TargetProfile::WindowsX64,
            &X86_SCALAR_FMA_REQUIRED_FEATURES,
        )
        .unwrap();
        assert_eq!(
            AdmittedX86ScalarFmaProvider::admit(
                linux_requirement,
                windows_deployment,
                differential_receipts(),
            ),
            Err(X86ScalarFmaAdmissionError::ProfileMismatch)
        );

        assert_eq!(
            X86ScalarFmaDifferentialReceipt::admit(
                X86ScalarFmaSlot::Binary32,
                [0x3f80_0001, 0x3f7f_fffe, 0xbf80_0000],
                0,
                0,
            ),
            Err(X86ScalarFmaAdmissionError::InvalidDifferentialReceipt(
                X86ScalarFmaSlot::Binary32
            ))
        );
        let mut reversed = differential_receipts();
        reversed.swap(0, 1);
        let linux_deployment = X86DeploymentFeatures::scalar_fma(
            TargetProfile::LinuxX64,
            &X86_SCALAR_FMA_REQUIRED_FEATURES,
        )
        .unwrap();
        assert_eq!(
            AdmittedX86ScalarFmaProvider::admit(linux_requirement, linux_deployment, reversed,),
            Err(X86ScalarFmaAdmissionError::InvalidDifferentialReceipt(
                X86ScalarFmaSlot::Binary32
            ))
        );
    }

    #[test]
    fn provider_identity_binds_the_exact_deployment_profile() {
        let admit = |profile| {
            let requirement = X86FeatureRequirement::scalar_fma(profile).unwrap();
            let deployment =
                X86DeploymentFeatures::scalar_fma(profile, &X86_SCALAR_FMA_REQUIRED_FEATURES)
                    .unwrap();
            AdmittedX86ScalarFmaProvider::admit(requirement, deployment, differential_receipts())
                .unwrap()
        };
        assert_ne!(
            admit(TargetProfile::LinuxX64).identity(),
            admit(TargetProfile::WindowsX64).identity()
        );
    }

    #[test]
    fn deployment_claim_factory_is_profile_bound_and_not_host_inferred() {
        let linux = AdmittedX86ScalarFmaProvider::from_deployment_claim(
            TargetProfile::LinuxX64,
            &X86_SCALAR_FMA_REQUIRED_FEATURES,
        )
        .unwrap();
        let windows = AdmittedX86ScalarFmaProvider::from_deployment_claim(
            TargetProfile::WindowsX64,
            &X86_SCALAR_FMA_REQUIRED_FEATURES,
        )
        .unwrap();

        assert!(linux.has_canonical_identity());
        assert!(windows.has_canonical_identity());
        assert_ne!(linux.identity(), windows.identity());
        assert_eq!(
            AdmittedX86ScalarFmaProvider::from_deployment_claim(
                TargetProfile::LinuxX64,
                &[X86TargetFeature::Avx],
            ),
            Err(X86ScalarFmaAdmissionError::MissingExactFeatureSet)
        );
        assert_eq!(
            AdmittedX86ScalarFmaProvider::from_deployment_claim(
                TargetProfile::LinuxArm64,
                &X86_SCALAR_FMA_REQUIRED_FEATURES,
            ),
            Err(X86ScalarFmaAdmissionError::UnsupportedProfile(
                TargetProfile::LinuxArm64
            ))
        );
    }
}
