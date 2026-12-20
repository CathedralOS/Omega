// Probes host CPU ISA features when Psi execution targets the local native host.

use target::{CpuFeatureSet, TargetProfile};

pub fn capture_host_cpu_features(profile: TargetProfile) -> Option<CpuFeatureSet> {
    (TargetProfile::host_if_supported() == Some(profile))
        .then(capture_features)
        .flatten()
}

#[cfg(target_arch = "x86_64")]
fn capture_features() -> Option<CpuFeatureSet> {
    use std::arch::is_x86_feature_detected;
    use target::{X86FeatureSet, X86TargetFeature};

    // Rust's probe includes the OS-enabled XCR0 state for AVX and AVX-512.
    let features =
        X86TargetFeature::ALL
            .into_iter()
            .fold(X86FeatureSet::EMPTY, |features, feature| {
                let supported = match feature {
                    X86TargetFeature::Sse2 => is_x86_feature_detected!("sse2"),
                    X86TargetFeature::Sse3 => is_x86_feature_detected!("sse3"),
                    X86TargetFeature::Ssse3 => is_x86_feature_detected!("ssse3"),
                    X86TargetFeature::Sse4_1 => is_x86_feature_detected!("sse4.1"),
                    X86TargetFeature::Sse4_2 => is_x86_feature_detected!("sse4.2"),
                    X86TargetFeature::Avx => is_x86_feature_detected!("avx"),
                    X86TargetFeature::Avx2 => is_x86_feature_detected!("avx2"),
                    X86TargetFeature::Fma3 => is_x86_feature_detected!("fma"),
                    X86TargetFeature::Pclmulqdq => is_x86_feature_detected!("pclmulqdq"),
                    X86TargetFeature::Avx512f => is_x86_feature_detected!("avx512f"),
                    X86TargetFeature::Avx512bw => is_x86_feature_detected!("avx512bw"),
                    X86TargetFeature::Avx512dq => is_x86_feature_detected!("avx512dq"),
                    X86TargetFeature::Avx512vl => is_x86_feature_detected!("avx512vl"),
                    X86TargetFeature::F16c => is_x86_feature_detected!("f16c"),
                    X86TargetFeature::AvxVnni => is_x86_feature_detected!("avxvnni"),
                    X86TargetFeature::AesNi => is_x86_feature_detected!("aes"),
                    X86TargetFeature::ShaNi => is_x86_feature_detected!("sha"),
                    X86TargetFeature::CompareExchange16Bytes => {
                        is_x86_feature_detected!("cmpxchg16b")
                    }
                    X86TargetFeature::Avx512Vnni => is_x86_feature_detected!("avx512vnni"),
                    X86TargetFeature::Bmi1 => is_x86_feature_detected!("bmi1"),
                    X86TargetFeature::Bmi2 => is_x86_feature_detected!("bmi2"),
                };
                if supported {
                    features.with(feature)
                } else {
                    features
                }
            });
    Some(CpuFeatureSet::X86_64(features))
}

#[cfg(target_arch = "aarch64")]
fn capture_features() -> Option<CpuFeatureSet> {
    use std::arch::is_aarch64_feature_detected;
    use target::{Aarch64FeatureSet, Aarch64TargetFeature};

    let features = Aarch64TargetFeature::ALL.into_iter().fold(
        Aarch64FeatureSet::EMPTY,
        |features, feature| {
            let supported = match feature {
                Aarch64TargetFeature::Neon => is_aarch64_feature_detected!("neon"),
                Aarch64TargetFeature::DotProd => is_aarch64_feature_detected!("dotprod"),
                Aarch64TargetFeature::Pmull => is_aarch64_feature_detected!("pmull"),
                Aarch64TargetFeature::Sha3 => is_aarch64_feature_detected!("sha3"),
                Aarch64TargetFeature::Sve => is_aarch64_feature_detected!("sve"),
            };
            if supported {
                features.with(feature)
            } else {
                features
            }
        },
    );
    Some(CpuFeatureSet::Aarch64(features))
}

#[cfg(not(any(target_arch = "x86_64", target_arch = "aarch64")))]
fn capture_features() -> Option<CpuFeatureSet> {
    None
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_the_exact_host_target_observes_host_features() {
        let Some(host) = TargetProfile::host_if_supported() else {
            return;
        };
        let actual = capture_host_cpu_features(host).unwrap();
        let baseline = target::target_profile_baseline_features(host).unwrap();
        match (actual, baseline) {
            (CpuFeatureSet::X86_64(actual), CpuFeatureSet::X86_64(baseline)) => {
                assert!(actual.satisfies(baseline));
                #[cfg(target_arch = "x86_64")]
                {
                    use std::arch::is_x86_feature_detected;
                    use target::X86TargetFeature;

                    assert_eq!(
                        actual.contains(X86TargetFeature::Bmi1),
                        is_x86_feature_detected!("bmi1")
                    );
                    assert_eq!(
                        actual.contains(X86TargetFeature::Bmi2),
                        is_x86_feature_detected!("bmi2")
                    );
                }
            }
            (CpuFeatureSet::Aarch64(actual), CpuFeatureSet::Aarch64(baseline)) => {
                assert!(actual.satisfies(baseline));
            }
            _ => panic!("host observations must match the host ISA"),
        }
        for profile in TargetProfile::ALL {
            if profile != host {
                assert_eq!(capture_host_cpu_features(profile), None);
            }
        }
    }
}
