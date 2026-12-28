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
                    X86TargetFeature::Lzcnt => is_x86_feature_detected!("lzcnt"),
                    X86TargetFeature::Popcnt => is_x86_feature_detected!("popcnt"),
                    X86TargetFeature::Movbe => is_x86_feature_detected!("movbe"),
                    X86TargetFeature::Adx => is_x86_feature_detected!("adx"),
                    X86TargetFeature::Avx512Vbmi => is_x86_feature_detected!("avx512vbmi"),
                    X86TargetFeature::Avx512Vbmi2 => is_x86_feature_detected!("avx512vbmi2"),
                    X86TargetFeature::Avx512Bitalg => is_x86_feature_detected!("avx512bitalg"),
                };
                if supported {
                    features.with(feature)
                } else {
                    features
                }
            });
    Some(CpuFeatureSet::X86_64(features))
}

// Share the native encoder's OS mappings. Rust's feature macros combine AES
// with PMULL and can infer RDM on Windows without a processor feature ID.
#[cfg(all(target_arch = "aarch64", target_os = "linux"))]
fn host_supports(feature: target::Aarch64TargetFeature) -> bool {
    unsafe extern "C" {
        fn getauxval(entry: u64) -> u64;
    }
    let (entry, first_bit, count) = target::aarch64_linux_probe(feature);
    let mask = ((1u64 << count) - 1) << first_bit;
    // SAFETY: getauxval takes a scalar key and returns zero for an absent entry.
    let observed = unsafe { getauxval(entry) };
    observed & mask == mask
}

#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
fn host_supports(feature: target::Aarch64TargetFeature) -> bool {
    use std::ffi::{c_char, c_void};
    use std::mem::size_of_val;
    unsafe extern "C" {
        fn sysctlbyname(
            name: *const c_char,
            output: *mut c_void,
            size: *mut usize,
            input: *mut c_void,
            input_size: usize,
        ) -> i32;
    }
    let key = target::aarch64_macos_probe(feature);
    let mut value = 0u32;
    let mut size = size_of_val(&value);
    // SAFETY: key is NUL terminated and the writable output has exactly size bytes.
    let status = unsafe {
        sysctlbyname(
            key.as_ptr(),
            (&raw mut value).cast(),
            &mut size,
            std::ptr::null_mut(),
            0,
        )
    };
    status == 0 && size == size_of_val(&value) && value != 0
}

#[cfg(all(target_arch = "aarch64", target_os = "windows"))]
fn host_supports(feature: target::Aarch64TargetFeature) -> bool {
    #[link(name = "kernel32")]
    unsafe extern "system" {
        #[link_name = "IsProcessorFeaturePresent"]
        fn is_processor_feature_present(processor_feature: u32) -> i32;
    }
    target::aarch64_windows_probe(feature).is_some_and(|processor_feature| {
        // SAFETY: the input is a documented processor feature ID, passed by value.
        unsafe { is_processor_feature_present(processor_feature) != 0 }
    })
}

#[cfg(all(
    target_arch = "aarch64",
    any(target_os = "linux", target_os = "macos", target_os = "windows")
))]
fn capture_features() -> Option<CpuFeatureSet> {
    use target::{Aarch64FeatureSet, Aarch64TargetFeature};

    let features = Aarch64TargetFeature::ALL.into_iter().fold(
        Aarch64FeatureSet::EMPTY,
        |features, feature| {
            if host_supports(feature) {
                features.with(feature)
            } else {
                features
            }
        },
    );
    Some(CpuFeatureSet::Aarch64(features))
}

#[cfg(not(any(
    target_arch = "x86_64",
    all(
        target_arch = "aarch64",
        any(target_os = "linux", target_os = "macos", target_os = "windows")
    )
)))]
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
                    assert_eq!(
                        actual.contains(X86TargetFeature::Lzcnt),
                        is_x86_feature_detected!("lzcnt")
                    );
                    assert_eq!(
                        actual.contains(X86TargetFeature::Popcnt),
                        is_x86_feature_detected!("popcnt")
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
