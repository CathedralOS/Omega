// We encode crash causes, crash route buckets, evidence interface identities,
// and outcome-specific call evidence into `CanonicalBytes` for
// `structural_encoding`.

use super::super::carrier_encoding::{encode_ids, encode_optional, encode_structural_path_segment};
use super::super::proposition_encoding::encode_proposition;
use super::super::{
    CanonicalBytes, CrashCause, CrashPredicateTerm, CrashRouteBucket, CrashRouteGuard,
    EvidenceInterfaceIdentity, OutcomeSpecificCallEvidence,
};

pub(in super::super) fn encode_crash_cause(bytes: &mut CanonicalBytes, cause: CrashCause) {
    bytes.u8(match cause {
        CrashCause::Trap => 1,
        CrashCause::Abort => 2,
    });
}

pub(in super::super) fn encode_crash_predicate(
    bytes: &mut CanonicalBytes,
    predicate: &CrashPredicateTerm,
) {
    encode_proposition(bytes, predicate.proposition());
}

pub(in super::super) fn encode_crash_route_bucket(
    bytes: &mut CanonicalBytes,
    bucket: &CrashRouteBucket,
) {
    encode_crash_cause(bytes, bucket.cause);
    bytes.slice(
        &bucket.alternatives,
        |bytes, alternative| match alternative {
            CrashRouteGuard::Truth => bytes.u8(1),
            CrashRouteGuard::Predicate(predicate) => {
                bytes.u8(2);
                encode_crash_predicate(bytes, predicate);
            }
        },
    );
}

pub(in super::super) fn encode_evidence_interface(
    bytes: &mut CanonicalBytes,
    interface: &EvidenceInterfaceIdentity,
) {
    bytes.u32(interface.trait_identity.0);
    bytes.slice(&interface.arguments, |bytes, argument| {
        bytes.string(argument)
    });
    bytes.slice(&interface.requirements, |bytes, requirement| {
        bytes.u32(requirement.declaring_trait_identity.0);
        bytes.slice(&requirement.declaring_trait_arguments, |bytes, argument| {
            bytes.string(argument)
        });
        bytes.u32(requirement.requirement_identity.0);
    });
}

pub(in super::super) fn encode_outcome_specific_call_evidence(
    bytes: &mut CanonicalBytes,
    evidence: &OutcomeSpecificCallEvidence,
) {
    bytes.id(evidence.guard.result_type);
    bytes.id(evidence.guard.result_case);
    bytes.u32(evidence.position);
    bytes.id(evidence.callee_obligation);
    bytes.id(evidence.callee_term);
    bytes.string(&evidence.output_field);
    bytes.id(evidence.callee_proposition);
    bytes.id(evidence.instantiated_proposition);
    bytes.id(evidence.output);
    encode_optional(
        bytes,
        evidence.result_substitution.as_ref(),
        |bytes, substitution| {
            bytes.u32(substitution.argument_position);
            bytes.id(substitution.callee_result);
            bytes.id(substitution.caller_result);
        },
    );
    bytes.slice(&evidence.argument_substitutions, |bytes, substitution| {
        bytes.u32(substitution.argument_position);
        bytes.u32(substitution.parameter_position);
        encode_optional(
            bytes,
            substitution.structural_path.as_ref(),
            |bytes, path| {
                bytes.slice(path, encode_structural_path_segment);
            },
        );
    });
    bytes.id(evidence.validity.result);
    encode_ids(bytes, &evidence.validity.proposition_dependencies);
    encode_evidence_interface(bytes, &evidence.validity.evidence_interface);
    encode_ids(bytes, &evidence.validity.interface_dependencies);
    bytes.u32(evidence.expected_use_count);
    bytes.slice(&evidence.uses, |bytes, usage| {
        bytes.id(usage.target);
        bytes.u32(usage.input_position);
        bytes.id(usage.target_requirement);
        bytes.id(usage.target_term);
        bytes.id(usage.source);
        bytes.id(usage.instantiated_proposition);
        bytes.id(usage.target_parameter);
        bytes.id(usage.caller_result);
    });
}
