// Closed conformance applications, realization schemas, and their canonical BLAKE3 commitments and FNV-1a fingerprints.

use crate::{TerminalIdentityIndex, TerminalIdentityTable};
use semantic_vocabulary::MachineId;

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ClosedConformanceApplication {
    pub owner: MachineId,
    pub declaration_identity: TerminalIdentityIndex,
    pub telescope: Vec<ClosedConformanceParameterBinding>,
    pub trait_identity: TerminalIdentityIndex,
    pub trait_lifetime_arguments: Vec<std::sync::Arc<str>>,
    pub trait_arguments: Vec<std::sync::Arc<str>>,
    pub realization_callables: Vec<ClosedConformanceRealizationCallable>,
    pub schemas: Vec<ClosedConformanceSchema>,
    pub static_applications: Vec<ClosedConformanceStaticApplication>,
    pub rows: Vec<ClosedConformanceRow>,
    pub report_fingerprint: u64, // FNV-1a over canonical bytes; excluded from the byte stream itself.
    pub commitment: ClosedConformanceApplicationCommitment, // BLAKE3 v8 digest; excluded from the byte stream itself.
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ClosedConformanceSchemaKind {
    Nongeneric,
    Finite,
    Open,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ClosedConformanceSchema {
    pub requirement_declaration: crate::NominalDeclarationIdentity,
    pub declaring_trait_identity: TerminalIdentityIndex,
    pub public_requirement_identity: TerminalIdentityIndex,
    pub requirement_identity: TerminalIdentityIndex,
    pub realization_identity: TerminalIdentityIndex,
    pub definition: Vec<u8>,
    pub kind: ClosedConformanceSchemaKind,
    pub lifetime_parameter_count: u32,
    pub parameter_kinds: Vec<u8>,
    pub finite_tuples: Option<Vec<Vec<TerminalIdentityIndex>>>,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ClosedConformanceStaticApplication {
    pub public_requirement_identity: TerminalIdentityIndex,
    pub realization_identity: TerminalIdentityIndex,
    pub source_callable_identity: TerminalIdentityIndex,
    pub callable: crate::TargetMachineCallable,
    pub application_commitment: Option<[u8; 32]>,
    pub method_arguments: Vec<crate::ClosedReachArgument>,
}

/// One declared lifetime, without depending on its source spelling or the
/// body that implements it. Grouping avoids copying the same input union
/// once for every result field. An empty input set is caller-chosen and
/// supplies no backing or retention authority by itself.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct DeclaredResultLifetime<P = crate::StructuralPathSegment> {
    pub inputs: Vec<crate::BoundaryLifetimeDependency<P>>,
    pub results: Vec<Vec<P>>,
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ClosedConformanceApplicationCommitment([u8; 32]);

impl ClosedConformanceApplicationCommitment {
    pub const fn from_digest(digest: [u8; 32]) -> Self {
        Self(digest)
    }

    pub const fn as_bytes(self) -> [u8; 32] {
        self.0
    }

    pub fn is_zero(self) -> bool {
        self.0 == [0; 32]
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ClosedConformanceParameterKind {
    Lifetime,
    Type,
    Const,
    Machine,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ClosedConformanceParameterBinding {
    pub parameter: std::sync::Arc<str>,
    pub kind: ClosedConformanceParameterKind,
    pub argument: std::sync::Arc<str>,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ClosedConformanceRow {
    pub requirement_declaration: crate::NominalDeclarationIdentity,
    pub declaring_trait_identity: TerminalIdentityIndex,
    pub public_requirement_identity: TerminalIdentityIndex,
    pub family_tuple: Vec<crate::TerminalIdentityIndex>,
    pub requirement_identity: TerminalIdentityIndex,
    pub realization_identity: TerminalIdentityIndex,
    pub realization_callable_identity: Option<TerminalIdentityIndex>,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ClosedConformanceRealizationCallable {
    pub source_callable_identity: TerminalIdentityIndex,
    pub callable: crate::TargetMachineCallable,
    pub result: ClosedConformanceCallableResult,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ClosedConformanceCallableResult {
    Unit,
    Scalar(semantic_vocabulary::ScalarType),
    Structural(semantic_vocabulary::StructuralTypeId),
}

// @Volatile: Both `closed_conformance_application_report_fingerprint` (FNV-1a) and
// `closed_conformance_application_commitment` (BLAKE3 v8) stream through this encoder.
// We resolve every `TerminalIdentityIndex` to its text rather than hashing raw table
// indices so commitments stay invariant across modules with different interning orders.
// Any field-order or tag change here alters persisted digests and requires bumping the
// domain tag in `closed_conformance_application_commitment`.
fn write_closed_conformance_application_bytes(
    identities: &TerminalIdentityTable,
    application: &ClosedConformanceApplication,
    sink: &mut impl FnMut(&[u8]),
) {
    fn push(sink: &mut impl FnMut(&[u8]), value: &str) {
        sink(&(value.len() as u64).to_le_bytes());
        sink(value.as_bytes());
    }

    macro_rules! identity {
        ($identity:expr) => {
            push(sink, identities.text($identity).unwrap_or_default())
        };
    }
    identity!(application.declaration_identity);
    identity!(application.trait_identity);
    sink(&(application.trait_lifetime_arguments.len() as u64).to_le_bytes());
    for argument in &application.trait_lifetime_arguments {
        push(sink, argument);
    }
    sink(&(application.telescope.len() as u64).to_le_bytes());
    for binding in &application.telescope {
        push(sink, &binding.parameter);
        let kind = match binding.kind {
            ClosedConformanceParameterKind::Lifetime => 1,
            ClosedConformanceParameterKind::Type => 2,
            ClosedConformanceParameterKind::Const => 3,
            ClosedConformanceParameterKind::Machine => 4,
        };
        sink(&[kind]);
        push(sink, &binding.argument);
    }
    sink(&(application.trait_arguments.len() as u64).to_le_bytes());
    for argument in &application.trait_arguments {
        push(sink, argument);
    }
    sink(&(application.realization_callables.len() as u64).to_le_bytes());
    for callable in &application.realization_callables {
        identity!(callable.source_callable_identity);
        write_callable_bytes(callable.callable, sink);
        write_callable_result_bytes(callable.result, sink);
    }
    write_schema_application_bytes(identities, application, sink);
    sink(&(application.rows.len() as u64).to_le_bytes());
    for row in &application.rows {
        identity!(row.requirement_declaration.identity());
        identity!(row.declaring_trait_identity);
        identity!(row.public_requirement_identity);
        sink(&(row.family_tuple.len() as u64).to_le_bytes());
        for identity in &row.family_tuple {
            push(sink, identities.text(*identity).unwrap_or_default());
        }
        identity!(row.requirement_identity);
        identity!(row.realization_identity);
        sink(&[u8::from(row.realization_callable_identity.is_some())]);
        if let Some(identity) = &row.realization_callable_identity {
            push(sink, identities.text(*identity).unwrap_or_default());
        }
    }
}

pub fn closed_conformance_application_report_fingerprint(
    identities: &TerminalIdentityTable,
    application: &ClosedConformanceApplication,
) -> u64 {
    let mut hash = wire::fnv1a::Fnv1a::new();
    write_closed_conformance_application_bytes(identities, application, &mut |chunk| {
        hash.bytes(chunk);
    });
    hash.finish()
}

fn write_callable_result_bytes(
    result: ClosedConformanceCallableResult,
    sink: &mut impl FnMut(&[u8]),
) {
    use semantic_vocabulary::{IeeeFloatFormat, IntegerCarrier, IntegerSign, ScalarType};
    match result {
        ClosedConformanceCallableResult::Unit => sink(&[1]),
        ClosedConformanceCallableResult::Structural(identity) => {
            let mut bytes = [0u8; 9];
            bytes[0] = 3;
            bytes[1..9].copy_from_slice(&identity.get().to_le_bytes());
            sink(&bytes);
        }
        ClosedConformanceCallableResult::Scalar(ScalarType::BooleanBits(
            semantic_vocabulary::BooleanWidth::BYTE,
        )) => sink(&[2, 1]),
        ClosedConformanceCallableResult::Scalar(ScalarType::BooleanBits(width)) => {
            let [low, high] = width.bits().to_le_bytes();
            sink(&[2, 5, low, high]);
        }
        ClosedConformanceCallableResult::Scalar(ScalarType::Callable(contract)) => {
            let mut bytes = [0u8; 10];
            bytes[0] = 2;
            bytes[1] = 4;
            bytes[2..10].copy_from_slice(&contract.get().to_le_bytes());
            sink(&bytes);
        }
        ClosedConformanceCallableResult::Scalar(ScalarType::Integer(integer)) => {
            let tag = match (integer.carrier(), integer.sign()) {
                (IntegerCarrier::Fixed, IntegerSign::Signed) => 1,
                (IntegerCarrier::Fixed, IntegerSign::Unsigned) => 2,
                (IntegerCarrier::Address, IntegerSign::Unsigned) => 3,
                (IntegerCarrier::Unbounded, IntegerSign::Signed) => 4,
                (IntegerCarrier::Unbounded, IntegerSign::Unsigned) => 5,
                (IntegerCarrier::Address, IntegerSign::Signed) => {
                    unreachable!("address carriers are unsigned")
                }
            };
            sink(&[2, 2, tag]);
            integer.write_width_identity(|width| sink(width));
        }
        ClosedConformanceCallableResult::Scalar(ScalarType::IeeeFloat(format)) => {
            let tag = match format {
                IeeeFloatFormat::Binary32 => 1,
                IeeeFloatFormat::Binary64 => 2,
            };
            sink(&[2, 3, tag]);
        }
    }
}

fn write_callable_bytes(callable: crate::TargetMachineCallable, sink: &mut impl FnMut(&[u8])) {
    let (tag, identity) = match callable {
        crate::TargetMachineCallable::Machine(machine) => (1, machine.get()),
        crate::TargetMachineCallable::Boundary(boundary) => (2, boundary.get()),
    };
    let mut bytes = [0u8; 9];
    bytes[0] = tag;
    bytes[1..9].copy_from_slice(&identity.to_le_bytes());
    sink(&bytes);
}

fn write_schema_application_bytes(
    identities: &TerminalIdentityTable,
    application: &ClosedConformanceApplication,
    sink: &mut impl FnMut(&[u8]),
) {
    fn text(
        sink: &mut impl FnMut(&[u8]),
        identities: &TerminalIdentityTable,
        identity: TerminalIdentityIndex,
    ) {
        let value = identities.text(identity).unwrap_or_default().as_bytes();
        sink(&(value.len() as u64).to_le_bytes());
        sink(value);
    }
    sink(&(application.schemas.len() as u64).to_le_bytes());
    for schema in &application.schemas {
        for identity in [
            schema.requirement_declaration.identity(),
            schema.declaring_trait_identity,
            schema.public_requirement_identity,
            schema.requirement_identity,
            schema.realization_identity,
        ] {
            text(sink, identities, identity);
        }
        let kind = match schema.kind {
            ClosedConformanceSchemaKind::Nongeneric => 1,
            ClosedConformanceSchemaKind::Finite => 2,
            ClosedConformanceSchemaKind::Open => 3,
        };
        sink(&[kind]);
        sink(&(schema.definition.len() as u64).to_le_bytes());
        sink(&schema.definition);
        sink(&schema.lifetime_parameter_count.to_le_bytes());
        sink(&(schema.parameter_kinds.len() as u64).to_le_bytes());
        sink(&schema.parameter_kinds);
        sink(&[u8::from(schema.finite_tuples.is_some())]);
        if let Some(tuples) = &schema.finite_tuples {
            sink(&(tuples.len() as u64).to_le_bytes());
            for tuple in tuples {
                sink(&(tuple.len() as u64).to_le_bytes());
                for member in tuple {
                    text(sink, identities, *member);
                }
            }
        }
    }
    sink(&(application.static_applications.len() as u64).to_le_bytes());
    for applied in &application.static_applications {
        for identity in [
            applied.public_requirement_identity,
            applied.realization_identity,
            applied.source_callable_identity,
        ] {
            text(sink, identities, identity);
        }
        write_callable_bytes(applied.callable, sink);
        sink(&[u8::from(applied.application_commitment.is_some())]);
        if let Some(commitment) = applied.application_commitment {
            sink(&commitment);
        }
        sink(&(applied.method_arguments.len() as u64).to_le_bytes());
        for argument in &applied.method_arguments {
            match argument {
                crate::ClosedReachArgument::Type(identity) => {
                    sink(&[1]);
                    text(sink, identities, *identity);
                }
                crate::ClosedReachArgument::Const(identity) => {
                    sink(&[2]);
                    text(sink, identities, *identity);
                }
                crate::ClosedReachArgument::Proposition(identity) => {
                    sink(&[3]);
                    text(sink, identities, *identity);
                }
                crate::ClosedReachArgument::Machine {
                    identity,
                    contract_commitment,
                } => {
                    sink(&[4]);
                    text(sink, identities, *identity);
                    sink(contract_commitment);
                }
                crate::ClosedReachArgument::Conformance { identity, value } => {
                    sink(&[5]);
                    text(sink, identities, *identity);
                    text(sink, identities, *value);
                }
            }
        }
    }
}

pub fn closed_conformance_application_commitment(
    identities: &TerminalIdentityTable,
    application: &ClosedConformanceApplication,
) -> ClosedConformanceApplicationCommitment {
    let mut digest = crate::digest_encoder::DomainDigestEncoder::new(
        b"omega.psi.terminal.closed-conformance-application.v8\0",
    );
    write_closed_conformance_application_bytes(identities, application, &mut |chunk| {
        digest.raw(chunk);
    });
    ClosedConformanceApplicationCommitment::from_digest(digest.finish())
}

#[cfg(test)]
mod tests {
    use super::{
        ClosedConformanceApplication, ClosedConformanceRow,
        closed_conformance_application_commitment,
        closed_conformance_application_report_fingerprint,
    };

    fn application(
        identities: &mut crate::TerminalIdentityTableBuilder,
        family_tuple: Vec<crate::TerminalIdentityIndex>,
    ) -> ClosedConformanceApplication {
        ClosedConformanceApplication {
            owner: semantic_vocabulary::MachineId::new(1).unwrap(),
            declaration_identity: identities.intern("package::CarrierScanner"),
            telescope: Vec::new(),
            trait_identity: identities.intern("package::Scanner"),
            trait_lifetime_arguments: Vec::new(),
            trait_arguments: vec!["package::Carrier".into()],
            realization_callables: Vec::new(),
            schemas: Vec::new(),
            static_applications: Vec::new(),
            rows: vec![ClosedConformanceRow {
                requirement_declaration: crate::NominalDeclarationIdentity::new(
                    identities.intern("package::Scanner::scan"),
                ),
                declaring_trait_identity: identities.intern("package::Scanner"),
                public_requirement_identity: identities.intern("package::Scanner::scan()"),
                family_tuple,
                requirement_identity: identities.intern("package::Scanner::scan"),
                realization_identity: identities.intern("package::Carrier::scan"),
                realization_callable_identity: None,
            }],
            report_fingerprint: 0,
            commitment: Default::default(),
        }
    }

    fn width_lanes_tuple(
        identities: &mut crate::TerminalIdentityTableBuilder,
    ) -> Vec<crate::TerminalIdentityIndex> {
        vec![
            identities.intern(
                &application_identity::const_value::FiniteScalarValue::Integer(16)
                    .canonical_identity(),
            ),
            identities.intern(
                &application_identity::const_value::FiniteScalarValue::Integer(4)
                    .canonical_identity(),
            ),
        ]
    }

    #[test]
    fn family_tuple_enters_row_commitment_and_report_fingerprint() {
        let mut builder = crate::TerminalIdentityTableBuilder::default();
        let nongeneric = application(&mut builder, Vec::new());
        let tuple = width_lanes_tuple(&mut builder);
        let width_lanes = application(&mut builder, tuple);
        let mut reversed = width_lanes_tuple(&mut builder);
        reversed.reverse();
        let lanes_width = application(&mut builder, reversed);
        let identities = builder.snapshot();

        let commitments = [
            closed_conformance_application_commitment(&identities, &nongeneric),
            closed_conformance_application_commitment(&identities, &width_lanes),
            closed_conformance_application_commitment(&identities, &lanes_width),
        ];
        let fingerprints = [
            closed_conformance_application_report_fingerprint(&identities, &nongeneric),
            closed_conformance_application_report_fingerprint(&identities, &width_lanes),
            closed_conformance_application_report_fingerprint(&identities, &lanes_width),
        ];
        assert!(commitments.iter().all(|commitment| !commitment.is_zero()));
        assert_ne!(commitments[0], commitments[1]);
        assert_ne!(commitments[1], commitments[2]);
        assert_ne!(commitments[0], commitments[2]);
        assert_ne!(fingerprints[0], fingerprints[1]);
        assert_ne!(fingerprints[1], fingerprints[2]);
        assert_ne!(fingerprints[0], fingerprints[2]);
        assert_eq!(
            closed_conformance_application_commitment(&identities, &{
                let tuple = width_lanes_tuple(&mut builder);
                application(&mut builder, tuple)
            }),
            commitments[1]
        );
    }
}
