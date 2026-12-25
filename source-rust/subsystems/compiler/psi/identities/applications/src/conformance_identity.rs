// Encodes closed conformance applications in the Source-v4 byte framing and
// computes FNV-1a report fingerprints and domain-separated commitments for
// conformances, machine applications, and applied requirements.
use std::sync::Arc;
use ::wire::digest_encoder::DomainDigestEncoder;
use wire::fnv1a::Fnv1a;

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct ConformanceIdentityDescription<'identity> {
    pub declaration: &'identity str,
    pub trait_name: &'identity str,
    pub lifetime_arguments: &'identity [&'identity str],
    pub type_arguments: &'identity [&'identity str],
    pub trait_lifetime_arguments: &'identity [&'identity str],
    pub trait_arguments: &'identity [&'identity str],
    pub const_arguments: Vec<ConformanceConstIdentity<'identity>>,
    pub machine_arguments: Vec<Arc<str>>,
    pub machine_operands: Vec<MachineOperandIdentity>,
    pub rows: Vec<ConformanceRowIdentity<'identity>>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ConformanceConstIdentity<'identity> {
    Evaluated {
        parameter_carrier: Arc<str>,
        declared_carrier: Arc<str>,
        value_type: &'identity str,
        value_encoding: &'identity str,
    },
    CallerBinder {
        parameter_carrier: Arc<str>,
        binder_carrier: Arc<str>,
        binder_identity: Arc<str>,
    },
    CallerExpression {
        parameter_carrier: Arc<str>,
        expression_identity: Arc<str>,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MachineOperandIdentity {
    pub selection: MachineOperandSelectionIdentity,
    pub application: Option<MachineOperandApplicationIdentity>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MachineOperandSelectionIdentity {
    Machine(Arc<str>),
    Const(Arc<str>),
    Type(Arc<str>),
    Conformance(Arc<str>),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MachineOperandApplicationIdentity {
    pub lifetime_arguments: Vec<Arc<str>>,
    pub arguments: Vec<MachineOperandIdentity>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ConformanceRowIdentity<'identity> {
    pub declaring_trait: &'identity str,
    pub requirement: &'identity str,
    pub realization: &'identity str,
    pub requirement_signature: Option<Vec<u8>>,
}

trait ConformanceByteSink {
    fn push_byte(&mut self, byte: u8);
    fn push_bytes(&mut self, bytes: &[u8]);
}

impl ConformanceByteSink for Vec<u8> {
    #[inline]
    fn push_byte(&mut self, byte: u8) {
        self.push(byte);
    }

    #[inline]
    fn push_bytes(&mut self, bytes: &[u8]) {
        self.extend_from_slice(bytes);
    }
}

#[cfg(test)]
struct StreamingCommitments {
    report: Fnv1a,
    commitment: DomainDigestEncoder,
}

#[cfg(test)]
impl ConformanceByteSink for StreamingCommitments {
    #[inline]
    fn push_byte(&mut self, byte: u8) {
        self.report.byte(byte);
        self.commitment.raw(&[byte]);
    }

    #[inline]
    fn push_bytes(&mut self, bytes: &[u8]) {
        self.report.bytes(bytes);
        self.commitment.raw(bytes);
    }
}

impl ConformanceIdentityDescription<'_> {
    pub fn encoded_bytes(&self) -> Vec<u8> {
        let mut bytes = Vec::with_capacity(self.encoded_len());
        self.encode_into(&mut bytes);
        bytes
    }

    // Keep `encoded_len` byte-for-byte in sync with `encode_into` so
    // `encoded_bytes` allocates the exact buffer size in one shot.
    fn encoded_len(&self) -> usize {
        let mut total = 0usize;
        for singleton in [self.declaration, self.trait_name] {
            total += 8 + framed_text_len(singleton) + 1;
        }
        for lane in [
            self.lifetime_arguments,
            self.type_arguments,
            self.trait_lifetime_arguments,
            self.trait_arguments,
        ] {
            total += 8 + 1;
            for item in lane {
                total += framed_text_len(item);
            }
        }
        total += 8;
        for argument in &self.const_arguments {
            total += 1 + 1;
            match argument {
                ConformanceConstIdentity::Evaluated {
                    parameter_carrier,
                    declared_carrier,
                    value_type,
                    value_encoding,
                } => {
                    total += framed_text_len(parameter_carrier)
                        + framed_text_len(declared_carrier)
                        + framed_text_len(value_type)
                        + framed_text_len(value_encoding);
                }
                ConformanceConstIdentity::CallerBinder {
                    parameter_carrier,
                    binder_carrier,
                    binder_identity,
                } => {
                    total += framed_text_len(parameter_carrier)
                        + framed_text_len(binder_carrier)
                        + framed_text_len(binder_identity);
                }
                ConformanceConstIdentity::CallerExpression {
                    parameter_carrier,
                    expression_identity,
                } => {
                    total +=
                        framed_text_len(parameter_carrier) + framed_text_len(expression_identity);
                }
            }
        }
        for machine in &self.machine_arguments {
            total += framed_text_len(machine);
        }
        total += 8;
        for operand in &self.machine_operands {
            total += operand.encoded_len();
        }
        for row in &self.rows {
            total += framed_text_len(row.declaring_trait)
                + framed_text_len(row.requirement)
                + framed_text_len(row.realization)
                + 1
                + 1;
            if let Some(signature) = &row.requirement_signature {
                total += 8 + signature.len();
            }
        }
        total
    }

    // @Volatile: Source-v4 wire framing (`0xff`/`0xfd`/`0xfe` sentinels and
    // section order) must match `source_identity_commitments` and the snapshot
    // tests in `conformance_identity/tests.rs`.
    fn encode_into(&self, sink: &mut impl ConformanceByteSink) {
        for singleton in [self.declaration, self.trait_name] {
            sink.push_bytes(&1u64.to_le_bytes());
            append_text(sink, singleton);
            sink.push_byte(0xff);
        }
        for lane in [
            self.lifetime_arguments,
            self.type_arguments,
            self.trait_lifetime_arguments,
            self.trait_arguments,
        ] {
            sink.push_bytes(&(lane.len() as u64).to_le_bytes());
            for item in lane {
                append_text(sink, item);
            }
            sink.push_byte(0xff);
        }
        sink.push_bytes(&(self.const_arguments.len() as u64).to_le_bytes());
        for argument in &self.const_arguments {
            match argument {
                ConformanceConstIdentity::Evaluated {
                    parameter_carrier,
                    declared_carrier,
                    value_type,
                    value_encoding,
                } => {
                    sink.push_byte(0);
                    for identity in [
                        parameter_carrier.as_ref(),
                        declared_carrier.as_ref(),
                        value_type,
                        value_encoding,
                    ] {
                        append_text(sink, identity);
                    }
                }
                ConformanceConstIdentity::CallerBinder {
                    parameter_carrier,
                    binder_carrier,
                    binder_identity,
                } => {
                    sink.push_byte(1);
                    for identity in [parameter_carrier, binder_carrier, binder_identity] {
                        append_text(sink, identity);
                    }
                }
                ConformanceConstIdentity::CallerExpression {
                    parameter_carrier,
                    expression_identity,
                } => {
                    sink.push_byte(2);
                    append_text(sink, parameter_carrier);
                    append_text(sink, expression_identity);
                }
            }
            sink.push_byte(0xfd);
        }
        for machine in &self.machine_arguments {
            append_text(sink, machine);
        }
        sink.push_bytes(&(self.machine_operands.len() as u64).to_le_bytes());
        for operand in &self.machine_operands {
            operand.encode_into(sink);
        }
        for row in &self.rows {
            for identity in [row.declaring_trait, row.requirement, row.realization] {
                append_text(sink, identity);
            }
            match &row.requirement_signature {
                Some(signature) => {
                    sink.push_byte(1);
                    sink.push_bytes(&(signature.len() as u64).to_le_bytes());
                    sink.push_bytes(signature);
                }
                None => sink.push_byte(0),
            }
            sink.push_byte(0xfe);
        }
    }

    #[cfg(test)]
    pub fn fingerprint_and_commitment(&self) -> (u64, [u8; 32]) {
        let mut sink = StreamingCommitments {
            report: Fnv1a::new(),
            commitment: DomainDigestEncoder::new(b"omega.psi.closed-conformance-application.v4\0"),
        };
        self.encode_into(&mut sink);
        (sink.report.finish(), sink.commitment.finish())
    }
}

/// A generated body's source publisher and receiver calculate its identity
/// from the same complete arguments. Value arguments retain the checked
/// binder's carrier as well as their canonical static value.
pub struct MachineApplicationCommitment(DomainDigestEncoder);

impl MachineApplicationCommitment {
    // @Volatile: domain tag `omega.lowered-machine-static-application.v1\0`
    // and argument hashing order must stay identical between source publisher
    // and artifact receiver.
    pub fn new(callable: &str) -> Result<Self, &'static str> {
        use std::hash::Hash;
        if callable.is_empty() {
            return Err("machine application has no exact template callable identity");
        }
        let mut commitment = Self(DomainDigestEncoder::new(
            b"omega.lowered-machine-static-application.v1\0",
        ));
        callable.hash(&mut commitment);
        Ok(commitment)
    }

    pub fn type_argument(&mut self, identity: &str) -> Result<(), &'static str> {
        use std::hash::Hash;
        if identity.is_empty() {
            return Err("machine application has an empty type argument");
        }
        identity.hash(self);
        Ok(())
    }

    pub fn const_argument(
        &mut self,
        value: &crate::const_value::CanonicalConstValue,
    ) -> Result<(), &'static str> {
        use std::hash::Hash;
        if !value.is_canonical_static_value() {
            return Err("machine application has no checked static carrier and value");
        }
        (
            "canonical-value.v2",
            value.type_name.as_str(),
            value.encoding.as_str(),
        )
            .hash(self);
        Ok(())
    }

    pub fn machine_argument(&mut self, identity: &str) -> Result<(), &'static str> {
        use std::hash::Hash;
        if identity.is_empty() {
            return Err("machine application has an empty callable argument identity");
        }
        ("machine", identity).hash(self);
        Ok(())
    }

    pub fn finish(self) -> [u8; 32] {
        self.0.finish()
    }
}

impl std::hash::Hasher for MachineApplicationCommitment {
    // Unused; callers finalize via `MachineApplicationCommitment::finish` to
    // obtain the 32-byte digest.
    fn finish(&self) -> u64 {
        0
    }
    fn write(&mut self, bytes: &[u8]) {
        self.0.raw(bytes);
    }
}

/// The source publisher and artifact receiver must identify the same
/// applied public member. Preserve the existing type/value hash sequence;
/// another operand category needs its complete contract before use here.
pub fn requirement_application_commitment(
    callable: &str,
    arguments: &[MachineOperandSelectionIdentity],
) -> Result<[u8; 32], &'static str> {
    use std::hash::Hash;
    let mut commitment = MachineApplicationCommitment::new(callable)?;
    for argument in arguments {
        match argument {
            MachineOperandSelectionIdentity::Type(identity) => {
                if identity.is_empty() {
                    return Err(
                        "applied requirement needs complete type, value, machine or conformance argument identity",
                    );
                }
                commitment.type_argument(identity)?;
            }
            MachineOperandSelectionIdentity::Const(identity) => {
                if identity.is_empty() {
                    return Err(
                        "applied requirement needs complete type, value, machine or conformance argument identity",
                    );
                }
                ("value", identity.as_ref()).hash(&mut commitment);
            }
            MachineOperandSelectionIdentity::Machine(identity) => {
                commitment.machine_argument(identity)?
            }
            MachineOperandSelectionIdentity::Conformance(identity) => {
                if identity.is_empty() {
                    return Err(
                        "applied requirement needs complete type, value, machine or conformance argument identity",
                    );
                }
                ("conformance", identity.as_ref()).hash(&mut commitment);
            }
        }
    }
    Ok(commitment.finish())
}

pub fn source_identity_commitments(bytes: &[u8]) -> (u64, [u8; 32]) {
    let mut report = Fnv1a::new();
    report.bytes(bytes);
    let mut commitment = DomainDigestEncoder::new(b"omega.psi.closed-conformance-application.v4\0");
    commitment.raw(bytes);
    (report.finish(), commitment.finish())
}

impl MachineOperandIdentity {
    // Keep `encoded_len` byte-for-byte in sync with `encode_into` so
    // `encoded_bytes` allocates the exact buffer size in one shot.
    fn encoded_len(&self) -> usize {
        let identity = match &self.selection {
            MachineOperandSelectionIdentity::Const(identity)
            | MachineOperandSelectionIdentity::Type(identity)
            | MachineOperandSelectionIdentity::Conformance(identity)
            | MachineOperandSelectionIdentity::Machine(identity) => identity,
        };
        let mut total = 1 + framed_text_len(identity) + 1;
        if let Some(application) = &self.application {
            total += 8 + 8;
            for lifetime in &application.lifetime_arguments {
                total += framed_text_len(lifetime);
            }
            for argument in &application.arguments {
                total += argument.encoded_len();
            }
        }
        total
    }

    fn encode_into(&self, sink: &mut impl ConformanceByteSink) {
        let (tag, identity) = match &self.selection {
            MachineOperandSelectionIdentity::Const(identity) => (1, identity),
            MachineOperandSelectionIdentity::Type(identity) => (2, identity),
            MachineOperandSelectionIdentity::Conformance(identity) => (3, identity),
            MachineOperandSelectionIdentity::Machine(identity) => (4, identity),
        };
        sink.push_byte(tag);
        append_text(sink, identity);
        match &self.application {
            Some(application) => {
                sink.push_byte(1);
                sink.push_bytes(&(application.lifetime_arguments.len() as u64).to_le_bytes());
                for lifetime in &application.lifetime_arguments {
                    append_text(sink, lifetime);
                }
                sink.push_bytes(&(application.arguments.len() as u64).to_le_bytes());
                for argument in &application.arguments {
                    argument.encode_into(sink);
                }
            }
            None => sink.push_byte(0),
        }
    }
}

#[inline]
fn framed_text_len(text: &str) -> usize {
    8 + text.len()
}

fn append_text(sink: &mut impl ConformanceByteSink, text: &str) {
    sink.push_bytes(&(text.len() as u64).to_le_bytes());
    sink.push_bytes(text.as_bytes());
}

#[cfg(test)]
mod tests;
