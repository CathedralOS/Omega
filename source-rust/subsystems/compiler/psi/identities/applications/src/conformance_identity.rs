use ::wire::digest_encoder::DomainDigestEncoder;
use wire::fnv1a::Fnv1a;

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct ConformanceIdentityDescription<'identity> {
    pub declaration: &'identity str,
    pub trait_name: &'identity str,
    pub lifetime_arguments: &'identity [String],
    pub type_arguments: &'identity [String],
    pub trait_lifetime_arguments: &'identity [String],
    pub trait_arguments: &'identity [String],
    pub const_arguments: Vec<ConformanceConstIdentity<'identity>>,
    pub machine_arguments: Vec<String>,
    pub machine_operands: Vec<MachineOperandIdentity>,
    pub rows: Vec<ConformanceRowIdentity<'identity>>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ConformanceConstIdentity<'identity> {
    Evaluated {
        parameter_carrier: String,
        declared_carrier: String,
        value_type: &'identity str,
        value_encoding: &'identity str,
    },
    CallerBinder {
        parameter_carrier: String,
        binder_carrier: String,
        binder_identity: String,
    },
    CallerExpression {
        parameter_carrier: String,
        expression_identity: String,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MachineOperandIdentity {
    pub selection: MachineOperandSelectionIdentity,
    pub application: Option<MachineOperandApplicationIdentity>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MachineOperandSelectionIdentity {
    Machine(String),
    Const(String),
    Type(String),
    Conformance(String),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MachineOperandApplicationIdentity {
    pub lifetime_arguments: Vec<String>,
    pub arguments: Vec<MachineOperandIdentity>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ConformanceRowIdentity<'identity> {
    pub declaring_trait: &'identity str,
    pub requirement: &'identity str,
    pub realization: &'identity str,
    pub requirement_signature: Option<Vec<u8>>,
}

impl ConformanceIdentityDescription<'_> {
    pub fn encoded_bytes(&self) -> Vec<u8> {
        let mut bytes = Vec::new();
        for singleton in [self.declaration, self.trait_name] {
            bytes.extend(1u64.to_le_bytes());
            append_text(&mut bytes, singleton);
            bytes.push(0xff);
        }
        for lane in [
            self.lifetime_arguments,
            self.type_arguments,
            self.trait_lifetime_arguments,
            self.trait_arguments,
        ] {
            bytes.extend((lane.len() as u64).to_le_bytes());
            for item in lane {
                append_text(&mut bytes, item);
            }
            bytes.push(0xff);
        }
        bytes.extend((self.const_arguments.len() as u64).to_le_bytes());
        for argument in &self.const_arguments {
            match argument {
                ConformanceConstIdentity::Evaluated {
                    parameter_carrier,
                    declared_carrier,
                    value_type,
                    value_encoding,
                } => {
                    bytes.push(0);
                    for identity in [
                        parameter_carrier.as_str(),
                        declared_carrier.as_str(),
                        value_type,
                        value_encoding,
                    ] {
                        append_text(&mut bytes, identity);
                    }
                }
                ConformanceConstIdentity::CallerBinder {
                    parameter_carrier,
                    binder_carrier,
                    binder_identity,
                } => {
                    bytes.push(1);
                    for identity in [parameter_carrier, binder_carrier, binder_identity] {
                        append_text(&mut bytes, identity);
                    }
                }
                ConformanceConstIdentity::CallerExpression {
                    parameter_carrier,
                    expression_identity,
                } => {
                    bytes.push(2);
                    append_text(&mut bytes, parameter_carrier);
                    append_text(&mut bytes, expression_identity);
                }
            }
            bytes.push(0xfd);
        }
        for machine in &self.machine_arguments {
            append_text(&mut bytes, machine);
        }
        bytes.extend((self.machine_operands.len() as u64).to_le_bytes());
        for operand in &self.machine_operands {
            operand.encode(&mut bytes);
        }
        for row in &self.rows {
            for identity in [row.declaring_trait, row.requirement, row.realization] {
                append_text(&mut bytes, identity);
            }
            match &row.requirement_signature {
                Some(signature) => {
                    bytes.push(1);
                    bytes.extend((signature.len() as u64).to_le_bytes());
                    bytes.extend(signature);
                }
                None => bytes.push(0),
            }
            bytes.push(0xfe);
        }
        bytes
    }

    pub fn fingerprint_and_commitment(&self) -> (u64, [u8; 32]) {
        let bytes = self.encoded_bytes();
        source_identity_commitments(&bytes)
    }
}

/// A generated body's source publisher and receiver calculate its identity
/// from the same complete arguments. Value arguments retain the checked
/// binder's carrier as well as their canonical static value.
pub struct MachineApplicationCommitment(DomainDigestEncoder);

impl MachineApplicationCommitment {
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

    pub fn conformance_argument(&mut self, identity: &str) -> Result<(), &'static str> {
        use std::hash::Hash;
        if identity.is_empty() {
            return Err("machine application has an empty implementation identity");
        }
        ("implementation", identity).hash(self);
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
            MachineOperandSelectionIdentity::Type(identity) if !identity.is_empty() => {
                commitment.type_argument(identity)?;
            }
            MachineOperandSelectionIdentity::Const(identity) if !identity.is_empty() => {
                ("value", identity.as_str()).hash(&mut commitment);
            }
            MachineOperandSelectionIdentity::Machine(identity) => {
                commitment.machine_argument(identity)?
            }
            MachineOperandSelectionIdentity::Conformance(identity) if !identity.is_empty() => {
                ("conformance", identity.as_str()).hash(&mut commitment);
            }
            _ => {
                return Err(
                    "applied requirement needs complete type, value, machine or conformance argument identity",
                );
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
    fn encode(&self, bytes: &mut Vec<u8>) {
        let (tag, identity) = match &self.selection {
            MachineOperandSelectionIdentity::Const(identity) => (1, identity),
            MachineOperandSelectionIdentity::Type(identity) => (2, identity),
            MachineOperandSelectionIdentity::Conformance(identity) => (3, identity),
            MachineOperandSelectionIdentity::Machine(identity) => (4, identity),
        };
        bytes.push(tag);
        append_text(bytes, identity);
        match &self.application {
            Some(application) => {
                bytes.push(1);
                bytes.extend((application.lifetime_arguments.len() as u64).to_le_bytes());
                for lifetime in &application.lifetime_arguments {
                    append_text(bytes, lifetime);
                }
                bytes.extend((application.arguments.len() as u64).to_le_bytes());
                for argument in &application.arguments {
                    argument.encode(bytes);
                }
            }
            None => bytes.push(0),
        }
    }
}

fn append_text(bytes: &mut Vec<u8>, text: &str) {
    bytes.extend((text.len() as u64).to_le_bytes());
    bytes.extend(text.as_bytes());
}

#[cfg(test)]
mod tests;
