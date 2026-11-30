/*
The type family of the reader: which typed-tree type is a scalar, by the
`builtin_type_atom` route, which is a record, by its data declaration
(`places`), and the type and value an integer literal lands on.
*/

mod domains;
mod literals;
mod type_truth;
mod value_types;

pub(in crate::read) use literals::AnonymousLanding;

use crate::read::refuse_at;
use crate::source_state::expression::ExpressionHandle;
use numerics::integer_carrier::FixedInteger;
use semantic_vocabulary::{IntegerType, MachineId, ScalarType};
use symbols::BuiltinTypeAtom;
use terminal_check_tables::Checked;

/// What a static type proposition says (`Program::type_truth`): decided,
/// or left open by the premises of a rigid type parameter.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(in crate::read) enum TypeTruth {
    Known(bool),
    Open,
}

/// One operator the static evaluator decided in this source scope. Callee
/// contract expressions never acquire the caller's occurrence ownership.
pub(in crate::read) struct StaticOperatorRead {
    pub(super) expression: ExpressionHandle,
    pub(super) type_equation: bool,
}

impl StaticOperatorRead {
    pub(in crate::read) fn expression(&self) -> ExpressionHandle {
        self.expression
    }

    pub(in crate::read) fn is_type_equation(&self) -> bool {
        self.type_equation
    }
}

/// The refusal of a value its rigid type parameter's premises leave open:
/// the body would need to be read once per carrier family, which no reading
/// does yet.
pub(in crate::read) const OPEN_CARRIER_FAMILY: &str =
    "integer carrier family that the generic body's requirements leave open";

/// Where a static type proposition is read (`Program::type_truth`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(in crate::read) enum Reading {
    /// A condition the body evaluates. A call there runs, so its contract
    /// never stands in for it.
    Value,
    /// A contract clause, which runs nothing: a call there is the value its
    /// callee's contract states (`contract_value`).
    Clause,
    /// That stated value itself, where a Boolean literal is its answer.
    Stated,
}
use crate::Unserved;

/// The checker's integer for a source carrier. Widths exceeding the bounded
/// realization limit reject as a resource refusal rather than truncating or
/// claiming the feature is unfinished.
fn integer(carrier: FixedInteger, machine: MachineId) -> Checked<ScalarType> {
    if let Some(integer) = IntegerType::from_fixed(carrier) {
        return Ok(ScalarType::Integer(integer));
    }
    Err(crate::reject(
        machine,
        crate::SourceOrigin::of(source_text::SourceSpan::default()),
        format!(
            "fixed-width integer `{carrier}` exceeds the compiler resource limit of {} bits",
            semantic_vocabulary::MAXIMUM_FIXED_INTEGER_WIDTH
        ),
    ))
}

/// The scalar type of a builtin atom, by its compiler-installed slot.
pub(in crate::read) fn atom_type(atom: BuiltinTypeAtom, machine: MachineId) -> Checked<ScalarType> {
    let Some(primitive) = symbols::PrimitiveType::from_builtin_atom(atom) else {
        let kind = match atom {
            BuiltinTypeAtom::Slice => "slice",
            BuiltinTypeAtom::SyscallResult => "syscall result",
            BuiltinTypeAtom::Terminal => "terminal",
            BuiltinTypeAtom::UInt | BuiltinTypeAtom::Int => "anonymous integer",
            atom if atom.is_atomic() => "atomic",
            _ => "non-scalar builtin",
        };
        return Err(refuse_at(machine, Unserved::Type(kind)));
    };
    match primitive {
        symbols::PrimitiveType::Bool => Ok(ScalarType::Boolean),
        symbols::PrimitiveType::Integer(carrier) => integer(carrier, machine),
        symbols::PrimitiveType::UnboundedInteger(sign) => {
            Ok(ScalarType::Integer(IntegerType::unbounded(sign)))
        }
        // Address data has a scalar representation, but grants no storage or
        // access authority. Its operations retain their separate admission.
        symbols::PrimitiveType::Addr => Ok(ScalarType::Integer(
            IntegerType::supported_address_representation(),
        )),
        symbols::PrimitiveType::F32 => Ok(ScalarType::IeeeFloat(
            semantic_vocabulary::IeeeFloatFormat::Binary32,
        )),
        symbols::PrimitiveType::F64 => Ok(ScalarType::IeeeFloat(
            semantic_vocabulary::IeeeFloatFormat::Binary64,
        )),
        symbols::PrimitiveType::Selector => Err(refuse_at(machine, Unserved::Type("selector"))),
    }
}

/// A scalar's storage keeps its own builtin identity when a loan presents
/// different bits. Use the inverse of `atom_type`, including floats and
/// addresses, rather than borrowing the destination's identity.
pub(in crate::read) fn scalar_atom(
    scalar: ScalarType,
    machine: MachineId,
) -> Checked<BuiltinTypeAtom> {
    Ok(match scalar {
        ScalarType::Callable(_) => {
            return Err(refuse_at(
                machine,
                Unserved::Type("callable lender has no builtin scalar storage identity"),
            ));
        }
        ScalarType::Boolean => BuiltinTypeAtom::Bool,
        ScalarType::Integer(integer) if integer.is_address() => BuiltinTypeAtom::Address,
        ScalarType::Integer(integer) if integer.width().is_none() => {
            BuiltinTypeAtom::UnboundedInteger(integer.sign())
        }
        ScalarType::Integer(integer) => {
            let bits = integer.bits().ok_or_else(|| {
                refuse_at(
                    machine,
                    Unserved::Type("scalar lender has an unresolved integer width"),
                )
            })?;
            BuiltinTypeAtom::Integer(
                FixedInteger::new(integer.sign(), u64::from(bits)).ok_or_else(|| {
                    refuse_at(
                        machine,
                        Unserved::Type("scalar lender has no fixed integer carrier"),
                    )
                })?,
            )
        }
        ScalarType::IeeeFloat(semantic_vocabulary::IeeeFloatFormat::Binary32) => {
            BuiltinTypeAtom::F32
        }
        ScalarType::IeeeFloat(semantic_vocabulary::IeeeFloatFormat::Binary64) => {
            BuiltinTypeAtom::F64
        }
    })
}

/// The integer type a literal landed on, through the same width table.
pub(in crate::read) fn landed_type(
    landed: numeric_literals::LandedIntegerType,
    machine: MachineId,
) -> Checked<ScalarType> {
    use numeric_literals::LandedIntegerType as Landed;
    match landed {
        Landed::Fixed(carrier) => integer(carrier, machine),
        Landed::Unbounded(sign) => Ok(ScalarType::Integer(IntegerType::unbounded(sign))),
        Landed::Addr => atom_type(BuiltinTypeAtom::Address, machine),
    }
}

/// A qualification or retained membership fact needs the nominal theory.
/// A predicate-only test evaluates its clauses on the operand.
pub(in crate::read) enum DomainUse {
    Retained,
    Predicate,
}

impl DomainUse {
    pub(in crate::read) fn test(retain_membership: bool) -> Self {
        if retain_membership {
            Self::Retained
        } else {
            Self::Predicate
        }
    }
}

#[derive(Clone, Copy)]
pub(super) enum DomainSpelling {
    CompleteType,
    CastCoordinate,
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::IntegerSign;

    #[test]
    fn served_scalar_atoms_keep_their_storage_identity() {
        let machine = MachineId::new(1).unwrap();
        for atom in BuiltinTypeAtom::ALL {
            if symbols::PrimitiveType::from_builtin_atom(atom).is_none() {
                continue;
            }
            let scalar = atom_type(atom, machine).unwrap();
            assert_eq!(scalar_atom(scalar, machine).unwrap(), atom);
        }
        // Dynamically installed widths must retain their sign and width too,
        // rather than becoming one of the fixed root-slot integer atoms.
        for bits in [1, 7, 31, 65, 127] {
            for sign in [IntegerSign::Signed, IntegerSign::Unsigned] {
                let atom = BuiltinTypeAtom::Integer(FixedInteger::new(sign, bits).unwrap());
                let scalar = atom_type(atom, machine).unwrap();
                assert_eq!(scalar_atom(scalar, machine).unwrap(), atom);
            }
        }
    }
}
