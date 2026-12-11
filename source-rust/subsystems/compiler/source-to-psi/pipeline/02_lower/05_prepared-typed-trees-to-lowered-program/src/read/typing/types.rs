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

/// Refuses a broken Stage 03/04 typed-tree handoff rather than reporting it as
/// an unimplemented language feature.
pub(super) fn foreign_at(
    machine: MachineId,
    detail: impl Into<String>,
) -> terminal_check_tables::Refusal {
    terminal_check_tables::Refusal {
        reason: terminal_check_tables::RefusalReason::ForeignIdentity,
        site: terminal_check_tables::RefusalSite::Machine(
            machine,
            terminal_check_tables::Construct::Machine,
        ),
        source_span: None,
        detail: detail.into(),
        obligation: None,
    }
}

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
    atom_type_with_address(
        atom,
        machine,
        IntegerType::supported_address_representation(),
    )
}

/// The scalar type of a builtin atom with an explicit `address` carrier width.
pub(in crate::read) fn atom_type_with_address(
    atom: BuiltinTypeAtom,
    machine: MachineId,
    address_type: IntegerType,
) -> Checked<ScalarType> {
    match atom {
        BuiltinTypeAtom::Bool => Ok(ScalarType::Boolean),
        BuiltinTypeAtom::Integer(carrier) => integer(carrier, machine),
        BuiltinTypeAtom::UnboundedInteger(sign) => {
            Ok(ScalarType::Integer(IntegerType::unbounded(sign)))
        }
        // Address data has a scalar representation, but grants no storage or
        // access authority. Its operations retain their separate admission.
        BuiltinTypeAtom::Address => Ok(ScalarType::Integer(address_type)),
        BuiltinTypeAtom::F32 => Ok(ScalarType::IeeeFloat(
            semantic_vocabulary::IeeeFloatFormat::Binary32,
        )),
        BuiltinTypeAtom::F64 => Ok(ScalarType::IeeeFloat(
            semantic_vocabulary::IeeeFloatFormat::Binary64,
        )),
        BuiltinTypeAtom::Slice => Err(crate::reject(
            machine,
            crate::SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
            "slice is not a scalar value type",
        )),
        BuiltinTypeAtom::SyscallResult | BuiltinTypeAtom::Terminal => Err(foreign_at(
            machine,
            "non-value builtin atom in scalar type position",
        )),
        BuiltinTypeAtom::UInt | BuiltinTypeAtom::Int => Err(foreign_at(
            machine,
            "unresolved anonymous integer atom in scalar type position",
        )),
        BuiltinTypeAtom::AtomicBool
        | BuiltinTypeAtom::AtomicI8
        | BuiltinTypeAtom::AtomicI16
        | BuiltinTypeAtom::AtomicI32
        | BuiltinTypeAtom::AtomicI64
        | BuiltinTypeAtom::AtomicU8
        | BuiltinTypeAtom::AtomicU16
        | BuiltinTypeAtom::AtomicU32
        | BuiltinTypeAtom::AtomicU64
        | BuiltinTypeAtom::AtomicU128
        | BuiltinTypeAtom::Atomic => Err(crate::reject(
            machine,
            crate::SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
            "atomic storage is not a scalar value type",
        )),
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
            // Concrete `IntegerType` widths are strictly positive (`1..=MAXIMUM_FIXED_INTEGER_WIDTH`).
            let carrier = FixedInteger::new(integer.sign(), u64::from(bits))
                .expect("concrete IntegerType width is positive");
            BuiltinTypeAtom::Integer(carrier)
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

    #[test]
    fn value_types_classify_handoff_errors_and_width_family_violations() {
        use crate::read::Program;
        use crate::source_state::TypedTrees;
        use crate::source_state::callable_values::RuntimeCallableContractHandle;
        use crate::source_state::name::Identifier;
        use crate::source_state::types::{
            TypeConstraintNode, TypeReferenceHandle, TypeReferenceNode,
        };
        use crate::source_symbols::{SymbolTableBuilder, builtin_type_symbols};
        use symbols::{SymbolHandle, SymbolKind, SymbolNameRef};
        use terminal_check_tables::RefusalReason::{ForeignIdentity, Violation};

        let machine = MachineId::new(1).unwrap();
        let mut builder = SymbolTableBuilder::default();
        let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let children = builder.insert_children(
            root,
            builtin_type_symbols()
                .into_iter()
                .chain([(SymbolKind::BuiltinType, SymbolNameRef::Static("u"))]),
        );
        let u_family = children.handles().next_back().unwrap();
        let mut typed = TypedTrees {
            symbols: builder.finish(),
            ..Default::default()
        };
        let u32_atom = BuiltinTypeAtom::Integer(FixedInteger::unsigned(32));
        let u32_symbol = typed.symbols.builtin_atom_symbol(u32_atom).unwrap();
        let u32_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol: u32_symbol,
            name: Identifier::generated("u32"),
        });
        let invalid_symbol_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol: SymbolHandle::invalid(),
            name: Identifier::generated("missing"),
        });
        let invalid_callable_ref = typed
            .type_reference_table
            .insert(TypeReferenceNode::Callable {
                contract: RuntimeCallableContractHandle::invalid(),
            });
        let mut width_args = arena::HandleSpan::empty();
        typed
            .type_reference_table
            .push_type_reference_handle(&mut width_args, u32_ref);
        let width_with_lifetime = typed
            .type_reference_table
            .insert(TypeReferenceNode::Generic {
                base_symbol: u_family,
                base_name: Identifier::generated("u"),
                lifetime_arguments: vec![Identifier::generated("a")],
                arguments: width_args,
            });
        let width_wrong_arity = typed
            .type_reference_table
            .insert(TypeReferenceNode::Generic {
                base_symbol: u_family,
                base_name: Identifier::generated("u"),
                lifetime_arguments: Vec::new(),
                arguments: arena::HandleSpan::empty(),
            });
        let unit_ref = typed.type_reference_table.insert(TypeReferenceNode::Unit);
        let mut width_u32_args = arena::HandleSpan::empty();
        typed
            .type_reference_table
            .push_type_reference_handle(&mut width_u32_args, u32_ref);
        let width_named_type = typed
            .type_reference_table
            .insert(TypeReferenceNode::Generic {
                base_symbol: u_family,
                base_name: Identifier::generated("u"),
                lifetime_arguments: Vec::new(),
                arguments: width_u32_args,
            });
        let mut width_unit_args = arena::HandleSpan::empty();
        typed
            .type_reference_table
            .push_type_reference_handle(&mut width_unit_args, unit_ref);
        let width_unit = typed
            .type_reference_table
            .insert(TypeReferenceNode::Generic {
                base_symbol: u_family,
                base_name: Identifier::generated("u"),
                lifetime_arguments: Vec::new(),
                arguments: width_unit_args,
            });
        let mut width_invalid_args = arena::HandleSpan::empty();
        typed
            .type_reference_table
            .push_type_reference_handle(&mut width_invalid_args, invalid_symbol_ref);
        let width_invalid_symbol = typed
            .type_reference_table
            .insert(TypeReferenceNode::Generic {
                base_symbol: u_family,
                base_name: Identifier::generated("u"),
                lifetime_arguments: Vec::new(),
                arguments: width_invalid_args,
            });
        let mut wrapping_span = arena::HandleSpan::empty();
        typed.type_reference_table.push_constraint(
            &mut wrapping_span,
            TypeConstraintNode::ArithmeticDomain(numerics::arithmetic::ArithmeticDomain::Wrapping),
        );
        let constrained_u32 = typed
            .type_reference_table
            .insert(TypeReferenceNode::Constrained {
                base_type: u32_ref,
                constraints: wrapping_span,
            });

        let mut program = Program::new(&typed, false);
        program.type_purpose = crate::read::storage_metadata::TypePurpose::StorageDescription;
        // Positive twins: valid formal shape, storage carrier, and constrained scalar type.
        assert_eq!(
            program.declared_value_shape(machine, u32_ref, &[]),
            Ok(true)
        );
        assert_eq!(
            program.storage_carrier(machine, constrained_u32),
            Ok(u32_ref)
        );
        assert!(
            program
                .qualified_scalar_type(machine, constrained_u32)
                .is_ok()
        );
        assert_eq!(
            program.plain_scalar_reference(
                machine,
                ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 32).unwrap()),
            ),
            Ok(u32_ref)
        );

        // Broken Stage 03/04 handoffs report ForeignIdentity rather than Unsupported.
        for handle in [
            TypeReferenceHandle::invalid(),
            invalid_symbol_ref,
            invalid_callable_ref,
        ] {
            let refusal = program
                .declared_value_shape(machine, handle, &[])
                .unwrap_err();
            assert_eq!(refusal.reason, ForeignIdentity);
        }
        for handle in [
            TypeReferenceHandle::invalid(),
            invalid_symbol_ref,
            invalid_callable_ref,
        ] {
            let refusal = program.scalar_type(machine, handle).unwrap_err();
            assert_eq!(refusal.reason, ForeignIdentity);
        }
        assert_eq!(
            program
                .storage_carrier(machine, TypeReferenceHandle::invalid())
                .unwrap_err()
                .reason,
            ForeignIdentity
        );
        // Unregistered dynamic width (`u13`) and missing type occurrence (`u16`) are ForeignIdentity.
        assert_eq!(
            program
                .plain_scalar_reference(
                    machine,
                    ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 13).unwrap()),
                )
                .unwrap_err()
                .reason,
            ForeignIdentity
        );
        assert_eq!(
            program
                .plain_scalar_reference(
                    machine,
                    ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 16).unwrap()),
                )
                .unwrap_err()
                .reason,
            ForeignIdentity
        );

        // Language-rule violations on integer width families reject as Violation.
        for handle in [
            width_with_lifetime,
            width_wrong_arity,
            width_named_type,
            width_unit,
        ] {
            let refusal = program.scalar_type(machine, handle).unwrap_err();
            assert_eq!(refusal.reason, Violation);
        }
        assert_eq!(
            program
                .scalar_type(machine, width_invalid_symbol)
                .unwrap_err()
                .reason,
            ForeignIdentity
        );
    }

    #[test]
    fn literals_classify_missing_destinations_and_malformed_encodings() {
        use crate::read::Program;
        use crate::source_state::TypedTrees;
        use crate::source_state::expression::{
            BinaryOperator, ExpressionNode, TableBinaryExpression,
        };
        use numeric_literals::{FloatLiteral, IntegerLiteral};
        use semantic_vocabulary::IeeeFloatFormat;
        use terminal_check_tables::RefusalReason::Violation;

        let machine = MachineId::new(1).unwrap();
        let source = crate::SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent);
        let mut typed = TypedTrees::default();
        let three = typed
            .expression_table
            .insert(ExpressionNode::Integer(IntegerLiteral::from_value(3)));
        let four = typed
            .expression_table
            .insert(ExpressionNode::Integer(IntegerLiteral::from_value(4)));
        let sum = typed
            .expression_table
            .insert(ExpressionNode::Binary(TableBinaryExpression {
                policy: numerics::arithmetic::ArithmeticDomain::Exact,
                policy_operands: None,
                negation: false,
                left: three,
                operator: BinaryOperator::Add,
                right: four,
            }));
        let rem = typed
            .expression_table
            .insert(ExpressionNode::Binary(TableBinaryExpression {
                policy: numerics::arithmetic::ArithmeticDomain::Exact,
                policy_operands: None,
                negation: false,
                left: four,
                operator: BinaryOperator::Modulo,
                right: three,
            }));

        let program = Program::new(&typed, false);
        let i32_type = ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 32).unwrap());
        let f64_type = ScalarType::IeeeFloat(IeeeFloatFormat::Binary64);

        // Positive twins.
        assert_eq!(
            program
                .anonymous_value(machine, sum, Some(i32_type), AnonymousLanding::Implicit)
                .ok()
                .unwrap()
                .value,
            bignum::BigInt::from_i64(7)
        );
        let half = FloatLiteral::parse("1.5").unwrap();
        assert!(
            program
                .float_literal(machine, &half, Some(f64_type), source)
                .is_ok()
        );

        // Missing or mismatched destinations reject as Violation.
        assert_eq!(
            program
                .anonymous_value(machine, sum, None, AnonymousLanding::Implicit)
                .err()
                .unwrap()
                .reason,
            Violation
        );
        assert_eq!(
            program
                .anonymous_value(machine, sum, Some(f64_type), AnonymousLanding::Implicit)
                .err()
                .unwrap()
                .reason,
            Violation
        );
        assert_eq!(
            program
                .float_literal(machine, &half, None, source)
                .unwrap_err()
                .reason,
            Violation
        );
        assert_eq!(
            program
                .float_literal(machine, &half, Some(i32_type), source)
                .unwrap_err()
                .reason,
            Violation
        );

        // Presented f32 bits round-trip cleanly.
        let presented_f32 =
            FloatLiteral::from_bits(numeric_literals::FloatFormat::F32, 0x3fc0_0000).unwrap();
        assert_eq!(
            program.float_literal(machine, &presented_f32, None, source),
            Ok(semantic_vocabulary::IeeeFloatValue::Binary32(0x3fc0_0000))
        );

        // Wholly anonymous remainder is a language-rule Violation.
        assert_eq!(
            program
                .anonymous_value(machine, rem, Some(i32_type), AnonymousLanding::Implicit)
                .err()
                .unwrap()
                .reason,
            Violation
        );
    }

    #[test]
    fn domain_theory_reports_missing_handoff_as_foreign_identity() {
        use crate::read::Program;
        use crate::source_state::TypedTrees;
        use crate::source_symbols::SymbolTableBuilder;
        use symbols::{SymbolKind, SymbolNameRef};
        use terminal_check_tables::RefusalReason::ForeignIdentity;

        let machine = MachineId::new(1).unwrap();
        let mut builder = SymbolTableBuilder::default();
        let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let unprepared_symbol = builder
            .insert_children(
                root,
                [(SymbolKind::Domain, SymbolNameRef::Static("Unprepared"))],
            )
            .handles()
            .next()
            .unwrap();
        let mut typed = TypedTrees {
            symbols: builder.finish(),
            ..Default::default()
        };
        let unprepared_id = typed.semantic_domains.intern("Unprepared<u32>");
        let program = Program::new(&typed, false);
        let missing = program
            .domain_theory(
                machine,
                crate::body::DomainInstance {
                    declaration: unprepared_symbol,
                    identity: unprepared_id,
                },
            )
            .unwrap_err();
        assert_eq!(missing.reason, ForeignIdentity);
        assert_eq!(
            missing.detail,
            "domain application is missing its prepared theory"
        );
    }
}
