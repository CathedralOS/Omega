// Recursive-descent grammar parser for array lengths, index expressions, match patterns, and static arguments.

use super::encoding::CoordinateTag;
use super::grammar::{self, compound};
use super::vocabulary::{
    ArrayLengthForm, FieldActionForm, IndexForm, Label, PatternForm, RegionForm, TypeForm,
    Unadmitted,
};
use super::{Error, Result, TypeIdentityPackageOwnerVisitor, framing::Reader, scoped, unadmitted};
use numerics::arithmetic::ArithmeticDomain;

pub(super) fn array_length<V: TypeIdentityPackageOwnerVisitor + ?Sized>(
    reader: &mut Reader<'_>,
    visitor: &mut V,
) -> Result {
    match reader.production::<ArrayLengthForm>()? {
        ArrayLengthForm::Literal => reader.leaf_opaque(visitor),
        ArrayLengthForm::ConstParameter | ArrayLengthForm::ConstCall => {
            grammar::name_value(reader, visitor)
        }
        ArrayLengthForm::ConstExpression => compound(reader, visitor, expression),
        ArrayLengthForm::InvalidExpression => Err(unadmitted(Unadmitted::InvalidIdentity)),
    }
}

pub(super) fn expression<V: TypeIdentityPackageOwnerVisitor + ?Sized>(
    reader: &mut Reader<'_>,
    visitor: &mut V,
) -> Result {
    match reader.production::<IndexForm>()? {
        IndexForm::ConstName => grammar::name_value(reader, visitor),
        IndexForm::CanonicalConst => grammar::canonical_const(reader, visitor),
        IndexForm::IntegerConst
        | IndexForm::Integer
        | IndexForm::Boolean
        | IndexForm::Float
        | IndexForm::UndeterminedNan => reader.leaf_opaque(visitor),
        IndexForm::String => reader.leaf_byte_atom(visitor).map(|_| ()),
        IndexForm::BitwiseNot
        | IndexForm::LogicalNot
        | IndexForm::Dereference
        | IndexForm::Borrow
        | IndexForm::CaseComponent
        | IndexForm::MutableBorrow
        | IndexForm::WriteOnlyBorrow => compound(reader, visitor, expression),
        operator @ (IndexForm::Add
        | IndexForm::And
        | IndexForm::BitwiseAnd
        | IndexForm::BitwiseOr
        | IndexForm::BitwiseXor
        | IndexForm::Divide
        | IndexForm::Equal
        | IndexForm::Greater
        | IndexForm::GreaterOrEqual
        | IndexForm::Less
        | IndexForm::LessOrEqual
        | IndexForm::Modulo
        | IndexForm::Multiply
        | IndexForm::NotEqual
        | IndexForm::Or
        | IndexForm::ShiftLeft
        | IndexForm::ShiftRight
        | IndexForm::Subtract
        | IndexForm::CaseMembership) => compound(reader, visitor, |reader, visitor| {
            if reader.peek::<Label>() == Some(Label::Domain) {
                if !matches!(
                    operator,
                    IndexForm::Add
                        | IndexForm::Subtract
                        | IndexForm::Multiply
                        | IndexForm::Divide
                        | IndexForm::Modulo
                        | IndexForm::ShiftLeft
                        | IndexForm::ShiftRight
                ) || ArithmeticDomain::from_name(&reader.atom(Label::Domain, visitor)?).is_none()
                {
                    return Err(Error::MalformedIdentity);
                }
                let mut carrier = || {
                    reader.expect(b',')?;
                    numerics::integer_carrier::FixedInteger::from_decimal_spelling(
                        &reader.atom(Label::Type, visitor)?,
                    )
                    .ok_or(Error::MalformedIdentity)
                };
                // Arithmetic operators with an explicit `domain(...)` prefix must
                // use matching `FixedInteger` operand carriers; shifts are the
                // exception because the shift count may have a different width.
                let [left, right] = [carrier()?, carrier()?];
                if !matches!(operator, IndexForm::ShiftLeft | IndexForm::ShiftRight)
                    && left != right
                {
                    return Err(Error::MalformedIdentity);
                }
                reader.expect(b',')?;
                expression(reader, visitor)?;
                reader.expect(b',')?;
                return expression(reader, visitor);
            }
            expression(reader, visitor)?;
            reader.expect(b',')?;
            expression(reader, visitor)
        }),
        IndexForm::RuntimeCall => compound(reader, visitor, |reader, visitor| {
            let previous = reader.callable_regions;
            reader.callable_regions = true;
            let result = (|| {
                expression(reader, visitor)?;
                reader.expect(b',')?;
                grammar::type_identity(reader, visitor)?;
                while reader.next(b',') {
                    reader.expect(b',')?;
                    if reader.expect_tag(Label::StaticArguments).is_ok() {
                        static_arguments_group(reader, visitor)?;
                    } else {
                        expression(reader, visitor)?;
                    }
                }
                Ok(())
            })();
            reader.callable_regions = previous;
            result
        }),
        IndexForm::Call => compound(reader, visitor, |reader, visitor| {
            grammar::name_atom(reader, Label::Target, visitor)?;
            while reader.next(b',') {
                reader.expect(b',')?;
                if reader.expect_tag(Label::StaticArguments).is_ok() {
                    static_arguments_group(reader, visitor)?;
                } else {
                    expression(reader, visitor)?;
                }
            }
            Ok(())
        }),
        IndexForm::Cast => compound(reader, visitor, |reader, visitor| {
            expression(reader, visitor)?;
            reader.expect(b',')?;
            grammar::type_identity(reader, visitor)?;
            reader.expect(b',')?;
            let domain = reader.atom(Label::Domain, visitor)?;
            if ArithmeticDomain::from_name(&domain).is_none()
                && domain != ArithmeticDomain::Exact.name()
            {
                return Err(Error::MalformedIdentity);
            }
            Ok(())
        }),
        IndexForm::ArrayLiteral => compound(reader, visitor, |reader, visitor| {
            if !reader.next(b')') {
                expression(reader, visitor)?;
                while reader.next(b',') {
                    reader.expect(b',')?;
                    expression(reader, visitor)?;
                }
            }
            Ok(())
        }),
        IndexForm::Indexed | IndexForm::InclusiveRange | IndexForm::ExclusiveRange => {
            compound(reader, visitor, |reader, visitor| {
                expression(reader, visitor)?;
                reader.expect(b',')?;
                expression(reader, visitor)
            })
        }
        IndexForm::Member => compound(reader, visitor, |reader, visitor| {
            expression(reader, visitor)?;
            reader.expect(b',')?;
            reader.opaque(Label::Member, visitor)?;
            while reader.next(b',') {
                reader.expect(b',')?;
                reader.opaque(Label::Case, visitor)?;
            }
            Ok(())
        }),
        IndexForm::StructLiteral => compound(reader, visitor, |reader, visitor| {
            grammar::name_atom(reader, Label::Type, visitor)?;
            while reader.next(b',') {
                reader.expect(b',')?;
                if reader.peek::<Label>() == Some(Label::Case) {
                    reader.opaque(Label::Case, visitor)?;
                } else {
                    reader.expect_tag(Label::Field)?;
                    compound(reader, visitor, |reader, visitor| {
                        reader.opaque(Label::Name, visitor)?;
                        reader.expect(b',')?;
                        expression(reader, visitor)
                    })?;
                }
            }
            Ok(())
        }),
        IndexForm::TypeExpression | IndexForm::ZeroValue => {
            compound(reader, visitor, grammar::type_identity)
        }
        IndexForm::MachineValue => compound(reader, visitor, |reader, visitor| {
            let previous = reader.callable_regions;
            reader.callable_regions = true;
            let result = grammar::callable_child(reader, visitor);
            reader.callable_regions = previous;
            result
        }),
        IndexForm::Atomic => compound(reader, visitor, |reader, visitor| {
            expression(reader, visitor)?;
            reader.expect(b',')?;
            expression(reader, visitor)?;
            reader.expect(b',')?;
            reader.opaque(Label::Ordering, visitor)?;
            reader.expect(b',')?;
            reader.opaque(Label::ResultCustody, visitor)
        }),
        IndexForm::Match => compound(reader, visitor, |reader, visitor| {
            if reader.expect_tag(Label::Subjects).is_ok() {
                compound(reader, visitor, |reader, visitor| {
                    expression(reader, visitor)?;
                    reader.expect(b',')?;
                    expression(reader, visitor)?;
                    while reader.next(b',') {
                        reader.expect(b',')?;
                        expression(reader, visitor)?;
                    }
                    Ok(())
                })?;
            } else {
                expression(reader, visitor)?;
            }
            while reader.next(b',') {
                reader.expect(b',')?;
                reader.expect_tag(Label::Arm)?;
                compound(reader, visitor, |reader, visitor| {
                    pattern(reader, visitor)?;
                    reader.expect(b',')?;
                    expression(reader, visitor)
                })?;
            }
            Ok(())
        }),
        IndexForm::SavedSubject => compound(reader, visitor, |reader, visitor| {
            reader.opaque(Label::Depth, visitor)?;
            if reader.next(b',') {
                reader.expect(b',')?;
                expression(reader, visitor)?;
            }
            Ok(())
        }),
        // `static-application(...)` is only valid in `static_argument` position, never as a bare index expression.
        IndexForm::StaticApplication => Err(Error::MalformedIdentity),
        IndexForm::UnsupportedConstSubstitution | IndexForm::UnboundMatchSubject => {
            Err(unadmitted(Unadmitted::InvalidIdentity))
        }
    }
}

fn static_arguments_group<V: TypeIdentityPackageOwnerVisitor + ?Sized>(
    reader: &mut Reader<'_>,
    visitor: &mut V,
) -> Result {
    compound(reader, visitor, |reader, visitor| {
        static_argument(reader, visitor)?;
        while reader.next(b',') {
            reader.expect(b',')?;
            static_argument(reader, visitor)?;
        }
        Ok(())
    })
}

fn pattern<V: TypeIdentityPackageOwnerVisitor + ?Sized>(
    reader: &mut Reader<'_>,
    visitor: &mut V,
) -> Result {
    match reader.peek::<PatternForm>() {
        None => expression(reader, visitor),
        Some(form) => {
            reader.expect_tag(form)?;
            match form {
                PatternForm::Wildcard => scoped(visitor, |_| Ok(())),
                PatternForm::Components => compound(reader, visitor, |reader, visitor| {
                    group(reader, visitor, pattern)
                }),
                PatternForm::Guarded => compound(reader, visitor, |reader, visitor| {
                    pattern(reader, visitor)?;
                    reader.expect(b',')?;
                    expression(reader, visitor)
                }),
                PatternForm::Destructure => compound(reader, visitor, |reader, visitor| {
                    expression(reader, visitor)?;
                    reader.expect(b',')?;
                    reader.expect_tag(Label::Fields)?;
                    compound(reader, visitor, |reader, visitor| {
                        group(reader, visitor, destructured_field)
                    })?;
                    reader.expect(b',')?;
                    reader.opaque(Label::Rest, visitor)?;
                    reader.expect(b',')?;
                    if reader.expect_tag(Label::NoGuard).is_ok() {
                        scoped(visitor, |_| Ok(()))?;
                    } else {
                        expression(reader, visitor)?;
                    }
                    reader.expect(b',')?;
                    reader.expect_tag(Label::ProofSelectors)?;
                    compound(reader, visitor, |reader, visitor| {
                        group(reader, visitor, proof_selector)
                    })
                }),
            }
        }
    }
}

fn group<V: TypeIdentityPackageOwnerVisitor + ?Sized>(
    reader: &mut Reader<'_>,
    visitor: &mut V,
    member: fn(&mut Reader<'_>, &mut V) -> Result,
) -> Result {
    if reader.next(b')') {
        return Ok(());
    }
    member(reader, visitor)?;
    while reader.next(b',') {
        reader.expect(b',')?;
        member(reader, visitor)?;
    }
    Ok(())
}

fn destructured_field<V: TypeIdentityPackageOwnerVisitor + ?Sized>(
    reader: &mut Reader<'_>,
    visitor: &mut V,
) -> Result {
    reader.expect_tag(Label::Field)?;
    compound(reader, visitor, |reader, visitor| {
        grammar::name_atom(reader, Label::Name, visitor)?;
        reader.expect(b',')?;
        match reader.production::<FieldActionForm>()? {
            FieldActionForm::Bind
            | FieldActionForm::Waive
            | FieldActionForm::BindCase
            | FieldActionForm::WaiveCase => scoped(visitor, |_| Ok(())),
            FieldActionForm::Equal => compound(reader, visitor, expression),
        }
    })
}

fn proof_selector<V: TypeIdentityPackageOwnerVisitor + ?Sized>(
    reader: &mut Reader<'_>,
    visitor: &mut V,
) -> Result {
    reader.expect_tag(Label::ProofSelector)?;
    compound(reader, visitor, |reader, visitor| {
        reader.opaque(Label::Field, visitor)?;
        reader.expect(b',')?;
        reader.opaque(Label::Binding, visitor)
    })
}

pub(super) fn static_argument<V: TypeIdentityPackageOwnerVisitor + ?Sized>(
    reader: &mut Reader<'_>,
    visitor: &mut V,
) -> Result {
    if reader
        .expect_tag(CoordinateTag::RuntimeValueCarrier)
        .is_ok()
    {
        let carrier = reader.leaf_atom(visitor)?;
        let mut inner = Reader::new(&carrier);
        inner.callable_regions = reader.callable_regions;
        static_argument(&mut inner, visitor)?;
        return inner.finish();
    }
    if let Some(form) = reader.peek::<RegionForm>() {
        return if !reader.callable_regions && form == RegionForm::Region {
            grammar::declared_region(reader, visitor, reader.position())
        } else {
            grammar::region(reader, visitor)
        };
    }
    if reader.expect_tag(IndexForm::StaticApplication).is_ok() {
        visitor.enter_static_application()?;
        let result = compound(reader, visitor, |reader, visitor| {
            let mut ordinal = 0_u32;
            let mut start = reader.position();
            visitor.enter_static_argument(ordinal)?;
            expression(reader, visitor)?;
            visitor.static_argument(ordinal, reader.consumed_since(start))?;
            while reader.next(b',') {
                reader.expect(b',')?;
                ordinal = ordinal.checked_add(1).ok_or(Error::ResourceLimitExceeded)?;
                start = reader.position();
                visitor.enter_static_argument(ordinal)?;
                if reader.peek::<Label>() == Some(Label::Lifetime) {
                    reader.opaque(Label::Lifetime, visitor)?;
                } else {
                    static_argument(reader, visitor)?;
                }
                visitor.static_argument(ordinal, reader.consumed_since(start))?;
            }
            Ok(())
        });
        visitor.leave_static_application();
        return result;
    }
    if reader.peek::<TypeForm>().is_some() {
        grammar::type_identity(reader, visitor)
    } else {
        expression(reader, visitor)
    }
}
