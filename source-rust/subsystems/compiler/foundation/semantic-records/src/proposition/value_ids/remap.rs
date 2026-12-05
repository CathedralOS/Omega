use super::{IntegerMathTerm, Proposition, ScalarTerm, ValueId};

enum Pending<'a> {
    Proposition(&'a mut Proposition),
    Scalar(&'a mut ScalarTerm),
    IntegerMath(&'a mut IntegerMathTerm),
}

impl ScalarTerm {
    pub fn remap_value_ids(&mut self, mut map: impl FnMut(ValueId) -> ValueId) {
        let mut pending = vec![self];
        while let Some(term) = pending.pop() {
            match term {
                Self::Value { id, .. } => *id = map(*id),
                _ => pending.extend(term.operands_mut().into_iter().rev()),
            }
        }
    }
}

impl Proposition {
    pub fn remap_value_ids(&mut self, mut map: impl FnMut(ValueId) -> ValueId) {
        let mut pending = vec![Pending::Proposition(self)];
        while let Some(node) = pending.pop() {
            match node {
                Pending::Proposition(proposition) => match proposition {
                    Self::Truth
                    | Self::Falsehood
                    | Self::Atom(_)
                    | Self::IeeeFloatComparison { .. }
                    | Self::StructuralCaseMembership { .. }
                    | Self::ContentConservation(_) => {}
                    // Renaming can make two float rows equal, so a
                    // FloatMeaning Identity is interned again.
                    Self::DeclarationIdentity(clause) if clause.is_float_meaning() => {
                        *clause = clause.map_float_sources_or_invalid(|source| {
                            let mut source = source.clone();
                            source.remap_value_ids(&mut map);
                            source
                        });
                    }
                    Self::DeclarationIdentity(clause) => {
                        for value in &mut clause.values {
                            for source in value.operand.scalar_inputs_mut() {
                                source.remap_value_ids(&mut map);
                            }
                        }
                    }
                    Self::IsMere(inner) | Self::Squash(inner) | Self::Boxed(inner) => {
                        pending.push(Pending::Proposition(inner.as_mut()));
                    }
                    Self::Universal { body, .. } => {
                        pending.push(Pending::Proposition(body.as_mut()));
                    }
                    Self::FloatIntegerConversion(clause) => {
                        pending.push(Pending::Scalar(&mut clause.result));
                        pending.push(Pending::Scalar(&mut clause.source));
                    }
                    Self::IeeeFloatIntegerExact { source, .. }
                    | Proposition::IntegerIeeeFloatExact { source, .. } => {
                        pending.push(Pending::Scalar(source))
                    }
                    Self::ScalarIeeeFloatComparison {
                        kind, left, right, ..
                    } => {
                        left.remap_value_ids(&mut map);
                        right.remap_value_ids(&mut map);
                        if kind.is_symmetric() && *left > *right {
                            std::mem::swap(left, right);
                        }
                    }
                    Self::Equal(left, right)
                    | Self::LessThan(left, right)
                    | Self::LessOrEqual(left, right)
                    | Self::PortWritten {
                        port: left,
                        byte: right,
                    }
                    | Self::ModelSpecificWritten {
                        index: left,
                        value: right,
                    } => {
                        pending.push(Pending::Scalar(right));
                        pending.push(Pending::Scalar(left));
                    }
                    Self::IntegerMathEqual(left, right)
                    | Self::IntegerMathLessThan(left, right)
                    | Self::IntegerMathLessOrEqual(left, right) => {
                        pending.push(Pending::IntegerMath(right));
                        pending.push(Pending::IntegerMath(left));
                    }
                    Self::Conjunction(parts) | Self::Disjunction(parts) => {
                        pending.extend(parts.iter_mut().rev().map(Pending::Proposition));
                    }
                    Self::Implication {
                        premise,
                        conclusion,
                    } => {
                        pending.push(Pending::Proposition(conclusion));
                        pending.push(Pending::Proposition(premise));
                    }
                },
                Pending::IntegerMath(term) => match term {
                    IntegerMathTerm::Embed(term) => pending.push(Pending::Scalar(term)),
                    IntegerMathTerm::IntegerLiteral(_) => {}
                    IntegerMathTerm::MathValue { value, .. } => *value = map(*value),
                    term => {
                        for operand in term.operands_mut().into_iter().rev() {
                            pending.push(Pending::IntegerMath(operand));
                        }
                    }
                },
                Pending::Scalar(term) => term.remap_value_ids(&mut map),
            }
        }
    }
}
