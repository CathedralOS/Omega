// Retains the closed integer types and callable contract IDs observed during one complete module encoding for `ClosedTerminalModule`.

use semantic_vocabulary::{
    CallableContractId, ClosedIntegerType, ClosedScalarType, IntegerType, ScalarType,
};

use crate::CodecError;

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct ClosedTypeCatalog {
    integers: psi_declaration_encoding::EncodedIntegerTypes, // Closed integer widths witnessed while encoding; rejects symbolic widths.
    callables: Vec<CallableContractId>, // Strictly sorted, deduplicated contract IDs retained by this module.
}

impl ClosedTypeCatalog {
    pub(crate) fn from_encoded_integers(
        integers: psi_declaration_encoding::EncodedIntegerTypes,
    ) -> Self {
        Self {
            integers,
            callables: Vec::new(),
        }
    }

    pub fn integer(&self, integer: IntegerType) -> Result<ClosedIntegerType, CodecError> {
        self.integers.integer(integer)
    }
    /// Membership comes from the exact module catalog at complete encoding.
    pub(crate) fn record_callables(&mut self, module: &terminal_psi::TerminalModule) {
        self.callables = module
            .execution
            .callables
            .contracts
            .iter()
            .filter(|contract| module.execution.callables.contract(contract.id).is_some())
            .map(|contract| contract.id)
            .collect();
        if self.callables.len() > 1 && !self.callables.windows(2).all(|pair| pair[0] < pair[1]) {
            if !self.callables.is_sorted() {
                self.callables.sort_unstable();
            }
            self.callables.dedup();
        }
    }

    fn contains_callable(&self, contract: CallableContractId) -> bool {
        let Some(&first) = self.callables.first() else {
            return false;
        };
        if contract <= first {
            return contract == first;
        }
        let last_index = self.callables.len() - 1;
        let last = self.callables[last_index];
        if contract >= last {
            return contract == last;
        }
        if last_index <= 1 {
            return false;
        }
        // Probe direct 1-based and first-relative slots before binary search because
        // dense contiguous contract IDs hit in a single indexed load without branching.
        if let Some(slot) = contract
            .get()
            .checked_sub(1)
            .and_then(|slot| usize::try_from(slot).ok())
            && self.callables.get(slot) == Some(&contract)
        {
            return true;
        }
        if let Some(offset) = contract
            .get()
            .checked_sub(first.get())
            .and_then(|slot| usize::try_from(slot).ok())
            && self.callables.get(offset) == Some(&contract)
        {
            return true;
        }
        self.callables[1..last_index]
            .binary_search(&contract)
            .is_ok()
    }

    pub fn scalar(&self, scalar: ScalarType) -> Result<ClosedScalarType, CodecError> {
        Ok(match scalar {
            ScalarType::UnsizedBoolean => ClosedScalarType::UnsizedBoolean,
            ScalarType::BooleanBits(width) => ClosedScalarType::BooleanBits(width),
            ScalarType::Integer(integer) => ClosedScalarType::Integer(self.integer(integer)?),
            ScalarType::IeeeFloat(format) => ClosedScalarType::IeeeFloat(format),
            ScalarType::Callable(contract) => {
                if !self.contains_callable(contract) {
                    return Err(CodecError::MalformedStructuralFoundation(
                        "callable contract is not retained by this closed module",
                    ));
                }
                ClosedScalarType::Callable(contract)
            }
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::semantic_module::scalar_wire::encode_integer_type;
    use crate::wire_fields::wire::Writer;
    use semantic_vocabulary::{
        IntegerMathTerm, IntegerSign, IntegerValue, MachineId, Proposition, ValueId, WidthParameter,
    };

    fn parameterized() -> IntegerType {
        IntegerType::parameterized(
            IntegerSign::Unsigned,
            WidthParameter {
                owner: MachineId::new(1).unwrap(),
                value: ValueId::new(3).unwrap(),
            },
        )
    }

    #[test]
    fn unbounded_integer_types_retain_their_sign_without_a_storage_width() {
        use crate::semantic_module::scalar_wire::decode_integer_type;
        use crate::wire_fields::wire::Reader;
        for (sign, tag) in [(IntegerSign::Signed, 4), (IntegerSign::Unsigned, 5)] {
            let integer = IntegerType::unbounded(sign);
            let mut writer = Writer::default();
            encode_integer_type(&mut writer, integer).unwrap();
            let (bytes, catalog) = writer.finish_with_integer_types();
            assert_eq!(bytes, [tag]);
            assert_eq!(
                decode_integer_type(&mut Reader::new(&bytes)).unwrap(),
                integer
            );
            assert!(
                matches!(catalog.integer(integer), Err(CodecError::IntegerWidthClosure(
                semantic_vocabulary::IntegerWidthClosureError::Unbounded(actual)
            )) if actual == sign)
            );
        }
    }

    #[test]
    fn closed_integer_encoding_keeps_the_existing_fixed_and_address_bytes() {
        for (integer, expected) in [
            (
                IntegerType::new(IntegerSign::Signed, 32).unwrap(),
                [1, 32, 0],
            ),
            (
                IntegerType::new(IntegerSign::Unsigned, 64).unwrap(),
                [2, 64, 0],
            ),
            (IntegerType::address(64).unwrap(), [3, 64, 0]),
        ] {
            let mut writer = Writer::default();
            encode_integer_type(&mut writer, integer).unwrap();
            let (bytes, catalog) = writer.finish_with_integer_types();
            assert_eq!(bytes, expected);
            assert_eq!(catalog.integer(integer).unwrap().as_checking(), integer);
        }
    }

    #[test]
    fn a_symbolic_integer_inside_a_mathematical_proposition_is_refused_by_runtime_encoding() {
        let proposition = Proposition::IntegerMathLessOrEqual(
            IntegerMathTerm::MathValue {
                source_type: parameterized(),
                value: ValueId::new(2).unwrap(),
            },
            IntegerMathTerm::literal(IntegerValue::Unsigned(10)),
        );
        let mut runtime = Writer::default();
        assert!(matches!(
            crate::semantic_module::encode_proposition(&mut runtime, &proposition),
            Err(CodecError::IntegerWidthClosure(_))
        ));
        assert!(crate::canonical_proposition_order_key(&proposition).is_ok());
    }

    #[test]
    fn checking_keys_retain_width_owner_value_and_sign_without_changing_closed_bytes() {
        use semantic_vocabulary::{ScalarTerm, WidthParameter};
        let key = |sign, owner, value| {
            crate::canonical_scalar_term_order_key(&ScalarTerm::Value {
                id: ValueId::new(9).unwrap(),
                scalar_type: ScalarType::Integer(IntegerType::parameterized(
                    sign,
                    WidthParameter {
                        owner: MachineId::new(owner).unwrap(),
                        value: ValueId::new(value).unwrap(),
                    },
                )),
            })
            .unwrap()
        };
        let base = key(IntegerSign::Unsigned, 1, 3);
        assert!(!base.is_empty());
        assert_eq!(base, key(IntegerSign::Unsigned, 1, 3));
        assert_ne!(base, key(IntegerSign::Unsigned, 2, 3));
        assert_ne!(base, key(IntegerSign::Unsigned, 1, 4));
        assert_ne!(base, key(IntegerSign::Signed, 1, 3));
        let integer = IntegerType::new(IntegerSign::Unsigned, 32).unwrap();
        let term = ScalarTerm::Value {
            id: ValueId::new(9).unwrap(),
            scalar_type: ScalarType::Integer(integer),
        };
        let mut runtime = Writer::default();
        crate::semantic_module::scalar_term_wire::encode_scalar_term(&mut runtime, &term).unwrap();
        assert_eq!(
            crate::canonical_scalar_term_order_key(&term).unwrap(),
            runtime.finish()
        );
    }

    #[test]
    fn nested_checking_keys_preserve_the_role_without_opening_publication() {
        let mut checking = Writer::checking_identity();
        let mut nested = checking.nested();
        encode_integer_type(&mut nested, parameterized()).unwrap();
        let bytes = nested.finish();
        let mut expected = vec![2];
        parameterized().write_width_identity(|part| expected.extend_from_slice(part));
        assert_eq!(bytes, expected);
        checking.bytes(&bytes);
        assert_eq!(checking.finish(), expected);
        let mut runtime_parent = Writer::default();
        let mut runtime = runtime_parent.nested();
        assert!(matches!(
            encode_integer_type(&mut runtime, parameterized()),
            Err(CodecError::IntegerWidthClosure(_))
        ));
    }

    #[test]
    fn nested_key_writers_share_the_same_closed_descriptors() {
        let integer = IntegerType::new(IntegerSign::Unsigned, 13).unwrap();
        let mut writer = Writer::default();
        let mut key = writer.nested();
        encode_integer_type(&mut key, integer).unwrap();
        writer.bytes(&key.finish());
        let (bytes, catalog) = writer.finish_with_integer_types();
        assert_eq!(bytes, [2, 13, 0]);
        assert_eq!(catalog.integer(integer).unwrap().bits(), 13);
    }
}
