//! The width parameter and closed carriers of the builtin integer families.
use crate::source_state::{
    TypedTrees,
    data::{TypeParameter, TypeParameterKind},
    expression::{ExpressionNode, StaticMachineArgument},
    name::Identifier,
    types::{PrimitiveType, TypeReferenceHandle, TypeReferenceNode},
};
use numerics::integer_carrier::{FixedInteger, IntegerSign};
use symbols::{BuiltinTypeAtom, SymbolHandle};

impl TypedTrees {
    /// Both integer families take one anonymous constant of type u64. Its
    /// source argument keeps its own declaration and supplying scope.
    pub fn integer_family_parameter(&self, family: SymbolHandle) -> Option<TypeParameter> {
        self.symbols.integer_family(family)?;
        let symbol = self.symbols.builtin_atom_symbol(BuiltinTypeAtom::U64)?;
        let type_reference = self
            .type_reference_table
            .find_named_type_reference(symbol)?;
        Some(TypeParameter {
            name: Identifier::generated("width"),
            kind: TypeParameterKind::Const { type_reference },
            ..TypeParameter::default()
        })
    }

    pub fn fixed_integer_reference(
        &mut self,
        carrier: FixedInteger,
    ) -> Result<TypeReferenceHandle, &'static str> {
        self.symbols.install_integer_types([carrier]);
        let symbol = self
            .symbols
            .builtin_atom_symbol(BuiltinTypeAtom::Integer(carrier))
            .ok_or("an installed integer carrier has no symbol")?;
        Ok(self.type_reference_table.insert(TypeReferenceNode::Named {
            symbol,
            name: Identifier::generated(carrier.to_string()),
        }))
    }

    /// Open widths stay in the type until their declaring binder is applied.
    pub fn closed_integer_family_reference(
        &mut self,
        sign: IntegerSign,
        width: &StaticMachineArgument,
    ) -> Result<Option<TypeReferenceHandle>, &'static str> {
        if crate::source_state::static_const_argument_value(self, width).is_none() {
            return Ok(None);
        }
        let Ok(ExpressionNode::Integer(literal)) =
            self.prepare_callable_scalar_argument(PrimitiveType::U64, width)
        else {
            return Err("an integer width requires a value of type u64");
        };
        let carrier = literal
            .value_u64()
            .and_then(|bits| FixedInteger::new(sign, bits))
            .ok_or("an integer width must be a positive u64")?;
        self.fixed_integer_reference(carrier).map(Some)
    }
}
