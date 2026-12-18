// Mechanism:
// This module groups the per-family scalar operation lowerers that translate
// Terminal Psi scalar `OperationKind`s into `AbstractOperation` rows:
// wrapping/exact/saturating arithmetic (`arithmetic`), Boolean logic
// (`boolean`), IEEE 754 floating-point ops (`ieee_float`), integer bitwise ops
// (`integer_bitwise`), integer constants and relations
// (`integer_constants_and_relations`), width/sign/representation conversions
// (`integer_conversion`), build-time scalar applications (`scalar_applications`),
// shifts (`shifts`), and trapping integer arithmetic (`trapping_integer`). Each
// submodule re-validates operand and result scalar types and fails closed with
// a `LoweringError` if a checked Terminal operation arrives malformed.
pub(crate) mod arithmetic;

pub(crate) mod boolean;

pub(crate) mod ieee_float;

pub(crate) mod integer_bitwise;

pub(crate) mod integer_constants_and_relations;

pub(crate) mod integer_conversion;

pub(crate) mod scalar_applications;

pub(crate) mod shifts;

pub(crate) mod trapping_integer;
