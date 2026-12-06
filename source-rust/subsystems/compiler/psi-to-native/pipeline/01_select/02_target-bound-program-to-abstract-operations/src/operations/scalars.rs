/*
  Scalar operation lowering from Terminal Psi into `AbstractOperation` rows.

  Lowers integer constants and relations, wrapping/exact/saturating/trapping
  arithmetic, bitwise and shift operations, integer width/sign conversions,
  Boolean logic, IEEE 754 floating-point operations, and admitted target scalar
  applications.
*/
pub(crate) mod arithmetic;

pub(crate) mod boolean;

pub(crate) mod ieee_float;

pub(crate) mod integer_bitwise;

pub(crate) mod integer_constants_and_relations;

pub(crate) mod integer_conversion;

pub(crate) mod scalar_applications;

pub(crate) mod shifts;

pub(crate) mod trapping_integer;
