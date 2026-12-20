// Semantic judgments for byte-sequence carriers, byte-view operations, and
// little-endian primitive byte-window reads and stores.
//
// This module groups four cohesive responsibilities:
// - `byte_carriers` checks whether a record's fields are plain byte-multiple
//   scalars that can be read or written through a contiguous byte window.
// - `byte_sequence_predicates` tracks `ByteSequencePredicateSet` facts (ASCII,
//   UTF-8, no-NUL, non-empty) across parameters, literals, subslices,
//   concatenations, and call boundaries, and provides the per-machine
//   `MachineScalarIndex` / `ScalarConstants` evaluator.
// - `fixed_arrays` derives byte-sequence predicates from complete fixed-array
//   default bounds without allocating from unchecked array extents.
// - `operation_bounds` defines the exact safety goals (`index + width <= length`,
//   `start <= end <= length`, and fixed-array extent equality) for byte- and
//   element-view operations.

// Scope boundary: this module owns target-neutral byte-sequence predicates and
// bounds obligations over Terminal Psi. Runtime byte execution lives in the
// interpreter, and native code emission lives in `psi-to-code`.

pub(crate) mod fixed_arrays;

#[cfg(test)]
mod descriptor_predicate_tests;

pub(crate) mod operation_bounds;

pub(crate) mod byte_carriers;
pub(crate) mod byte_sequence_concatenation;
pub(crate) mod byte_sequence_predicates;
