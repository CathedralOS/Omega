# Publishing checked programs

[Canonical publication](publish_canonical_psiart.omg) maps the admitted lowered program and its [verdict](../../../representations/checked-program/checked_program_verdict.omg) to Psi machine bodies and proof evidence.

## Index bounds

[Stage 06](../06_lowered-program-to-checked-program/README.md#index-bounds) records `index_minimum_length` at the zero-based slot of each proved index instruction. The selector's range belongs to its own definition. A zero minimum supplies no evidence for an index.

Fixed arrays have a declared extent. For a view the minimum supplies a premise about the live length. A runtime proof must still compare the selector with the value measured from the same view in the published block. A lower bound cannot replace that value in the goal.
