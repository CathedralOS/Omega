# dyn_generic_requirement

Machine values for applied generic conformance members: `Primary::code::<16>`
and `Primary::code::<32>` select closed specializations of a finite generic
trait requirement (`requires Width == 16 || Width == 32`) into
`ShapeCode<Item>` values and invoke them through the callable.

Compile-checked only: no standard-library dependency and
no `Main::exit` — run a check target, not native.
