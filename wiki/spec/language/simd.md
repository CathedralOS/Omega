# Fixed-width SIMD values

A SIMD value holds a fixed number of scalar elements called lanes. All lanes share the same element type, and both lane count and element type belong to the SIMD type. Lane zero corresponds to the first element in memory. Every lane operation produces the same observable result in Psi and native execution.

## Integer operations

Wrapping addition and subtraction apply Omega's wrapping arithmetic independently at each lane's width. For example, adding 1 to a signed 16-bit lane containing 32767 produces −32768 in that lane, and adding 1 to an unsigned 8-bit lane containing 255 produces 0, while every other lane operates on its own operands.

- Signed 16-bit minimum returns the smaller signed value in each lane.
- Signed 16-bit greater-than comparison produces −1 where the left lane exceeds the right, and 0 otherwise.
- Bitwise AND and and-not operate across all 128 bits.
- 16-bit wrapping absolute value negates negative lanes, wrapping −32768 in two's complement.
- Constant arithmetic right shift preserves each lane's sign (for example, −3 shifted right by 1 produces −2). The shift count must be less than the element width.
- Fixed shuffle selects each result lane from its inputs by constant index; every index must name a valid lane in those inputs.
- Widening an unsigned byte to a signed 16-bit lane preserves its value.
- In `i32x16::dot_add_u8_i8_x64`, result lane `k` adds four products to accumulator lane `k` modulo 2³². The products pair unsigned and signed bytes at matching indices `4*k` through `4*k+3`. Each multiplication preserves the full signed product.
- Saturating narrowing from signed 16-bit values to unsigned bytes clamps values below 0 to 0, values above 255 to 255, and maps values in between directly to the matching byte.
- A constant vector places its declared value in each lane.

## Memory and realization

A load borrows the elements it reads, and a store requires an exclusive borrow over every element it writes. Each memory operation touches only its declared extent, even at a buffer edge: code can load or store four pixel bytes in a four-byte row regardless of physical vector register width. Aligned instructions require proven alignment; lane operations themselves need no special alignment.

The compiler checks types, arithmetic policies, lane indexes, CPU-feature obligations, and access bounds. Psi preserves lane order and element semantics, while the native compiler selects target instructions under the target row's [CPU feature policy](../build/configuration.md#target-cpu-feature-policies) and obeys target register-preservation rules. Dependent operations can share a physical vector register.

The SIMD library implements each operation as a checked `asm` region over typed array places. Packed instructions such as `vpaddw` are checked assembly-catalog entries whose CPU-extension requirements follow [CPU-feature obligations](assembly.md#cpu-feature-obligations): each optional instruction carries a guarded `Trap` route on `!|<isa>|::cpu_supports(|<isa>|::Feature::<Extension>)`, discharged by `requires`, a runtime `transition` on `|<isa>|::cpu_supports(...)`, or a `Guaranteed` Build target feature policy. Library machines compose them into higher-level routines such as widening four bytes or transposing a small matrix. The codec owns transform coefficients, rounding, pixel locations, and the output contract.
