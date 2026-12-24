# Quantized transformer block

Four tokens with four channels cross both boundaries of a 2 × 2 output
tile. All matrices use row-major storage. The multiplication kernels
consume the right operand transposed so both dot product inputs are
contiguous.

The input and projection weights are signed bytes with zero point 0
and scale 1/4 each. The query, key and value projections accumulate in
i32 and rescale by 1/16. The head computes softmax(Q Kᵀ / 2) V, adds
the dequantized input, and applies per-token LayerNorm (population
variance, epsilon 0.00001, unit gain and zero bias) followed by the
tanh approximation to GELU.

Run from the repository root with
`./target/release/xtask sample-gate --filter samples/programs/scientific/quantized_transformer_block --no-cache`.

The reference arrays in `main.omg` come from independent double-precision
dot products, direct exponentials and tanh. Each of the 48 probabilities,
context elements and outputs must agree within 0.00001 absolute error.
A separate row with two maxima at 1000 checks overflow resistance and
a constant row checks the zero-variance path.
