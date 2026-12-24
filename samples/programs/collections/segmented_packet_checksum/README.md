# Segmented packet checksum

A packet holds four borrowed segments as `Missing` or `Bytes` cases. A rolling
base-31 checksum consumes their bytes in order without copying or flattening the
backing storage. Nested state loops visit the segments and their live windows.

The sample exits 0 with empty stdout and stderr when its checks pass.
The borrowed windows contain [1, 2], [], and [3, 4, 5], in that order.
Folding them yields 986115;
missing and empty segments add nothing, an empty packet yields zero, a second
read yields the same result, and the sequence and adjacent sentinel bytes remain
unchanged. Arithmetic is explicitly modulo 2^32, not cryptographic integrity.

Run from the repository root:

```sh
omega run samples/cli/collections/segmented_packet_checksum/main.omg
```

To compare the published native program with the interpreter, run
`./target/release/xtask sample-gate --filter samples/cli/collections/segmented_packet_checksum` from the repository root.

The complete sample exits 0 natively and in Terminal execution. It exercises
typed case-path retirement, descriptor-aware residual cleanup and recursive zero
initialization without flattening the packet or copying its borrowed bytes.
