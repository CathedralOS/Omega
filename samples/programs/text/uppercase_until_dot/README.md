# uppercase_until_dot

Uppercase ASCII a..z until a dot or EOF; exit with the emitted byte count.

This `CANONICALIZE-SCALAR-RANGE-CONTRACTS` customer preserves the original
`7a9a7b8287e6` `stop_at_dot_or_classify.value: i32 [0..=255]` as an ordinary
`requires` clause. Matching the standard library's `ByteRead::Byte` establishes
its containing-data predicate and supplies both bounds on the exact payload
snapshot before the helper call. `Wrapping` on sums/counts is separate from
this byte-input obligation. EOF and a zero byte remain distinct.

`cases.json` pins 9 finite raw-byte input/output cases, including every
authored `INPUT-GRID` vector and byte-boundary checks. Hex strings represent
bytes, without newline insertion or text encoding. Each case records the exact
exit, stdout and stderr. The range-edge case passes bytes 0x60 and 0x7B through, converts 0x61 and
0x7A, and emits nothing from the dot or its suffix. The default `input.txt`
is empty and exits zero.

After ordinary package review, run the default case from the repository root:

```sh
omega run samples/cli/text/uppercase_until_dot/main.omg < samples/cli/text/uppercase_until_dot/input.txt
```

To compare the default input on the published native program and the Psi interpreter, run
`./target/release/xtask sample-gate --filter samples/cli/text/uppercase_until_dot` from the repository root.

The sample gate reads `input.txt` and the expected output files. To qualify
the cases in `cases.json`, feed each decoded input to both engines and check
each exit, stdout and stderr against its recorded values.
