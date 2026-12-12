# Output placement and the generated scalar matrix

The [first comparison](byte_measurements.md) found unresolved placement costs even when the chosen graph reached the minimum. An external input can still occupy the register needed by a result. Reading that input first can avoid a temporary. The legal ordering depends on the particular values and on their original last uses.

## Workloads

Keep application builds and generated cases separate. Never count a generated case as a checked application. Each architecture has its own independent count of complete graph keys. Previously observed gaps stay visible until a cheaper legal schedule or a lower bound resolves them.

Use six independent arithmetic slots drawn from wrapping addition, subtraction, multiplication, bitwise AND, OR and XOR. Feed the result into a fork with shift or product alternatives, rejoin it and reuse an earlier value. Vary which intermediates escape and whether the result is needed in multiple destinations. Count each combination once before structural deduplication. Vary neither register names nor arbitrary literals to inflate the total.

Keep the existing million-graph, coverage, optimality and excess-byte thresholds for each architecture. Check the generated program's demanded results independently. Record the full input count, distinct keys, keys with alternatives, search skips, misses and semantic mismatches. No application-wide result follows from the generated cases alone.
