# Deferred primitive initialization

A deferred wrapping integer receives 10 and a compound addition of 60.
The same program zero-initializes a nested record whose retry count is bounded
by 3. Its entry checks the integer is 70 and both nested fields are zero.
A wrong result traps.

Run the program with `mbx xtask sample-gate --filter samples/cli/probes/deferred_init_gated`.
