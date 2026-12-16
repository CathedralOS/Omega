# A normal result cannot acquire another type application's contract

Only the ensured application changes from `choose<u32>` to `choose<u64>`;
the actual call and runtime oracle remain unchanged. Both frozen R23 and R24
refuse this exact ensures. R24's matching positive passes both Psi interpretation and the compiled executable check.

[Failing input](main.omg) · [Expected diagnostic](expected.txt)
