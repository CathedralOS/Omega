# Alpha bootstrap ISA

Build a standalone program with the Rust compiler and run the resulting raw
tape in the [reference machine](../../../../../../tests/bootstrap/interpreted/alpha/reference/alpha_ref.py).

```sh
omega build --target alpha_bootstrap --build-dir /tmp/alpha-out example.omg
python3 tests/bootstrap/interpreted/alpha/reference/alpha_ref.py /tmp/alpha-out/omega-program.tape
```

The tape starts at byte zero and contains absolute byte offsets. It has no
executable header or seed. The [machine specification](../../../../../../bootstrap/alpha/SEMANTICS.md)
defines the bytecode and the seed loader's size limit.

## Follow a function

The [register driver](../../driver/register/alpha.rs) takes the same admitted
operations as other targets. It calls these stages for each reachable function.

1. [Selection](selection.rs) chooses Alpha instructions and marks direct calls,
   copies and branches. [Operand access](selection/operands.rs) describes the
   values read and written and the edges between blocks.
2. [Register allocation](../../driver/register/allocation.rs) applies the
   shared interference analysis and register assignment to the
   [Alpha register model](../register-environment/src/alpha.rs).
3. [Encoding](encoding.rs) resolves register assignments and caller saves,
   elides redundant moves and patches addresses after all bodies are placed.

R0 carries the result. R1 is the frame base and R2 holds the word stride.
The allocator uses R16 through R127. Parallel copies use a separate temporary
bank starting at R128. Locals and caller saves grow up from the seed's initial
stack pointer, while Alpha return addresses grow down.

## Current coverage

The entry takes no arguments and returns unit. Functions support Boolean and
fixed-width integer values up to 64 bits, primitive locals, control flow,
direct calls, returns and traps. Calls and simultaneous live values must fit
the register bank. The driver reports unsupported operations before publishing
a file. Limits include structural values, saturation, unsigned 64-bit division
and remainder, foreign or indirect calls, runtime services and spilling under
register pressure. A full compiler build requires more than this scalar subset.
