# Epsilon compiler

[Epsilon](../README.md) · [Interpreter](../language/README.md) · [Next language — Omega](../../omega/)

Start at [entry.delta](entry.delta) and follow [compilation.delta](compilation.delta). The [assembly list](compiler.parts) gives the exact order of shared and compiler sources.

| Question | Where to look |
| --- | --- |
| Which names and types are valid? | [Shared checker](../language/checking/) and [records](../language/representations/) |
| How is an expression lowered? | [Pure functions](pure/) or [storage and effects](storage/) |
| How are case values and transitions represented? | [Enums](enums/) |
| How is the Delta text produced? | [Emission](emission/) |
| What runs alongside the generated program? | [Runtime](runtime/) |

## Lowering

The compiler is written in Delta. It checks Epsilon source and emits a Delta
module. The compiler reports either `compiled` for its pure calling convention
or `compiled-storage` for programs that need storage and effects. A refusal
reports its class and source offset. [Compiler entry](entry.delta)

After checking, the compiler builds the same source-coordinate index that
the interpreter uses for resolved references. Lowering retrieves local, field,
callable and control facts from the bucket for each source start. The lookup
still checks the expression kind and both span endpoints. A field and its
receiver can start at the same byte. [Reference lookup](../language/execution/references/lookup.delta)

Generated Delta repeats local names at every use. The bootstrap compiler
keeps those names short so a construction request can carry both compiler
code and the approved deployment within Delta's source budget. A local's
declaration start identifies it even when a nested state has a parameter
with the same spelling. The encoder writes that byte offset in base 62
(`0–9`, `A–Z`, `a–z`) after a role prefix. Source spans, diagnostic
positions and integer literals keep their decimal encoding.

For example, a parameter declared at byte 62 becomes `a10` and its storage
home is `ha10`. The same offset can name an expression value (`v10`),
place (`p10`), scalar (`x10`), store (`s10`) and output (`o10`).
Statement stores and outputs use `u` and `w`. The terminal pattern binds
`z` only in its own arm. All these names are private to the emitted code.
[Name encoder](emission/emission.delta) · [Stored expression templates](emission/pool.delta)

The compiler lifts each nested state into a private Delta function. Both
calling conventions use `st_` followed by the state's declaration start in
base 62. Two machines can each declare a state named `step` because those
declarations start at different bytes in the checked source. Definitions
and transfers share [one encoder](pure/calls.delta). The original name remains
available to the checker for diagnostics.

Stored programs emit one Delta selector for each closed enum. Its name
uses `tag_` and the source coordinate of the enum name. Every transition on
that enum passes its evaluated value to the same selector. The selector
checks both ends of each case span and accepts a sparse zero only for the
first case of the matching owner. The transition retains its arm order and
diagnostic coordinate. Payload cases use their separate binding path.
[Stored enum tests](../../../tests/bootstrap/independent/epsilon/storage/stored_enum_selectors.epsilon)

Stored machines use fixed names for the input store (`e_i`), current
store (`e_s`), output (`e_o`), receiver (`e_r`) and allocation floor
(`e_f`).
The underscore separates these names from the base-62 local names. Keeping
the repeated signatures short leaves room for the complete CLI inventory,
including test files needed only while replaying supplier Builds.

The compiler passes read-only records and arrays by value. Their immutable
children are shared, so copying a record into a local preserves the snapshot
even if a later call changes the original. A binding needs a storage slot
when a statement writes through it, a method uses it as a receiver, or a
slice borrows its array. For example, a view of `local.bytes` must observe
a later write to `local.bytes[2]`. The [binding walk](storage/binding_writes.delta)
checks the whole machine, including nested states, and tracks the declaration
behind each reference so equally named parameters stay independent.

A stored record emits one private function per field. Its name starts with
`fld_` and encodes the member's declaration start in base 62. It returns
the declared type and a path within the checked record. The emitter numbers
fields in declaration order. Each base-four digit selects one of four
children, starting with the least significant digit of the encoded path.
For example, the fifth field of a five-field record follows child one,
then child zero. Unwritten branches share a typed zero default. A write
copies only that path. Each access supplies its own base, storage and
effects. A nested path binds its last descriptor to `e_t`
so the projected place and its last step share the same type.
[Stored field tests](../../../tests/bootstrap/independent/epsilon/storage/stored_field_paths.epsilon)

Field evaluation binds the value, place, store and output as `f_v`, `f_p`,
`f_s` and `f_o`. A successful case test ignores payloads under `e_p`, and an
unexpected nonempty tail binds `q_e` and `q_r`. Those fixed names stay local
to their match or let.

Nested bindings keep the source coordinate in base 62. A parameter store
uses `bs_`, an arm's store and payloads use `as_` and `ap_`, and each
payload's value, rest and updated store use `pv_`, `pr_` and `ps_`.

The storage runtime also appears in every generated expression that can
continue or stop. Its private `stepV`, `stepI`, `stepE` and
`stepP` helpers return `NextV`, `NextI`, `NextE` or `NextP` when execution
can continue. The matching `Stop` variant carries the entire terminal outcome.
The checked store uses `checkV`, a bound integer uses `stepB`, a bound view or
array `.len` uses `stepL`, a checked pure scalar outcome uses `stepC`, a direct
static place scalar read uses `readI`, a direct immutable record scalar field
uses `fldI`, and a direct-base scalar index read uses `idxI`. Delta
parentheses delimit tokens, so the emitter omits whitespace beside them
in these repeated patterns. This saves space in the construction profile
without changing the operands or the order of the arms. The compiler and
its linked storage runtime must agree on these names.
[Step types](runtime/storage_values.delta) · [Step functions](runtime/storage_effects.delta)

A view parameter carries its backing descriptor directly into an indexed
read. The index follows the same rules as a scalar operand. Literals supply
the integer directly, immutable bindings keep their integer tag check, and
other expressions run with the store and output left by the base. The index
operation checks bounds and reads live storage after any index effects.
[Stored indexing tests](../../../tests/bootstrap/independent/epsilon/storage/stored_index_operands.epsilon)

The [stored array runtime](runtime/fast_arrays.delta) checks a subscript
against the logical element count before mapping it to a sparse tree.
An aggregate occupies one leaf. A scalar leaf holds eight signed 32-bit
integers or 56 bytes. Each of its eight words can hold seven bytes without
setting the sign bit. A write replaces the selected word and the path to
its page. A saved array value still sees the previous page, while a view
of a place reads the updated root. Unwritten elements read as typed zeros.

## Assemble and run a program

`compiler.parts` lists the complete compiler source in order. Paths are relative
to this directory. Each line contributes the named file's exact bytes. An empty
line contributes one LF. The checker files under `../language/` are checked
against the interpreter's source manifest. [Compiler source list](compiler.parts)

The two program lists specify the declarations, implementation and entry for
each calling convention. A materializer inserts the emitted Delta module at
`@module` and appends the standard entry files following `@entry`. A diagnostic
test may replace that final section to probe a particular machine directly.
Replay a saved module with the runtime from its compiler revision.
[Pure program](runtime/pure.parts) · [Stored program](runtime/storage.parts)

A machine keeps its mutable parameter storage across state transfers. The
compiler records the next root identifier after allocating those parameters.
A state with ordinary value arguments calls `rel_since` to release every root
allocated since that point, returning the existing store untouched when no newer
roots exist. A view argument can borrow a local array, so transfers into a state
with view parameters pass only those view arguments to `epsilon_compiled_retain_state`
(which likewise returns the store untouched when no newer roots exist) and leave
non-view scalar arguments on the direct/unboxed path.
Returning from the machine releases its parameter storage as well.

On Linux x86-64, run this from the repository root with a complete Epsilon
program in `program.epsilon`. It builds both native tools from the seed. The
only host code in `build_delta` frames a source byte count and appends the
bound support section. Both compilations run in the source-built tools.
[Cold construction](../../../tests/bootstrap/linux_x86_64/README.md)

```bash
set -euo pipefail
out=$(mktemp -d)
tests/bootstrap/linux_x86_64/bootstrap --delta . "$out/host"
omega build --build-dir "$out/composition" tests/bootstrap/independent/epsilon/composition_cli/build.omg
parts="$out/composition/omega-program"
support=bootstrap/delta/compiler/support
awk '$1 == "member" {print $3}' "$support/support.gamma.sources" |
    while read -r name; do cat "$support/$name"; done > "$out/support.gamma"

build_delta() {
    size=$(wc -c < "$1")
    printf 'DCREQ\001\000\000\001\000\000\000' > "$out/header"
    printf "\\%03o\\%03o\\%03o\\%03o" \
        $((size & 255)) $(((size >> 8) & 255)) $(((size >> 16) & 255)) $(((size >> 24) & 255)) |
        xargs printf >> "$out/header"
    cat "$out/header" "$1" "$out/support.gamma" | "$out/host/program" > "$2.gamma"
    "$out/host/gamma-compiler" < "$2.gamma" > "$2"
    chmod +x "$2"
}

"$parts" compiler > "$out/compiler.delta"
build_delta "$out/compiler.delta" "$out/epsilon-compiler"
"$out/epsilon-compiler" < program.epsilon > "$out/module.observation"
"$parts" program < "$out/module.observation" > "$out/program.delta"
build_delta "$out/program.delta" "$out/program"
"$out/program" < /dev/null | od -An -tu1
```

For example, this `program.epsilon` writes byte 90 and exits with code 42.
The resulting observation bytes are `0 42 0 0 0 90`.

```epsilon
boundary trait Console {
    machine exit_process(return_code: i32) -> never;
    machine write_byte(value: i32);
    machine read_byte() -> i32;
    machine write_line(text: @[u8]);
}
data Main { console: Console; }
machine Main::main(@mutable self) {
    self.console.write_byte(90);
    self.console.exit_process(42);
}
```

The final Delta `main` receives the program's stdin bytes. A stored program
enters the compiler-generated `epsilon_compiled_entry`, which initializes
the checked `Main` receiver and calls the authored `Main::main`. In the pure
profile an empty receiver body compiles as a resultless function. Its entry
invokes that function and encodes the outcome. Both profiles publish the same
Epsilon exit and trap observations. [Stored entry generation](entry.delta) ·
[Pure entry](runtime/pure_entry.delta) · [Delta process entry](runtime/main.delta)

Compiled `Console.write_byte` appends a checked byte to the output rope.
After 256 output bytes, the console shares the 256 possible singleton
leaves. After 65,536 bytes it also shares the possible two-byte sequences.
The first byte of each pair remains visible to an exit or trap. The next
byte replaces that last append with a shared pair unless a line write has
extended the output in between. This halves the number of concatenation
nodes retained for long runs of byte writes. Advancing the input cursor
preserves the tables and any unmatched byte. Existing views still refer
to the sealed input at their original offsets.
[Compiled console](runtime/console.delta)

Compiled `Console.write_line` evaluates its argument, then reads the view
from the resulting store. It uses the interpreter's byte loop for literal
and borrowed views and appends one LF, including for an empty view.
[Shared Console output](../language/execution/console/output.delta) ·
[Literal and borrowed-view test](../../../tests/bootstrap/independent/epsilon/programs/console_lines.epsilon)

Large deployment literals used to allocate a fresh leaf per byte and form
a left-deep rope. A publisher that indexes each byte from the root can
therefore traverse a quadratic number of nodes. String lowering now copies
Delta-compatible source spans with the pool's balanced range encoder and
shares its ASCII leaves. It combines equal-sized groups of spans and
printable hexadecimal escapes inside each quoted run. A second level joins
quoted runs and binary `bytes_single` expressions in source order. Both
levels have logarithmic depth. The compiled and interpreted controls compare
all 256 byte values and mixed runs.
[String lowering](emission/text.delta)

A machine or state taking a read-only view carries its descriptor directly
through transfers and statement continuations. The descriptor still names its
original backing. Integer parameters and local integers travel by value when
the machine and its states never assign to that binding. A local initializer
runs once. Its output and store flow into the next statement. Reassigned
integers and aggregate parameters keep their own storage. A call or state
transfer can forward an immutable integer value directly.
[Forwarding and trap controls](../../../tests/bootstrap/independent/epsilon/values/forwarded_arguments.epsilon)

In a stored binary operator or scalar transition, the compiler emits a total
scalar literal directly wherever the continuation reads the integer. A literal
on the right keeps the store and output produced by the left operand. A
computed operand still runs once, even when several guards read its value.
When a binary operator or a scalar transition reads an immutable scalar binding,
`stepB` checks its integer tag. `NextB` carries just the scalar. Its continuation
uses the current store and output names, including any changes made by the
left operand. Other shapes stop at the read coordinate. Reassigned integers
read their storage home through `stepI`, which applies the same tag check
and forwards the store and output from the evaluated expression.
For addition, subtraction and multiplication, both calling conventions emit
a direct call to the operation’s checked helper. Two signed 32-bit operands produce a
result that fits in Delta's signed 64-bit integer. The shared i32 check runs
after each operation, before a later operand can produce any effects.

Once both operands have succeeded, bitwise operators and wrapping addition
always return an integer. Both calling conventions use that integer directly.
The stored convention carries forward the store and output from the right
operand. A trap in either operand still stops evaluation.

The six integer comparisons lower directly to Delta equality and signed
ordering. Both operands run in source order, including when the comparison
uses reversed values to express `>` or `<=`. A trapping operand preserves
the output produced before it. Two-arm boolean transitions and short-circuit
`&&`/`||` chains branch directly on unboxed comparison results (up to a bounded
nesting depth so generated Delta stays within Gamma's lexical nesting limit),
skipping redundant boolean tag checks on statically boolean operands while
preserving `Trap 7` on non-boolean values. Direct immutable local reads of
`.len` and record fields bypass `EpsilonEvaluatorValue` boxing and `stepV`.
Static-place assignments match `epsilon_runtime_write` directly (bypassing
`EpsilonEvaluatorResultless` and `stepE`), unbox direct-local and scalar
right-hand sides (as do `let` initializers), and project static-base array
element places after an explicit `Trap 6` bounds check without reading the
previous element first.
[Comparison controls](../../../tests/bootstrap/independent/epsilon/storage/stored_binary_operands.epsilon)

On the forwarding control the stored module shrank from 17,504 to 15,384
bytes. The seed evaluator and both compiled versions preserve output produced
before a later argument traps.
[Storage and live-view tests](../../../tests/bootstrap/independent/epsilon/storage/storage_main.epsilon)
