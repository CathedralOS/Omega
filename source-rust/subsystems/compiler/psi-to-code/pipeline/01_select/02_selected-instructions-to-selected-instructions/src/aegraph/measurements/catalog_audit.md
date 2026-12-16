# Auditing selected forms

The pure expression benchmark cannot see alternatives excluded before expression extraction. One example was a signed indexed load on Arm64. The target declared indexed loads and the address fold knew when every user sign-extended the loaded value. Only x86-64 combined them. Arm64 now selects LDRSB, LDRSH or LDRSW directly when all uses agree on the loaded width. Mismatched extensions, other readers, successor arguments and multiple definitions prevent this rewrite. An unscaled or naturally scaled register index with zero displacement is required. The [Arm A64 instruction reference](https://documentation-service.arm.com/static/67e40f3398aa3c3b6eea6a85#page=537) gives the signed register-offset encodings.

## Reproduce the inventory

Run `mbx test -p selected-instructions-to-selected-instructions --features dag-bytes --lib byte_cost::catalog::hosted_catalog -- --nocapture` with closed stdin and a bounded timeout. Set `OMEGA_DAG_CATALOG=1` to include each tab-separated form and the vocabulary members absent on each target. Capture the inventory test alone so parallel test progress cannot interrupt a row. Use the broader filter `byte_cost::catalog` without the trace to run all probes. Each form lists target, semantic, constraint, family, variant, applicability, size knowledge, memory, barrier, trap and encoded effects.

At `5d7e814d4207` the shared vocabulary contained 904 semantic kinds. Each target exposes a subset. One kind can have many constraints, particularly at ABI boundaries. Each declaration is a semantic and constraint pair. The memory column counts declarations with a memory effect.

| Target | Kinds present | Declarations | Memory | Alternatives |
|---|---:|---:|---:|---:|
| linux_x86_64 | 878 | 1,817 | 301 | 1,830 |
| macos_x86_64 | 878 | 1,803 | 301 | 1,816 |
| windows_x86_64 | 875 | 1,180 | 299 | 1,193 |
| linux_arm64 | 776 | 3,524 | 245 | 3,524 |
| macos_arm64 | 777 | 3,511 | 245 | 3,511 |
| windows_arm64 | 773 | 3,507 | 243 | 3,507 |

The census checks the declared roster. An absent semantic may be target-specific. A present declaration can still omit a legal mode, as the signed load demonstrates. Its signed bit lives in the instruction payload and does not change these totals.

## What the tests establish

- For each hosted x86-64 target, exact and wrapping subtraction and multiplication have four alias variants apiece. The byte scorer evaluates applicability on the physical binding and requires one baseline. The test tries every variant on equal, distinct and overlapping registers and checks the accepted encoding length and effects.
- MOV of zero preserves flags. The optional XOR form is shorter and clobbers flags. Encoding probes check low and high registers and reject a nonzero constant. The post-allocation tests in `mbx test -p selected-instructions-to-bound-framed-machine --lib post_allocation::optimization` check live flags through successors and loops. The fixed-register baseline has neither opt-in nor live-after evidence.
- Indexed memory tests exercise 420 combinations per hosted target across widths, signedness, scales, stores and displacement boundaries. The Arm64 encoder tests additionally check exact words and reject every single-bit change. Run `mbx test -p isa-aarch64 --lib indexed_load_and_store` and `mbx test -p selected-instructions-to-selected-instructions --lib signed_indexed_load`.

The probes cover the conditional variants and this family of memory forms. They do not establish completeness of the instruction set, independent correctness of every unconditional declaration, or minimum cost across allocation, spills, memory scheduling and final layout. The historical pure-expression denominator is unchanged.

## Independent shifted-register inventory

The selector missed a one-word Arm64 product. For example, multiplying by −7 can use `SUB X2, X0, X0, LSL #3`. A replay over just the supplied alternatives could certify a more expensive solution. The Rust and Omega rewrite rules now add this choice for each multiplier of the form `1 − 2^k`, for shifts 1 through 63. Both operations are equivalent modulo 2^64 because subtraction distributes over the product. At shift 63, adding and subtracting the shifted input give the same result. The inventory requires both encodings even when either one achieves the minimum.

The [independent test](../bytes/byte_cost/catalog/shifted.rs) enumerates legal words from source expressions. Its expected sets use fixed fields for Arm64 shifted registers and x86-64 LEA with a scale, index and base. Neither the production matcher nor encoder contributes to those sets. The test then saturates the inputs and compares the resulting shifted forms as an unordered multiset. It verifies the four bytes, price, ordered registers, absence of flag writes, memory effects, barriers, traps, calls and cleanup at a fixed low-register binding. A negative control deletes one tied alternative. Others flip each bit of a word or change only its price.

| Per hosted target | Inputs | Arm64 forms | x86-64 forms |
|---|---:|---:|---:|
| Add, subtract, AND, OR and XOR with three shift directions and 63 nonzero counts | 945 | 945 | 3 |
| Product by a scalar constant, including six controls outside the family | 131 | 126 | 3 |

Run `timeout 240 mbx test -p selected-instructions-to-selected-instructions --features dag-bytes --lib aegraph::byte_cost::catalog::shifted -- --nocapture --test-threads=1 < /dev/null`. Run the same command with filter `arm64_products_by_one_minus` to check actual selection for both operand orders at shifts 1 through 62. The shift-63 tie has no required winner. Run `timeout 240 omega build --compare-tests source/subsystems/compiler/psi-to-code/pipeline/01_select/02_selected-instructions-to-selected-instructions/aegraph/rewrites/build.omg < /dev/null` for the Omega rewrite test.

This covers shifted-register alternatives for the generated expressions under baseline target capabilities. It leaves all other instruction families, arbitrary register bindings, graph extraction and whole-program optimality open. On captured graphs the [replay checks](../bytes/byte_replay/identity.rs) require the shifted opcodes, directions and prices to be legal. They compare left-shifted addition and subtraction on repeated operands with other available single-input affine expressions. They cannot recover an absent expression from a historical capture.
