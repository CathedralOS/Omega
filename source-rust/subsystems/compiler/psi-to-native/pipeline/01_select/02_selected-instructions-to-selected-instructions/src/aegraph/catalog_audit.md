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
