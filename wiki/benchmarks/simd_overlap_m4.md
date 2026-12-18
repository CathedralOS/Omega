# Overlapping NEON map tails on Apple M4

A 501-byte add used to finish with three 16-byte vectors and five scalar stores after the first 448 bytes. [PR #21932](https://github.com/CathedralOS/Omega/pull/21932) instead writes bytes 437 through 500 with the same 64-byte body. The first eleven stores repeat identical work. The last store ends exactly at the bound.

The [selector](../../source-rust/subsystems/compiler/psi-to-code/representations/selected-instructions/analyses/src/auto_vectorize/unroll.rs) uses this exit only for a runtime map with a pure lane expression, a single store and proved disjoint inputs. The exit is reachable only after a complete group, so subtracting its width cannot move before the original start. A partial group re-enters the distance guard with exactly one group remaining. The next exit sees the end. A shorter range can use the same rule with one vector. Below one vector the original scalar loop handles every lane.

The signed MAC reads the previous output. Repeating a lane would add its product twice, so it keeps the [existing cleanup](simd_widening_m4.md). Reductions also keep their original iteration counts.

## Matched calls

The control came from `3cc38bcdd54`. The first overlap trial took 44.13 median cycles for runtime byte scale-add at 251 over 80 rounds, against 48.14 for the control and 41.15 for Clang. Its main loop still formed a source address before loading a Q register. Counting elements in the four-vector byte-to-word body lets the load use that offset directly. The resulting scale-add also inlined into its wrapper, so the measured change includes both effects.

The table reports median process cycles per call over 240 rounds after 18 warmups on a shared M4. Each interval ran 12,000 indirect calls with hot buffers. The driver rotated the six library orders, read `ri_cycles` with `proc_pid_rusage` and compared full output pages after each round. Apple Clang 21.0.0 used `-O3 -ffp-contract=off` with disjoint pointers. Both Omega builds used the same source and Build plan. The i32 map multiplies each input by a runtime factor and adds a runtime bias with wrapping arithmetic. The float map uses separate multiply and add. These are fresh measurements using reconstructed kernels. Small differences between runs can reflect host activity or code alignment.

| Map | Count | Before | After | Clang | After p10–p90 |
|---|---:|---:|---:|---:|---:|
| u8 → i32 scale-add | runtime 251 | 50.12 | 41.50 | 42.12 | 41.49–41.52 |
| u8 → i32 scale-add | runtime 256 | 43.12 | 41.47 | 39.14 | 41.46–41.48 |
| i16 → i32 MAC | runtime 251 | 52.14 | 52.10 | 51.20 | 51.64–52.34 |
| i16 → i32 MAC | runtime 256 | 45.52 | 45.53 | 48.37 | 45.45–45.76 |
| u8 add | runtime 501 | 32.13 | 26.13 | 30.12 | 26.12–26.13 |
| u8 XOR | runtime 501 | 32.13 | 23.14 | 29.64 | 23.11–23.19 |
| i32 multiply-add | runtime 251 | 44.13 | 39.12 | 36.12 | 39.11–39.14 |
| i32 multiply-add | runtime 256 | 39.13 | 39.12 | 36.00 | 38.14–39.14 |
| i16 add | runtime 251 | 30.12 | 23.13 | 28.04 | 23.06–23.23 |
| i16 add | runtime 256 | 25.11 | 23.22 | 23.02 | 22.85–24.26 |
| f32 scale-add | runtime 251 | 45.13 | 38.13 | 36.41 | 38.12–39.13 |
| f32 scale-add | runtime 256 | 40.12 | 39.12 | 35.64 | 38.12–39.14 |
| u8 → i32 scale-add | fixed 256 | 43.12 | 41.51 | 41.23 | 41.50–41.53 |
| i16 → i32 MAC | fixed 256 | 45.57 | 45.58 | 48.37 | 45.47–45.95 |

## Repeat after rebasing

The rebuilt candidate produced a byte-identical library (SHA-256 `9a10fb541e9ea2aec20783ff95c2081ce990b46410b89a82ce4b4b5b00d97670`). The second 240-round run kept byte add and XOR ahead of Clang. Scale-add at 251 stayed at 41.50 cycles while Clang moved from 42.12 to 40.13. The runs establish an improvement against Omega's control, but no consistent lead over Clang on that kernel. The signed MAC at 251, i32 multiply-add and f32 scale-add still took more cycles than Clang.

| Map | Count | Before | After | Clang | After p10–p90 |
|---|---:|---:|---:|---:|---:|
| u8 → i32 scale-add | runtime 251 | 50.12 | 41.50 | 40.13 | 41.49–41.51 |
| u8 → i32 scale-add | runtime 256 | 45.13 | 41.47 | 38.12 | 41.46–41.49 |
| i16 → i32 MAC | runtime 251 | 51.77 | 52.14 | 51.27 | 51.83–52.39 |
| i16 → i32 MAC | runtime 256 | 45.48 | 45.51 | 48.37 | 45.45–45.71 |
| u8 add | runtime 501 | 32.63 | 23.15 | 29.56 | 23.12–23.26 |
| u8 XOR | runtime 501 | 32.14 | 23.15 | 29.58 | 23.12–23.23 |
| i32 multiply-add | runtime 251 | 44.14 | 38.15 | 35.64 | 38.12–39.14 |
| i32 multiply-add | runtime 256 | 39.15 | 39.12 | 36.16 | 38.13–39.15 |
| i16 add | runtime 251 | 30.14 | 23.13 | 28.00 | 23.06–23.25 |
| i16 add | runtime 256 | 24.80 | 23.13 | 22.80 | 22.83–24.17 |
| f32 scale-add | runtime 251 | 45.13 | 39.12 | 37.34 | 38.12–39.14 |
| f32 scale-add | runtime 256 | 39.13 | 38.13 | 35.66 | 38.12–38.62 |
| u8 → i32 scale-add | fixed 256 | 43.13 | 41.51 | 41.23 | 41.50–41.53 |
| i16 → i32 MAC | fixed 256 | 45.53 | 45.55 | 48.38 | 45.46–45.87 |

## Instructions

The control used these two instructions at the start of the 16-element scale-add body.

```asm
add x11, x7, x9, lsl #2
ldr q3, [x11]
```

The candidate uses the following body and exit from `otool -tvV`. At 251 the first 15 trips produce 240 results. The subtraction sets the last start to 235. Re-entering the guard rebuilds both input and output bases for that start.

```asm
ldr	q3, [x6, x8]
ushll.8h	v2, v3, #0x0
ushll2.8h	v3, v3, #0x0
sshll.4s	v6, v2, #0x0
sshll2.4s	v5, v2, #0x0
sshll.4s	v2, v3, #0x0
sshll2.4s	v3, v3, #0x0
mov.16b	v4, v1
mla.4s	v4, v6, v0
mov.16b	v6, v1
mla.4s	v6, v5, v0
mov.16b	v5, v1
mla.4s	v5, v2, v0
mov.16b	v2, v1
mla.4s	v2, v3, v0
add	x10, x7, x8, lsl #2
stp	q4, q6, [x10]
stp	q5, q2, [x10, #0x20]
add	x8, x8, #0x10
cmp	x8, x9
b.lo	0x1000002a0
add	x5, x5, x8
cmp	x5, x2
b.hs	0x100000344
sub	x5, x2, #0x10
b	0x100000278
```

Clang uses a post-indexed Q load and four table lookups to expand bytes. It checks the remainder after its main loop. Its signed MAC uses a larger straight-line sequence of paired transfers and SMLAL/SMLAL2 instructions.

## Checks

The guard-page driver placed buffers at each edge of a writable page between inaccessible pages. It checked every runtime count from zero through capacity plus one and the maximum u64. Each valid end touched the guard boundary in the right-aligned run. Invalid counts must leave the output unchanged. The driver compared all bytes including unused storage with the Clang implementation.

The registered widening fixture exercises nonzero starts, overflowing arithmetic, repeated inputs, destination reads and untouched guards. Run it from the repository root.

```sh
mbx test --release -p selected-instruction-analyses -p isa-aarch64 -p target-aarch64 --lib
omega build --every-validator --compare-tests source-rust/subsystems/compiler/psi-to-code/representations/selected-instructions/analyses/tests/fixtures/widening/positive/counted_maps/build.omg
```
