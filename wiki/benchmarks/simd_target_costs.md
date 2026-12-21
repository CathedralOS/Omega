# SIMD costs by deployment target

The old selector priced an i32 vector multiply at three cycles on every
hosted target. Intel Skylake takes ten, AMD Zen 4 takes three, and Arm
lists four for Neoverse V2. The loop selector and expression extractor
now share [one set of profiles](../../source-rust/subsystems/compiler/psi-to-code/representations/selected-instructions/analyses/src/simd_cost/profiles.rs).
These are scheduling inputs. We have no end-to-end timings on these CPUs.

The target describes the architecture and object format, without a CPU model.
Use [Apple M4](simd_unroll_m4.md) for macOS arm64, Neoverse V2 for Linux
and Windows arm64, Zen 4 for all three x86-64 targets, and SiFive P670
(`RISCV64_RVV`, RVV 1.0 `VLEN=128`/`LMUL=1`) for Linux riscv64. Zen 4 preserves
the previous three-cycle multiply assumption for unspecified x86-64 CPUs.
Skylake, Alder Lake-P and N2 are separate comparison profiles. The build
host does not select the deployment profile. No profile grants ISA features.

## Published inputs

Each cell gives latency in cycles / reciprocal throughput in cycles per
independent instruction. For Arm, fractions are the inverse of the guide's
instructions per cycle. For x86, use register inputs, ordinary distinct
operands and immediate shift counts. The VEX arithmetic rates apply to
both XMM and YMM on these cores. The 128-bit scaled x86 loop also uses
legacy SSE forms with tied operands.

| Operation | Skylake | Alder Lake-P | Zen 4 | N2 | V2 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Register copy, 128 bits | 0–1/0.25 | 0–1/0.17 | 0/0.17 | 2/½ | 2/¼ |
| Integer add, subtract, logic | 1/0.33 | 1/0.33 | 1/0.25 | 2/½ | 2/¼ |
| Saturating i16 add, subtract | 1/0.50 | 1/0.50 | 2/0.50 | 2/½ | 2/¼ |
| i16 multiply | 5/0.50 | 5/0.50 | 3/0.50 | 4/1 | 4/½ |
| i32 multiply, SSE PMULLD | 10/1.18 | 10/1.07 | 3/0.50 | — | — |
| i32 multiply, VEX or NEON | 10/1 | 10/1 | 3/0.50 | 4/1 | 4/½ |
| Integer MLA, MLS | two ops | two ops | two ops | 4/1 | 4/½ |
| Immediate shift | 1/0.50 | 1/0.50 | 1/0.50 | 2/1 | 2/½ |
| Saturating narrow or pack | 1/1 | 3/1 | 2/0.50 | 4/1 | 4/½ |
| Widen low | 1/1 | 1/0.50 | 2/0.50 | 2/1 | 2/½ |
| FP add, subtract | 4/0.50 | 2/0.50 | 3/0.50 | 2/½ | 2/¼ |
| FP multiply | 4/0.50 | 4/0.50 | 3/0.50 | 3/½ | 3/¼ |
| FP FMA | 4/0.50 | 4/0.50 | 4/0.50 | 4/½ | 4/¼ |
| Splat i32 from a vector lane, 128 bits | 1/1 | 1/1 | 1/0.33 | 2/½ | 2/¼ |
| Splat i32 from a vector lane, 256 bits | 3/1 | 3/1 | 1/0.50 | — | — |
| Load 128 bits | ≤4/0.50 | ≤4/0.33 | ≤8/0.50 | 6/⅓ | 6/⅓ |
| Store 128 bits | ≤4/1 | ≤4/0.50 | ≤8/1 | 2/½ | 2/½ |
| Load 256 bits | ≤5/0.50 | ≤5/0.33 | ≤9/0.50 | 6/⅔ | 6/⅔ |
| Store 256 bits | ≤4/1 | ≤4/0.50 | ≤9/1 | 2/1 | 2/1 |

On 2026-12-18 UTC we joined the [uops.info instruction list](https://uops.info/csv/instructions.csv)
by row with the [Skylake](https://uops.info/csv/SKL-Measurements.csv),
[Alder Lake-P](https://uops.info/csv/ADL-P-Measurements.csv) and
[Zen 4](https://uops.info/csv/ZEN4-Measurements.csv) tables. Fields 1 and 3
give latency and measured throughput. The [interactive table](https://uops.info/table.html)
has no Raptor Lake column. Alder Lake-P is a proxy only. Use the VEX forms
[VPADDD](https://uops.info/html-instr/VPADDD_XMM_XMM_XMM.html), VPSUBD,
VPAND, VPADDSW, VPSUBSW, [VPMULLW](https://uops.info/html-instr/VPMULLW_XMM_XMM_XMM.html),
[VPMULLD](https://uops.info/html-instr/VPMULLD_XMM_XMM_XMM.html), VPSRAW/D,
VPACKSSDW, VPACKUSWB, VPMOVSXWD, VPMOVZXBW, VADDPS, VSUBPS, VMULPS,
VFMADD231PS, VPBROADCASTD and VMOVDQU. The memory entries use the
memory-data latency bounds. Address dependencies have separate bounds.

The [V2 guide, issue 3.0](https://documentation-service.arm.com/static/668bc0a369e89f01e39c4668?token=)
covers Q transfers in tables 3-13 and 3-14, integer and FP operations in
3-15 and 3-16, and moves in 3-18. The matching [N2 guide, issue 5.0](https://documentation-service.arm.com/static/66880d189082ad344b14c342?token=)
tables are 3-23, 3-25, 3-27, 3-29 and 3-33. Arm transfers use immediate
offsets. A 256-bit transfer uses two Q registers with LDP or STP.
SQXTUN and SQSHRUN saturate. Plain XTN takes only two cycles.
A forwarded accumulator takes one cycle for MLA and two for FMLA.
The graph can depend on any input, so it charges full latency.
The wrapping dot-product loop has a known MLA-to-MLA accumulator edge
and uses one cycle on that edge (V2 table 3-15 and N2 table 3-27, note 1).
Each copy has its own accumulator. Four copies use eight Q loads and no
stores per group. The resulting estimate is 11 quarter cycles on V2
(load issue) and 16 on N2 (MLA issue).
SABD, UABD and ABS use the integer ALU rate. The SADALP and UADALP
pairwise accumulators also forward in one cycle (note 2 in the same tables).
Their full latency is four cycles and they issue twice per cycle on V2,
once per cycle on N2.

A register splat is loop-invariant. Arm DUP from a GPR costs 3/1 on
both cores. Omega's x86 i32 splat uses VMOVQ from a GPR (≤3/1, ≤3/1,
≤5/1 in table order), then VPSHUFD (1/1, 1/0.50, 1/0.33).
It occupies a live register throughout the loop. Charging it again
for each unrolled copy would change the ranking incorrectly.

## From measurements to decisions

The selector charges for copies that survive placement. Arm emits ORR and
x86 emits VMOVAPS (row VMOVAPS_28). Use the longer Intel latency when
move elimination is uncertain. The existing M4 copy estimate stays at 1/1
in quarter-cycle notation. A zero idiom with identical VPXOR inputs has no
input dependency and still consumes a front-end slot.

The expression extractor uses latency / quarter cycles of issue. Round
four times the reciprocal throughput to nearest, so 0.33 and 0.25 both
cost one. Sum both prices for x86 multiply then add, and for the
VPUNPCKHQDQ then VPMOVSXWD sequence that widens the high half.
Arm packs two halves with two narrowing instructions. The loop selector
keeps exact transfer rates until it prices the whole group. The two
Neoverse load/store pipelines and one load-only pipeline share three
transfer slots. Section 4.1 gives eight dispatch slots for V2 and five
for N2. Skylake and Alder Lake-P keep four loop dispatch slots, with
frontend issue widths of four and six respectively. Skylake permits two
loads, one store and three total transfers. Alder Lake-P permits three
loads, two stores and five total transfers.

The [AMD Family 19h Zen 4 Software Optimization Guide, publication 57647](https://www.amd.com/system/files/TechDocs/57647.zip),
as quoted in [LLVM’s Zen 4 scheduling model](https://github.com/llvm/llvm-project/blob/main/llvm/lib/Target/X86/X86ScheduleZnver4.td),
gives six macro-ops per cycle in §2.9.8, three address generation units
in §2.10.2 and three shared memory pipelines in §2.12. The loop model
counts one dispatch slot per instruction. Up to three loads, two loads
plus a store, or two stores fit in one cycle. Loads and stores together
consume at most three transfers per cycle. These are issue bounds.

| Operation | M4 | Linux and Windows arm64 | Old x86-64 | Current x86-64 | Linux riscv64 (RVV 1.0) |
| --- | ---: | ---: | ---: | ---: | ---: |
| Integer add, subtract | 2/1 | 2/1 | 2/2 | 1/1 | 2/2 |
| Integer multiply | 3/1 | 4/2 | 3/4 | 3/2 | 6/4 |
| Integer multiply-add | 3/1 | 4/2 | 4/4 | 4/3 | 6/4 |
| Immediate shift | 2/1 | 2/2 | 2/2 | 1/2 | 2/2 |
| Saturating narrow | 2/2 | 4/2 | 3/4 | 2/2 | 4/4 |
| f32 add or subtract | 2/1 | 2/1 | 3/2 | 3/2 | 6/2 |
| f32 multiply | 3/1 | 3/1 | 4/2 | 3/2 | 6/2 |
| f64 add or subtract | 2/2 | 2/1 | 3/2 | 3/2 | 6/2 |
| f64 multiply | 3/2 | 3/1 | 4/2 | 3/2 | 6/2 |
| FP FMA | 3/2 | 4/1 | 4/2 | 4/2 | 6/2 |
| GPR and vector budgets | 24, 24 | 24, 28 | 12, 14 | 12, 14 | 24, 28 |
| GPR and vector spill cycles | 6, 7 | 5, 8 | 6, 7 | 6, 6 | 5, 8 |

The old arm64 prices matched the M4 column except for f32, which shared
the f64 estimates. The [M4 f32 measurements](simd_f32_m4.md#m4-instruction-costs)
give the updated issue rates for add, subtract and multiply.

The budgets leave compiler headroom. Neoverse leaves four of 32 vectors
free and x86 leaves two of 16. The Arm spill estimates add STR and LDR
latencies for X (1 + 4) and Q (2 + 6). Actual store forwarding can differ.
For XMM, experiment 2 of the memory dependency test runs a load, five
one-cycle VPANDs, and a store to the same address. Subtract five from
[10.00 on Skylake](https://uops.info/html-lat/SKL/VMOVDQU_XMM_M128-Measurements.html),
[9.99 on Alder Lake-P](https://uops.info/html-lat/ADL-P/VMOVDQU_XMM_M128-Measurements.html)
and [14.00 on Zen 4](https://uops.info/html-lat/ZEN4/VMOVDQU_XMM_M128-Measurements.html).
This estimates 5, 5 and 9 cycles for a dependent XMM spill and reload.
The corresponding 256-bit chains use five one-cycle operations and a
VMOVUPD store. Subtract five from experiment 1 on
[Skylake](https://uops.info/html-lat/SKL/VMOVDQU_YMM_M256-Measurements.html)
(11.00), [Alder Lake-P](https://uops.info/html-lat/ADL-P/VMOVDQU_YMM_M256-Measurements.html)
(10.99) and [Zen 4](https://uops.info/html-lat/ZEN4/VMOVDQU_YMM_M256-Measurements.html)
(15.00). The resulting 6, 6 and 10 cycles give a consistent one-cycle
increase for YMM. Both widths use the same 14-register budget.

[PR #25070](https://github.com/CathedralOS/Omega/pull/25070) replaced
address materialization and a temporary GPR with direct `[rsp+disp]`
moves for 256- and 512-bit spills. For a same-slot store and reload
that forwards in L1, the Zen 4 model uses the six-cycle GPR estimate
as its XMM baseline and preserves the observed one-cycle YMM increment
(seven cycles total). The 9/10-cycle dependency chains above measure a
different sequence. They do not isolate the cost of a LEA or establish
a three-cycle saving. The loop model has no separate ZMM latency.
