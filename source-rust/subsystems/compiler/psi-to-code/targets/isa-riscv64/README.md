# Scalar Linux RISC-V

Use `--target linux_riscv64` to cross-compile a standalone RV64GC program.
The target is opt-in. The six hosted release targets stay unchanged.

From the repository root, build the scalar loop and run it on Linux with
QEMU user-mode emulation. A successful run returns zero with empty streams.

```sh
omega build --target linux_riscv64 --every-validator --build-dir out source-rust/application/tests/fixtures/riscv64/positive/scalar/main.omg
qemu-riscv64 out/omega-program
```

The [write fixture](../../../../../application/tests/fixtures/riscv64/positive/hello_world/build.omg)
uses a Build product to declare its system dependency, application entry and
Linux write binding. Build it with the same options using its `build.omg`.

## Follow a call

The [driver](../../driver/register/riscv64.rs) admits the entry and providers
and runs the [shared register pipeline](../../driver/register/compile_body.rs).
[Selection](selection.rs) consumes legalized scalar operations and their LP64D
placements. Integer arguments travel in a0 through a7, then in eight-byte
slots starting at the caller's stack pointer. A scalar result returns in a0.
At the call boundary, a 32-bit unsigned integer travels sign-extended and
the callee restores its unsigned value before using it.

The shared allocator assigns s1 through s11 and spill slots.
[Binding](binding.rs) keeps sp aligned to 16 bytes, saves ra and s0, and
addresses the frame from s0 while sp moves for outgoing stack arguments.
An edge stages all its arguments before replacing any successor values.

[Encoding](encoding.rs) resolves conditional branches and jumps after laying
out the text. Calls use a PC-relative AUIPC/JALR pair. A missing destination
or an out-of-range displacement stops publication. The static ELF64 emitter
sets machine 243 and the double-float ABI flag. All instructions occupy four
bytes and the loader has no relocations to apply.

## Coverage

The entry takes no arguments and returns unit. The RV64GC subset includes:
- Booleans, 1..64-bit signed and unsigned integers (exact, wrapping, saturating,
  and trapping arithmetic, shifts, bit operations, and mixed-sign comparisons).
- Hardware `F`/`D` floating-point (`f32`/`f64` arithmetic, `fsqrt`, `fmadd`,
  directed rounding, `fcvt.*`, `feq`/`flt`/`fle`, `fclass`, `fmv.*`,
  `FloatResultPolicy`, and LP64D `fa0..fa7` / `fs0..fs11` / `ft0..ft11`).
- Aggregates, records, tagged sums/enums, fixed arrays, references, `ElementView`
  slices (`@[T]`, `@mutable [T]`), and `ByteSequence` literals/views, with LP64D
  direct (`<= 16` bytes / 1–2 float HFA) and indirect (`> 16` bytes / `a0` sret)
  passing and returns.
- RVV 1.0 vector-length-agnostic (VLA) loop vectorization (`vsetvli`,
  `vle{8,16,32,64}.v`/`vse{8,16,32,64}.v`, `vmv.v.x`/`vfmv.v.f`,
  `vadd.vv`/`vsub.vv`/`vmul.vv`/`vmacc.vv`/`vand.vv`/`vor.vv`/`vxor.vv`,
  `vredsum.vs`, and exact non-fused `vfadd.vv`/`vfsub.vv`/`vfmul.vv`).
- Linux system calls (`write`, `exit`, `exit_group`) via `a7` and `ecall`.

Native components and dynamic linking remain outside this subset. The explicit
target operation validator checks the retained inputs from this compilation.
The fixed-frame and fact-transport validators require published object records,
which the direct executable path does not produce.
