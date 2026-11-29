# Chapter 5: The Bootstrap Chain (Seed → Self-Hosting MARK III)

**Purpose:** Show how the primitive 2-Arena MARK III architecture makes
bootstrapping Omega from an auditable seed dramatically smaller, faster, and
easier to verify than the current 5-rung chain, while honoring every rule in
[MINIMIZATION.md](../../../../bootstrap/MINIMIZATION.md) and
[CONTRACT.md](../../../../bootstrap/CONTRACT.md).

**Status:** Draft (part of the [MARK III Architecture Plan](README.md)).

## Why the Old Chain Hit a Wall (Measured Facts)

From [wiki/development/bootstrap/README.md](../../../development/bootstrap/README.md):

1. **5-rung code expansion:** `Alpha → Beta → Gamma → Delta → Epsilon → Omega`
   multiplied ~910 KB of Epsilon compiler source into ~17 MB of Delta, ~25 MB
   of Gamma, and ~54 MB of Linux executable (or ~57 MB of unpacked Alpha tape,
   past Alpha's 16 MiB tape limit).
2. **Whole-program AST blowup:** Compiling the 305-unit (~4 MB) Omega compiler
   source hit fixed table limits (16,384 path members on unit 17) and crossed
   **24 GiB RSS** on the native constructor before emitting output.
3. **Wide bootstrap surface:** Because `source/` mirrored `source-rust/`, the
   bootstrap compiler had to implement a huge slice of Omega (boundary traits,
   providers, generics, `Console`/`ProcessExit` effects) just to compile
   generation 1.

## How MARK III Solves All Three at the Root

### 1. Author MARK III in a Deliberate "Bootstrap Subset" of Omega
Because MARK III's entire design is **2 Arenas + flat POD arrays + `u32`
handles + iterative loops**, writing MARK III itself only requires a tiny,
rock-solid subset of Omega:

- Fixed-width integers (`u8`, `u16`, `u32`, `u64`, `i64`) and `bool`
- Flat `data` records and payload-free/simple sum cases (no complex generic
  telescopes needed in the compiler's own source)
- Fixed arrays and byte slices (`@[u8]`, `@mutable [u8]`)
- Ordinary `machine`s, `let` / `let mutable`, `transition`, `@` / `@mutable`
  borrows
- Simple `requires` / `ensures` contracts (checked by the exact same fail-closed
  rules — never weakened!)
- Single flat request/response byte buffer I/O (stdin/stdout or memory slab)

**Crucial distinction:** *Gen-0* (the bootstrap compiler) only needs to compile
this Bootstrap Subset (reporting anything outside it as explicit `Incomplete`).
*Gen-1 (`omega0`)* — the compiled MARK III binary — implements the **full Omega
specification** (generics, traits, domains, builds, all 5 hosted targets).

### 2. Collapse the Rungs (Fewer Translation Hops = No 57 MB Blowup)

```mermaid
flowchart LR
    SEED["1. Auditable Seed<br/>(Alpha VM + Beta tape,<br/>or minimal peer seed)"]
    GEN0["2. Gen-0 Bootstrap Compiler<br/>Compiles Bootstrap Subset ONLY<br/>(same 2-Arena design, tiny code)"]
    OMG0["3. omega0 (Gen-1)<br/>First MARK III binary<br/>built from source-mark3/"]
    OMG1["4. omega1 (Gen-2)<br/>omega0 compiles source-mark3/<br/>(full Omega spec + 5 targets)"]
    OMG2["5. omega2 (Gen-3)<br/>omega1 compiles source-mark3/<br/>Reproducibility: SHA256(omega1) == SHA256(omega2)"]

    SEED -->|"builds"| GEN0
    GEN0 -->|"compiles source-mark3/<br/>(1 machine at a time in L1/L2!)"| OMG0
    OMG0 -->|"rebuilds source-mark3/"| OMG1
    OMG1 -->|"rebuilds source-mark3/"| OMG2
```

Notice what changes compared to the old chain:
- **No 3-layer Gamma → Delta → Epsilon expansion multiplier.** Every extra
  translation layer multiplies code size by 2×–4×. Keeping the seed-to-Gen-0
  path to 1–2 hops keeps the emitted tape well inside Alpha's 16 MiB ceiling.
- **No 24 GiB memory blowup.** Because Gen-0 and `omega0` both use the Pass 1
  header-scan + Pass 2–4 one-machine-at-a-time `ScratchArena`, compiling all of
  `source-mark3/` stays inside a few megabytes of RAM (with `ScratchArena` hot
  in L1/L2 cache).

## Trust, Reproducibility & Independent Verification

1. **No weakened safety checks at Gen-0:** Every facility Gen-0 supports
   enforces Omega's exact ownership, loan, bounds, and arithmetic rules.
   Unsupported constructs fail closed (`Incomplete`), never silently accepted.
2. **Reproducible self-host (`omega1 == omega2`):**
   - `omega0` (built by Gen-0) may differ in bytes from `omega1` (built by
     `omega0`), because Gen-0 can use simpler codegen (e.g. fixed frame slots).
   - `omega1` compiling `source-mark3/` to `omega2` under the same declared
     target/profile **must match byte for byte** (`SHA-256(omega1) == SHA-256(omega2)`).
3. **MARK II (`source-rust/`) as Temporary Differential Test Oracle:**
   - Security against opaque binary backdoors comes from the auditable seed
     chain (**Path A**), not from DDC (`source-rust/` is never a security
     dependency and is retired once MARK III closes all release gates).
   - During development, cross-compiling `source-mark3/` with both Path A
     (`Alpha+Beta → Gen-0 → omega0 → omega1_A`) and Path B (`source-rust/ →
     omega_rust → omega1_B`) and checking `SHA-256(omega1_A) == SHA-256(omega1_B)`
     is purely a **fast bug-finding check** to catch ordinary implementation
     divergences in Gen-0 or `source-mark3/`.
   - **Path A is the permanent lineage:** every future Omega release remains
     cold-rebuildable from the auditable seed with zero Rust, zero LLVM, and
     zero external linker.

## Build Order (Vertical Slice First, `/perfaware` Measured)

1. **Build the tiny vertical slice in `source-mark3/`:** `machine main() -> u8 { 42 }`
   end-to-end through Pass 1 → Pass 2 → Pass 3 → Pass 4 (`.psi`, Alpha, x86-64)
   with `RDTSC` stage anchors + positive/negative twin tests.
2. **Build Gen-0 on the chosen seed** for the exact same vertical slice.
3. **Widen the Bootstrap Subset row by row** until Gen-0 compiles all of
   `source-mark3/` → `omega0`, and `omega0` → `omega1` == `omega2`.
4. **Widen `omega1` to the full Omega spec** (closing all 6 release gates
   across all 5 hosted targets), profiling each stage against its hardware
   ceiling whenever compile time or memory becomes a real limit.
