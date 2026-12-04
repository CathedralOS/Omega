# Chapter 5: The Bootstrap Chain (Seed → Self-Hosting MARK III)

**Purpose:** Show how MARK III's 2-Arena design makes bootstrapping Omega from
an auditable seed smaller, faster, and easier to verify than the 5-rung chain,
while following [MINIMIZATION.md](../../../../bootstrap/MINIMIZATION.md) and
[CONTRACT.md](../../../../bootstrap/CONTRACT.md).

**Status:** Draft (part of the [MARK III Architecture Plan](README.md)).

## Why the Old Chain Hit a Wall (Measured Facts)

From [wiki/development/bootstrap/README.md](../../../development/bootstrap/README.md):

1. **5-rung code expansion:** `Alpha → Beta → Gamma → Delta → Epsilon → Omega`
   expanded ~910 KB of Epsilon source into ~17 MB of Delta, ~25 MB of Gamma,
   and ~54 MB of Linux executable (or ~57 MB of unpacked Alpha tape, past
   Alpha's 16 MiB tape limit).
2. **Whole-program AST blowup:** Compiling the 305-unit (~4 MB) Omega compiler
   source hit fixed table limits (16,384 path members on unit 17) and crossed
   **24 GiB RSS** before emitting output.
3. **Wide bootstrap surface:** Because `source/` mirrored `source-rust/`, the
   bootstrap compiler had to implement boundary traits, providers, generics, and
   `Console`/`ProcessExit` effects just to build generation 1.

## How MARK III Solves All Three at the Root

### 1. Author MARK III in a Deliberate "Bootstrap Subset" of Omega
Because MARK III uses **2 Arenas, flat POD arrays, `u32` handles, and iterative
loops**, writing the compiler itself needs only a small subset of Omega:

- Fixed-width integers (`u8`, `u16`, `u32`, `u64`, `i64`) and `bool`
- Flat `data` records and simple sum cases (no complex generic telescopes in
  the compiler source)
- Fixed arrays and byte slices (`@[u8]`, `@mutable [u8]`)
- Ordinary `machine`s, `let` / `let mutable`, `transition`, `@` / `@mutable`
  borrows
- Simple `requires` / `ensures` contracts checked under the same fail-closed
  rules
- Flat request/response byte buffer I/O (stdin/stdout or memory slab)

**Key split:** *Gen-0* (the bootstrap compiler) compiles only this Bootstrap
Subset and rejects anything outside it as `Incomplete`. *Gen-1 (`omega0`)* —
the compiled MARK III binary — implements the **full Omega specification**
(generics, traits, domains, builds, and all 5 hosted targets).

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

What changes from the old chain:
- **No 3-layer Gamma → Delta → Epsilon expansion.** Each extra translation hop
  multiplies code size by 2×–4×. Keeping seed-to-Gen-0 to 1–2 hops keeps the
  tape well below Alpha's 16 MiB limit.
- **No 24 GiB memory spike.** Because Gen-0 and `omega0` both scan headers in
  Pass 1 and lower/check/emit one machine at a time in `ScratchArena`,
  compiling `source-mark3/` fits in a few megabytes of RAM with `ScratchArena`
  in L1/L2 cache.

## Trust, Reproducibility & Independent Verification

1. **No weakened checks at Gen-0:** Gen-0 enforces Omega's exact ownership,
   loan, bounds, and arithmetic rules on every feature it supports, and fails
   closed (`Incomplete`) on anything unsupported.
2. **Reproducible self-host (`omega1 == omega2`):**
   - `omega0` (built by Gen-0) may differ in bytes from `omega1` (built by
     `omega0`), because Gen-0 can use simpler codegen such as fixed frame slots.
   - `omega1` compiling `source-mark3/` to `omega2` for the same target and
     profile **must match byte for byte** (`SHA-256(omega1) == SHA-256(omega2)`).
3. **MARK II (`source-rust/`) as Temporary Differential Test Oracle:**
   - Security against opaque binary backdoors comes from the auditable seed
     chain (**Path A**), not DDC; `source-rust/` is never a security dependency
     and retires once MARK III clears all release gates.
   - During development, building `source-mark3/` with both Path A
     (`Alpha+Beta → Gen-0 → omega0 → omega1_A`) and Path B (`source-rust/ →
     omega_rust → omega1_B`) and checking `SHA-256(omega1_A) == SHA-256(omega1_B)`
     is a **fast bug-finding check** to catch implementation mismatches.
   - **Path A is the permanent lineage:** every future Omega release stays
     cold-rebuildable from the auditable seed with no Rust, LLVM, or external
     linker.

## Build Order (Vertical Slice First, `/perfaware` Measured)

1. **Build the vertical slice in `source-mark3/`:** compile
   `machine main() -> u8 { 42 }` end to end through Pass 1 → Pass 2 → Pass 3 →
   Pass 4 (`.psi`, Alpha, x86-64) with `RDTSC` stage hooks and
   positive/negative twins.
2. **Build Gen-0 on the chosen seed** for the same vertical slice.
3. **Widen the Bootstrap Subset row by row** until Gen-0 compiles all of
   `source-mark3/` → `omega0`, and `omega0` → `omega1` == `omega2`.
4. **Widen `omega1` to the full Omega spec** (all 6 release gates across all 5
   hosted targets), profiling each stage against its hardware ceiling whenever
   compile time or memory becomes a limit.
