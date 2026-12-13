# Mark IV Phase 0 — Architectural Dependency Graph

Visualizes the exact static dependency topology discovered by tracing `source/application/product.omg` and `source/application/main.omg` on `f9eac5c732d`, contrasting the **live production compiler (34 reached compiler packages)** against the **unreachable parallel Rust-mirror tree (1,128 packages)**.

```mermaid
flowchart TD
    ENTRY["source/application/build.omg -> product.omg -> main.omg<br/>(33 local packages, 317 .omg files)"]

    subgraph CLI["Live CLI Layer (source/application/cli/)"]
        CMD["command_spec.omg + live_runner*.omg"]
        LOAD["project_loader*.omg + stream_project.omg<br/>(ProjectPool 1.41 MiB, StreamDeclIndex 5.74 MiB)"]
        OPTSEL["optimization_selection.omg<br/>(Experiment A wired build/settings)"]
        INSP["saved_psi_inspection.omg (psi inspect)"]
        RUNPSI["live_runner_stream.omg (omega run .psi)<br/>[LEGACY PRIVATE PsiModule]"]
    end

    subgraph LIVE_FE["Live Frontend (2-Pass Direct Lowering — Mark III Lineage)"]
        LEX["00_ingest/00: lexer.omg"]
        IDX["00_ingest/01: index*.omg -> ProgramArena"]
        LOW["02_lower/05: lower*.omg -> TerminalMachine (164 KiB)"]
        CHK["03_check/06: check*.omg -> CheckState (780 KiB)"]
        POPT["03_check/07: psi_opt.omg (GVN/LICM bugs)"]
        PUB["03_check/08: publish.omg + canonical_module.omg"]
    end

    subgraph LIVE_BE["Live Backend (psi-to-native/driver/driver.omg)"]
        ADM["00_admit/00: admit.omg"]
        SEL["01_select/01: select.omg"]
        SELOPT["01_select/02: opt.omg<br/>(Baseline: NO-OP opt_applied=true;<br/>Exp B: wired optimize_target_ir)"]
        ALLOC["02_allocate/03: frame.omg + regalloc.omg"]
        MOPT["02_allocate/04: opt.omg<br/>(Baseline: NO-OP opt_applied=true)"]
        EMIT["03_emit/05: emit.omg / emit_arm64.omg / elf64 / pe64 / macho64"]
        OBJV["03_emit/05: obj_verify.omg<br/>(Baseline: bits 1-5 false PASS;<br/>Exp C: fail-closed)"]
    end

    subgraph LIVE_WIRE["Live Wire & Interpreter"]
        ART["psi/artifact/{codec,wire}: envelope + module_catalog + operation_evidence<br/>(LIVE in psi inspect only)"]
        INTERP["subsystems/interpreter/psi_wire.omg<br/>(LIVE in omega run)"]
    end

    subgraph UNREACHABLE["Unreachable Parallel Rust-Mirror Subpackages (1,128 / 1,162 pkgs = 97.1%)"]
        U_BUILD["build/{providers,evaluation,settings*} (50 pkgs)<br/>Coroutine Build + 32B schema digests"]
        U_FE["00_ingest/02 (30) + 01_analyze/03-04 (38)<br/>+ symbol-resolved-trees & typed-trees (128)<br/>Generational HandleKey trees"]
        U_CHK["TWO conflicting checker mirrors:<br/>06_lowered-program (6, UNSUP=1)<br/>06_lowered-psi subpkgs (31, UNSUP=0)<br/>+ bounded_proof.omg"]
        U_BE["Rust-parity native stages 00..04 (201 pkgs)<br/>+ verification/verify_published_objects (39)<br/>+ wasm (5)"]
        U_AUTH["psi/artifact/authorization.omg + 333 psi/* pkgs"]
    end

    ENTRY --> CMD
    CMD --> LOAD --> LEX --> IDX --> LOW --> CHK --> POPT --> PUB
    CMD --> OPTSEL
    CMD --> INSP --> ART
    CMD --> RUNPSI --> INTERP
    PUB --> ADM --> SEL --> SELOPT --> ALLOC --> MOPT --> EMIT --> OBJV
    PUB --> INTERP

    OPTSEL -.->|"Exp A (+28/-5 LOC)"| U_BUILD
    SELOPT -.->|"Exp B: optimize_target_ir (+62/-33 LOC)"| LIVE_BE
    RUNPSI -.->|"Rep conversion needed"| ART
    OBJV -.->|"Structural redesign needed"| U_BE
    CHK -.->|"Structural redesign / retire dup"| U_CHK
    IDX -.->|"Structural redesign"| U_FE
```

## Key Structural Takeaways

1. **Two disconnected trees share one directory hierarchy:** Every numbered phase bucket (`00_ingest`..`03_check`, `00_admit`..`03_emit`) contains both active flat-arena `.omg` files (reached via relative `use` from the phase root) and dozens of unimported Rust-mirror subpackages with their own `build.omg`.
2. **Boundary divergence between `psi inspect` and `omega run`:** `psi inspect` already consumes canonical `PSIART` v3/v4 (`envelope.omg` + `module_catalog.omg` + `operation_evidence.omg`), whereas `omega run <file.psi>` still routes through the legacy private `PsiModule` codec and bypasses `authorization.omg`.
3. **Three competing checker representations:** Live `check.omg` coexists with two divergent, mutually incompatible unwired Rust mirrors (`06_lowered-program-to-checked-program/` and `06_lowered-psi-to-checked-psi/` subpackages).
