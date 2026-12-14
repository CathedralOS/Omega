# Recycling Bin (`__recycling/`)

Archived code removed from the active `source/` tree so it no longer blocks or diverges from the canonical 1:1 `source-rust/` ↔ `source/` architecture.

## `mark3/`
Retired Mark3 monolith Omega compiler (`source/application/{cli,self_tests,ocreq,psi-sync-runner,tests}`, `source/subsystems/compiler/foundation/{program*,check_state,arena_slab,pipeline_ir}.omg`, `source/subsystems/compiler/math-kernel/`, `source/subsystems/compiler/psi/{psi,progress_evidence,types/domains,sync-executable}`, Mark3 `source-to-psi` / `psi-to-native` / `interpreter` / `package-manager` monolith files).

- Kept here strictly as reference/salvage (for example, flat arena tricks or algorithmic ideas).
- **Do not import from `__recycling/` or add new features/fixes here.** All active Omega compiler work belongs in `source/` on the canonical shared 1:1 pipeline mirroring `source-rust/` (`wiki/drafts/designs/compiler_pipeline_architecture.md`).
