# M24 Engineering Blueprint — 1:1 Port of `source-rust` sMLTT Mathematical Proof Kernel (`source/subsystems/compiler/math-kernel/`)

Structured in **3 independently testable layers** (`BuildProduct::Package { name: "compiler_math_kernel" }`, ~112.4 KiB leaf `MathKernelState`, 0 bytes in `CfgStates`, O(1) `dirty`-gated resets):

## Layer A — Core Calculus (`levels.omg`, `term.omg`, `subst.omg`, `whnf.omg`, `typing.omg`)
- Define 4 predicative `Level` variants (`Constant`, `Parameter`, `Successor`, `Maximum` — no `IMax`), `NormalLevel`, `level_leq`, `levels_equal`.
- Store 24 `Term` variants + slot-0 `TERM_DUMMY` in `TermArena` (2048 terms, O(1) `req_bind`/`has_lparam` summaries).
- Run iterative capture-avoiding de Bruijn shift, substitution, and level instantiation (`subst.omg`, 1024-slot `dirty`-reset DAG cache).
- Run iterative WHNF β/δ/ι reduction (`whnf.omg`) under `Budget` (`ERR_STEP_CEILING` = typed `Incomplete`, never `Ok(false)`).
- Run iterative bidirectional typing and sort-gated conversion (`typing.omg`): `Strict` proof irrelevance without K/UIP, typed function/pair eta, `Id`/`Refl`/`J`, `Squash`/`Box`, `InferredTypes` cache.
- Tested by Groups 1–5, 11 (6 twin groups).

## Layer B — Signatures & Inductives (`signature.omg`, `inductive.omg`)
- Check `SignatureArena` prefix-by-prefix (reject forward/self refs) and compute transitive `assumption_closure` over stored syntax.
- Support native, mutual, and indexed inductives (`[I_0..I_{M-1}, C_0..C_{K-1}, I_0.rec..I_{M-1}.rec]`), strict positivity, universe predicativity (`level_leq`), recursor typing, and 1-step ι-reduction (`Nat`, `Even`/`Odd`, `Vec`, well-founded `Acc`).
- Tested by Groups 6–8, 10 (4 twin groups).

## Layer C — Quotients & Proof evidence records (`quotient.omg`, `proof_evidence.omg`)
- Provide the 7-assumption quotient scheme and 13 checked theorems (`QUOTIENT_LIFT`, `QUOTIENT_TRANSPORT`, `QUOTIENT_COVERAGE`, etc.) with exact assumption closure.
- Implement `MathematicalProofEvidence`, 3-color DAG cycle rejection, `verify_mathematical_proof_evidence`, `strict_proof_evidence_context` (`Squash` lifting), and `verify_mathematical_proof_evidence` batch replay with prefix caching.
- Tested by Groups 9, 12 (2 twin groups).
