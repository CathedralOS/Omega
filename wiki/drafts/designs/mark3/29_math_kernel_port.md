# M24 Engineering Blueprint — 1:1 Port of `source-rust` sMLTT Mathematical Proof Kernel (`source/subsystems/compiler/math-kernel/`)

Built in **3 independently testable bottom-up layers** (`BuildProduct::Package { name: "compiler_math_kernel" }`, ~112.4 KiB leaf-frame `MathKernelState`, 0 bytes added to `CfgStates`, O(1) `dirty`-gated resets):

## Layer A — Core Calculus (`levels.omg`, `term.omg`, `subst.omg`, `whnf.omg`, `typing.omg`)
- 4 predicative `Level` variants (`Constant`, `Parameter`, `Successor`, `Maximum` — no `IMax`), `NormalLevel`, `level_leq`, `levels_equal`.
- 24 active `Term` variants + slot-0 `TERM_DUMMY` sentinel (`TermArena`, 2048 terms, O(1) `req_bind`/`has_lparam` summaries).
- Iterative capture-avoiding de Bruijn shift/substitution/level-instantiation (`subst.omg`, 1024-slot `dirty`-reset DAG cache).
- Iterative WHNF β/δ/ι reduction (`whnf.omg`) under explicit `Budget` (`ERR_STEP_CEILING` = typed `Incomplete`, never `Ok(false)`).
- Iterative bidirectional typing & sort-gated conversion (`typing.omg`): `Strict` definitional proof irrelevance without K/UIP, typed function & pair eta, `Id`/`Refl`/`J`, `Squash`/`Box`, `InferredTypes` memo cache.
- Verified by Groups 1–5 & 11 (6 positive/negative twin groups).

## Layer B — Signatures & Inductives (`signature.omg`, `inductive.omg`)
- Prefix-checked `SignatureArena` (rejecting forward/self refs), exact transitive `assumption_closure` over stored syntax.
- Native, mutual, and indexed inductive blocks (`[I_0..I_{M-1}, C_0..C_{K-1}, I_0.rec..I_{M-1}.rec]`), strict positivity, universe predicativity (`level_leq`), recursor type validation, and 1-step ι-reduction (`Nat`, `Even`/`Odd`, `Vec`, well-founded `Acc`).
- Verified by Groups 6–8 & 10 (4 positive/negative twin groups).

## Layer C — Quotients & Certificates (`quotient.omg`, `certificate.omg`)
- 7-assumption set-quotient scheme + 13 checked derived theorems (`QUOTIENT_LIFT`, `QUOTIENT_TRANSPORT`, `QUOTIENT_COVERAGE`, etc.) with exact assumption closure.
- `MathematicalCertificate`, iterative 3-color DAG sharing (cycle rejection), `verify_mathematical_certificate`, `strict_certificate_context` (`Squash` lifting), and `verify_mathematical_certificates` batch replay with prefix signature caching.
- Verified by Groups 9 & 12 (2 positive/negative twin groups).
