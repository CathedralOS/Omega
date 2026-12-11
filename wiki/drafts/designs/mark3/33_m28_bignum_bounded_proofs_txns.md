# M28 Engineering Blueprint — Exact `BigInt`/`BigRational`, Bounded Float/Affine Proof Engine, Remaining Backend Verifiers & Crash-Safe Package Transactions

## 1. Exact Arbitrary-Precision Numerics (`source/foundation/bignum/`, `omega_bignum`)
- Define zero-heap `[copy]` 16-limb (1024-bit) `BigInt` (136 B), gcd-reduced `BigRational` (276 B, keeps `-0.0`), `ExactFloat` (280 B), and `float_bits.omg` (`binary32_from_bits` / `binary32_to_bits`, keeping NaN payloads).
- Round `BigRational -> IEEE binary32/binary64` (`RNE`, `RTZ`, `RTP`, `RTN`) matching `source-rust/foundation/bignum/`.

## 2. Bounded Affine/Float Proof Engine, `--floor-only`, Counterexamples & Default Args (`bounded_proof.omg`)
- Prove unsigned remainders (`dividend % divisor < divisor`), remainders/quotients within dividend, and multi-step `BigInt` affine chains.
- Check IEEE-754 order chains (reject empty chains / NaN complements), `int -> float` / `float -> int` exactness, and `-0.0` equality-transport refusal (`CHK_FLOAT_NEG_ZERO_TRANSP`).
- Add `--floor-only` + 4 scalar bytes on `CheckState` (0 bytes in `CfgStates`), leaf `CexRangeTable` counterexamples, and trait default-arg binding (`bind_default_trait_args`).

## 3. Remaining Backend Verifiers (`source/subsystems/compiler/psi-to-native/`)
- `verify_install.omg` (`installation-admission`): check interrupt stacks, reciprocal `sim_mask`, `Bootstrap`/`X86InterruptDelivery` assumptions.
- `verify_provider.omg` (`provider-admission`): check cohort issuer seals, authority leaves, same-stack budgets.
- `verify_corresp.omg` (`provider-correspondence`): check 1-to-1 boundary demand and callback body/arity matching.

## 4. Crash-Safe Package Transactions & `build.omg` Editor (`source/subsystems/package-manager/`)
- `editable_build.omg`: project unaliased / 3-stmt aliased `Build::dependency` forms; rewrite on `install`/`update`.
- `txn_journal.omg`: encode/decode v2 `omega-package-transaction 2` journals, forward-complete `--resume` with concurrent-edit checks, support `--discard-review`.
- `local_snapshot.omg`: reject symlinks/control-state files; check `(size, mtime_ns, perms, content_hash)` drift.

## 5. Test Suite (`source/application/m28_test.omg`, 10 Positive/Negative Twin Groups)
- G1–G2: `BigInt`/`BigRational`/`ExactFloat`/NaN payloads; G3–G5: affine/rem/quot, IEEE order/exactness, `--floor-only`/counterexamples/default args; G6–G8: `verify_install`, `verify_provider`, `verify_corresp`; G9–G10: `editable_build`, v2 journal `--resume`/`--discard-review`, `local_snapshot` drift.
