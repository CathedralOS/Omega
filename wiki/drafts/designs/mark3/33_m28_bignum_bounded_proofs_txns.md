# M28 Engineering Blueprint — Exact `BigInt`/`BigRational`, Bounded Float/Affine Proof Engine, Remaining Backend Verifiers & Crash-Safe Package Transactions

## 1. Exact Arbitrary-Precision Numerics (`source/foundation/bignum/`, `omega_bignum`)
- Zero-heap `[copy]` 16-limb (1024-bit) `BigInt` (136 B), `BigRational` (276 B, reduced by gcd, preserves `-0.0`), `ExactFloat` (280 B), plus `float_bits.omg` (`binary32_from_bits` / `binary32_to_bits` with NaN payload preservation).
- Exact `BigRational -> IEEE binary32/binary64` rounding (`RNE`, `RTZ`, `RTP`, `RTN`) matching `source-rust/foundation/bignum/`.

## 2. Bounded Affine/Float Proof Engine, `--floor-only`, Counterexamples & Default Args (`bounded_proof.omg`)
- Correlated unsigned remainder (`a % d < d`), remainder within dividend, quotient at most dividend, multi-step `BigInt` affine chains.
- IEEE-754 order chains (reject empty chain / NaN complements), `int -> float` & `float -> int` exactness, `-0.0` equality-transport refusal (`CHK_FLOAT_NEG_ZERO_TRANSP`).
- `--floor-only` CLI flag + 4 scalar bytes on `CheckState` (0 bytes in `CfgStates`!), leaf-allocated `CexRangeTable` counterexample witness synthesis, and trait default-argument closure (`bind_default_trait_args`).

## 3. Remaining Backend Verifiers (`source/subsystems/compiler/psi-to-native/`)
- `verify_install.omg` (`installation-admission`: interrupt stacks, reciprocal `sim_mask`, `Bootstrap`/`X86InterruptDelivery` assumptions).
- `verify_provider.omg` (`provider-admission`: cohort issuer seal, authority leaves, same-stack budget).
- `verify_corresp.omg` (`provider-correspondence`: 1-to-1 boundary demand & callback body/arity matching).

## 4. Crash-Safe Package Transactions & `build.omg` Editor (`source/subsystems/package-manager/`)
- `editable_build.omg` (canonical unaliased & 3-stmt aliased `Build::dependency` projection + `install`/`update` rewrite).
- `txn_journal.omg` (byte-exact v2 `omega-package-transaction 2` journal encode/decode, forward-completing `--resume` with concurrent-edit detection, `--discard-review`).
- `local_snapshot.omg` (symlink/control-state rejection + `(size, mtime_ns, perms, content_hash)` drift check).

## 5. Test Suite (`source/application/m28_test.omg`, 10 Positive/Negative Twin Groups)
- G1–G2: `BigInt`/`BigRational`/`ExactFloat`/NaN payloads; G3–G5: affine/rem/quot, IEEE order/exactness, `--floor-only`/counterexamples/default args; G6–G8: `verify_install`, `verify_provider`, `verify_corresp`; G9–G10: `editable_build` + v2 journal `--resume`/`--discard-review` + `local_snapshot` drift check.
