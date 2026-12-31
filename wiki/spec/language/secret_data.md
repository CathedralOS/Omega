# Secret data and data-oblivious execution

A machine can compute the right result and still branch on a private input.
Omega makes sensitivity part of the value's type. The guarantee follows that
value through calls, storage and lowering, including compiler-generated work.
A public loop counter can still control a loop over secret bytes.

## Core surface

Import `{omega}/language/core/secret.omg`. The following six names belong to
that module. The examples use `|secret|` for the import.

| Name | Contract |
| --- | --- |
| `Secrecy` | Two static choices for a classification, `Public` and `Secret`. |
| `Classified<T, const S: Secrecy>` | Compiler-recognized scalar type family. The public case normalizes to exactly `T`. The secret case is sealed. |
| `Secret<T>` | Transparent alias for `Classified<T, Secrecy::Secret>`. |
| `select(flag, when_true, when_false)` | Select between two evaluated values without exposing a sensitive choice. |
| `declassify(value)` | Release the value of one secret scalar as its public carrier. |
| `Declassification` | Memberless boundary trait recording that release in service reach. |

`T` is a plain fixed-width signed or unsigned integer, a sized Boolean or
computational `bool`. Reject nested classification and other carriers. Put
classified scalars *in* records, arrays and slices. Classification adds no
runtime tag, storage or alignment requirement. It preserves the carrier's
sizedness, so `Secret<bool>` is unsized and `Secret<bool8>` is sized.
In `@[|secret|::Secret<u8>]` the bytes are secret. The descriptor, address
and length remain public. The same distinction applies to mutable slices.

## One algorithm for both classifications

```omega
use {omega}/language/core/secret.omg as secret;

public machine mix<const S: |secret|::Secrecy>(
    left: |secret|::Classified<u32, S>,
    right: |secret|::Classified<u32, S>
) -> |secret|::Classified<u32, S>
    reaches none
{
    (left ^ right) +% 42u32
}
```

These calls infer the modality when `secret_left` and `secret_right` have
type `|secret|::Secret<u32>`.

```omega
let ordinary: u32 = mix(10u32, 20u32);
let protected_word: |secret|::Secret<u32> = mix(secret_left, secret_right);
```

Infer the modality only when arguments and context determine one application.
Otherwise require an explicit static argument. An ordinary machine over
`u32` does not acquire a secret specialization by inspecting its body.

Check the generic body under its declared requirements for every admitted
choice. A static `match` or `transition` on `S`, or a static test against
one of its cases, refines `S` and the types that depend on it within each
arm. Only shared facts survive a join. A public arm may index a table by
the now-public value. The secret arm must use a compliant algorithm.
Specialization leaves no runtime modality test. Public instantiations keep
ordinary optimization freedom.

## Expressions and storage

For permitted scalar operations, two operands with the same modality keep
it. An ordinary public operand combined with a classified operand in either
order keeps the latter's modality. These rules also apply to literals.
A known secret combined with a public value therefore produces a secret.
For two independent generic modalities, first prove equality, refine them,
or explicitly promote both to secret with `as`. There is no implicit
conversion from secret to public.

- Support wrapping addition, subtraction and multiplication, bitwise
  operations, shifts with public counts, and comparisons. Comparisons
  preserve sensitivity on the Boolean result. Ordinary width, range and
  validity obligations still apply.
- `select` takes a Boolean flag and two compatible alternatives of the same
  underlying scalar type. Evaluate all three arguments under the ordinary
  call rules. Combine the flag and both alternatives under the rules above.
  A secret flag over two public alternatives yields a secret. A secret
  selection cannot evaluate just one arm or load only the selected address.
- Reject runtime `match`, `transition`, short-circuit decisions, indirect
  dispatch, iteration counts, addresses, indices, shifts by secret counts
  and trap decisions that depend on a secret. Reject secret division and
  remainder. A check proved unnecessary and erased makes no runtime decision.
  Reject unsupported secret operations even when an optimization might
  remove the offending use.
- Erased `requires`, `ensures` and proof steps may reason about classified
  values and their mathematical results. No proof, type equality, constant
  folding or representation identity converts secret data into public data
  or licenses a secret-dependent runtime check.

For example, `|secret|::select(equal, left, right)` with a secret Boolean
and two public `u32` values yields a `Secret<u32>`. Dispatching on `equal`
instead fails source checking even if both arms have equal estimated cost.

`as` can classify a public scalar, including conversion to a generic
`Classified<T, S>` (identity at `Public`). It can strengthen a generic
classification to secret. Ordinary permitted scalar conversions preserve
classification. Examples include `Classified<u8, S> as Classified<u32, S>`,
`Classified<bool, S> as Classified<u32, S>` and
`Classified<bool, S> as Classified<bool8, S>`. They must have a compliant
realization. Reject `secret_byte as u64` even in an index expression.
Classifying a value protects subsequent uses of that result. It cannot
protect earlier uses of the original public value.

Classification of array and shared slice elements follows the same static
modality rules. For example, a shared `@[u8]` can become `@[|secret|::Secret<u8>]` by a zero-copy
`as` view with the same lifetime and access. This restricts uses through
that view. It does not revoke other public aliases or protect earlier
uses. An owned array can be reclassified elementwise by consuming the
owner, with no representation change. Retain ordinary custody and loan
rules. Reject a mutable public-to-secret borrow cast. Otherwise writing a
secret through the loan and returning the public backing would release it.

Storing, copying, projecting, reborrowing and reloading retain classification.
Reject any operation that would expose classified contents through a public
alias, raw byte view, storage recast, generic helper or foreign binding.
Ordinary [access and custody](../resources/access.md) still govern the
carrier. Classification neither changes multiplicity nor promises erasure of
physical storage.

## Explicit release

```omega
machine publish_equal(
    left: |secret|::Secret<u32>,
    right: |secret|::Secret<u32>
) -> bool
    reaches |secret|::Declassification
{
    let equal: |secret|::Secret<bool> = left == right;
    |secret|::declassify(equal)
}
```

The caller learns the equality verdict. Both operands remain secret.
`declassify` returns the same scalar value with its public type. The
operation contributes [service reach](effects.md#declassification) even
when it needs no native instruction. It requires no token, runtime provider
or service call. A reach summary identifies the possibility of release.
It does not certify that an application chose a safe value to release.

## Execution guarantee

Compare two executions of the same admitted realization with equal public
inputs, public storage geometry and environment, including the same external
choices. Vary only secret contents. Up to each explicit release, both
executions must have the same observable trace. Continue the comparison
when released values agree. A differing release permits subsequent public
use of that difference alone. Unreleased inputs remain protected.

The trace covers control transfers, call targets, loop trips, memory
addresses and extents, termination and fault routes, and operands that can
affect instruction timing under the admitted target model. Secret data
may vary in registers and memory contents. This contract excludes a
promise of identical elapsed time, speculative behavior, physical power
or electromagnetic leakage.

Psi carries classification and release sites across publication. Each
execution path must preserve the distinction through generated checks,
optimization, selection, flags, allocation, spills and reloads. A target
must establish data-independent behavior for the actual instruction and
sensitive operands under its admitted processor assumptions. Refuse a
realization if the guarantee cannot be established. A target feature name,
source idiom or successful heuristic is insufficient. See
[optimization and validation](../build/optimizations.md).

These obligations apply only to the affected flows. A function may branch
on a public length while processing secret elements. Its public operations
remain subject to ordinary optimization. Calling a helper, substituting a
generic operation or crossing a package boundary cannot erase the guarantee.
