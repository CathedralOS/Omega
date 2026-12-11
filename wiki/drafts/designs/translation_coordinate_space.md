# Translation coordinate spaces

Ratified 2026-11-10. Previously, the spec blocked splitting a virtual-to-physical
mapping into independently owned pieces until a new compiler-owned
"joint correspondence" algebra existed, because conserving virtual and physical
ranges separately lets two children swap backing memory. Translations need no
new algebra. Within one virtual and one physical address space, a contiguous
mapping from `virtual_address` to `virtual_address + Delta` is simply a virtual interval in a coordinate
space indexed by those spaces and `Delta` — and the existing interval algebra
already refuses to combine intervals from different spaces:

```omega
data Translated<Virtual, Physical, Delta: Int> { }

data Mapping<Virtual, Physical, Delta: Int> [linear] {
    virtual_base: u64;
    length: u64;
}
```

The specification lives in [related content](../../spec/resources/content_custody.md#independent-and-related-content),
and implementation belongs to the address-translation canary under
`EXTENT-LIBRARY-TRANSFORMS` in [TASKS.md](../../../TASKS.md). Delete this note
once the acceptance tests pass.

## Why it works

An interval `range` in `Translated<Virtual, Physical, Delta>` maps every `virtual_address` in `range` to
`virtual_address + Delta`. When interval conservation proves `range` is the disjoint union of a
left and right interval with the same `Delta`, the two children together denote
the parent's exact mapping. If a split swaps their backing, each child either
keeps the parent's `Delta` (failing the predicate linking its physical base to
its virtual base) or changes `Delta` to match the swapped backing (putting it in
a different coordinate space so conservation rejects the split). Both halves are
essential: an offset tag without a predicate tying it to the actual backing
proves nothing.

## Decisions

1. Tie related resources through conserved content, not just machine `ensures`
   clauses: a split that swaps children and truthfully declares the swap in
   `ensures` would otherwise pass, since `ensures` checks the body rather than
   conserving the consumed parent. Mappings must meet the same standard as
   extents.
2. Treat a coordinate space as an ordinary type argument that may be indexed by
   a value, including runtime values. Two spaces match only when their indices
   have the same canonical value or are proved equal.
3. Index a translation space by its virtual address space, physical address
   space, and offset. Matching intervals and offsets in different address-space
   instances represent distinct content.
4. Define the offset as the exact mathematical integer `embed(physical) -
   embed(virtual)`. For 64-bit addresses it spans `-(2^64 - 1)` to `2^64 - 1`,
   which fits in no 64-bit signed integer, so it stays proof data. Runtime code
   that needs the offset stores an explicit representation (such as a sign plus
   `u64` magnitude with one zero) alongside the equation relating it to the
   index.
5. Keep virtual range and physical backing as their own claims, linked by a
   predicate tying each physical base to its virtual base plus the offset.
6. Represent a multi-run mapping as one claim per contiguous run, each in its
   own space. A collection can hold runs with different offsets; merging two
   into one translation claim requires proving their offsets equal.
7. Keep rights, installation proof, and release obligations as ordinary linear
   data and domains. Splitting preserves the installed mapping; remapping goes
   through the existing mapping lifecycle.
8. Scope this decision to translations only. It does not define a general
   correspondence encoding, nor preclude similar patterns for other resources.

This adds no library-defined algebra, new algebra kind, or extra trust in the
mapping package.

## Observed implementation state

We tested a simplified version (one `u64` offset, no address-space parameters)
in a standalone scratch package against a stable-toolchain build of `eb37f41`
(not the pinned reference toolchain). A baseline interval split copied from
`tests/omega/pass/facts/content_reunion_through_call_result_exit` passed, but
none of the indexed variants compiled. Neither the positive translation split
nor the swapped-split rejection works yet; both remain acceptance work.

Variant B below is the tested program; the table notes how the other variants
differ.

```omega
use omega::language::core::content;
use omega::language::core::nat;

data Shift<Delta: u64> { }

data Mapping<Delta: u64> [linear] dropped by drop_mapping<Delta> { virt: u64; length: u64; }
domain<Target> Target::Installed established by install;

machine Installed::content<Delta: u64>(mapping: @Mapping<Delta>) -> IntervalSet<Shift<Delta>>
satisfies Content<Mapping<Delta>, IntervalSet<Shift<Delta>>>::project {
    IntervalSet { start: embed(mapping.virt) as Nat,
        end: (embed(mapping.virt) + embed(mapping.length)) as Nat }
}

machine install<Delta: u64>() -> Mapping<Delta> in Installed
ensures result.virt == 0, result.length == 32
{ Mapping { virt: 0, length: 32 } }

machine drop_mapping<Delta: u64>(mapping: @mutable Mapping<Delta>) {}

data Parts<Delta: u64> { left: Mapping<Delta> in Installed; right: Mapping<Delta> in Installed; }

machine split<Delta: u64>(whole: Mapping<Delta> in Installed, at: u64) -> Parts<Delta>
requires whole.virt <= 64 && whole.length <= 64 - whole.virt && at <= whole.length
ensures
    result.left.virt == whole.virt,
    result.left.length == at,
    result.right.virt == whole.virt + at,
    result.right.length == whole.length - at,
    core::Identity<IntervalSet<Shift<Delta>>>(
        Installed::content(old(@whole)),
        separate(Installed::content(@result.left), Installed::content(@result.right))
    )
{
    let { virt, length } = whole;
    let left: Mapping<Delta> in Installed = Mapping { virt: virt, length: at };
    let right: Mapping<Delta> in Installed = Mapping { virt: virt + at, length: length - at };
    Parts { left: left, right: right }
}

data Main { marker: u64; }
machine Main::main(main: @mutable Main) {
    main.marker = 0;
}
```

| Variant | Difference from B | Diagnostic |
| --- | --- | --- |
| A | Every `Delta: u64` is `const Delta: u64`; the domain is `domain<const Delta: u64> Mapping<Delta>::Installed<Delta>` and is written `in Installed<Delta>` | `source W descriptions currently require a Type/Value telescope; const/machine telescope denotation remains unsupported` |
| B | As listed | `` `Delta` is not a mathematical term: its exact binding is unavailable in split `` |
| C | `split` returns `Parts { left: Mapping { ... }, right: Mapping { ... } }` directly, without the two typed locals | `constructor occurrence has conflicting receiving applications; preserve separate evaluation contexts` |
| D | `split(delta: u64, whole: Mapping<delta> in Installed, at: u64) -> Parts<delta>`, with `delta` in place of `Delta` in its body and contract | `applied callable has an unrepresented static type operand` |

Variants A and D hit explicit unsupported-feature diagnostics; B and C may be
compiler limits or bugs in those snippets (kept above so the implementer can
tell). Syntax also limited the experiment: domain binders accepted only type and
`const` parameters, and indexed domains had to use every index in their header.
Nothing in the tree uses an indexed coordinate space yet (only `Nat` and
`ByteUnit`).

## Acceptance

| Must pass | Must reject |
| --- | --- |
| Split and recombine one run with symbolic length | A swapped split whose contract truthfully describes the swap |
| Partial unmap keeping the untouched run | Merging two runs with different offsets into one translation claim |
| Offset surviving a helper call | Substituting unrelated same-sized backing |
| Runtime-chosen offset, including outside `i64` range | Treating equal geometry as the same space |
| Two runs with different runtime offsets stored in one collection, passed through a helper, extracted, and consumed separately | Substituting an equal interval and offset from a different address space |
| Failed and pending outcomes preserving all surviving obligations | Reusing memory before translation release finishes |

Compile and proof cost must scale with the number of runs, not pages.

## Left open

- The worked collection example: each entry needs its offset representation, the
  owned mapping, and the checked link between the mapping's index and that
  representation. An owning `some` package publishing that relation looks
  promising; a bare hidden type won't let callers merge two entries with equal
  offsets later.
- Whether a value binder can range over proof integers directly, or must name a
  runtime representation type with a proved denotation.
- Compact encodings for non-translation correspondences.
