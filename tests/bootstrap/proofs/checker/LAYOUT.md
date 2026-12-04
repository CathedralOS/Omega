# Inner layout admission

[Physical format and later semantic checks](FORMAT.md) | [Outer admission](REQUEST.md)

`admit_derivation_layout()` runs outer framing and then scans the binary layout
of all three inner sections. It does not check theory semantics, resolve
references, infer sorts, verify proof rules, or compare the owner root. Passing
layout checking does not prove any equality.

If outer framing rejects or hits a capacity limit, return that result unchanged.
Otherwise scan the theory, proposition, and certificate sections in order,
finishing each before starting the next. Within each section:

1. Check the four magic bytes; a shorter section fails at its end. Compare magic
   bytes in order and report the first mismatch.
2. Require a whole number of four-byte payload words. A trailing partial word
   fails at its first byte, before high-bit checks run.
3. Check the high byte of every payload word in offset order. A set high bit
   fails at that byte, before grammar traversal begins.
4. Walk all records and fields, requiring each record and the section to end
   exactly. Unknown mode, term, and rule tags fail at the tag field. Extra
   fields fail at the first unconsumed byte.

All offsets are relative to the complete sealed request, including its 24-byte
outer header. Every inner layout error returns rejection tag 1, code 6
`inner_layout`, and zero for limit and requested. Earlier errors take priority
over later errors in subsequent sections.

## Extent checks

Before reading a fixed group of fields, check that the group fits in the
enclosing boundary; otherwise fail at that boundary end. Read a record length
only after verifying its word fits. Compare its payload word count against
remaining bytes divided by four before computing its end; an out-of-bounds count
fails at the length field. Nested records cannot cross their enclosing record.

Before entering a table loop, check that the row count is at most remaining
bytes divided by four. That lower bound checks space for one length word per
record, not field validity. An impossible count fails at the count field. Each
iteration then consumes one checked record. Argument and premise lists likewise
check their counts against remaining whole words before advancing, failing at
the count field if too large. Field traversal follows wire order after each
check.

Fixed field groups define missing-field precedence explicitly:

- Constructor and function signatures require result sort and argument count
  together, then the argument list.
- Functions next read and check the mode word **before** requiring the
  selected-argument word and clause table.
- Clauses require constructor word, template table, then body word. Propositions
  require both root words together after the term table.
- Term and proof records read and validate their tag word first; only a known
  tag allows checking remaining fields. Variables then require a slot word;
  applications require symbol and argument count together, then the argument
  list.
- A valid proof rule next requires both conclusion references together.
  Reflexivity has no further fields; symmetry and unfolding require one word;
  transitivity requires both premises together; congruence requires its count
  word followed by the premise list.
- Every other count, length, or sort-count field is a one-word group.

A one-word term record with unknown tag 9 therefore fails at the tag field, not
its end; one with known application tag 1 fails at its end for the missing
header.

The word scan checks even fields that turn out to be extra or unreachable, so
no record body, reference list, or trailing proof prefix can hide a high-bit
word. Logical term depth never drives Gamma call depth because child references
are flat words here, not recursive tree decodes.

## Private outcome and storage

Success returns tag 3 `Layout` with the same three section-end offsets as tag 0
`Framed`. This keeps the original immutable input spans without copying records
or building semantic indexes. Only tag 3 lets later stages rely on verified
physical layout; no production proof-accepting entry exists here.

Scanning helpers pass scalar cursors. A nonnegative value is the next cursor; a
negative value encodes a failure offset as `-(coordinate + 1)`. Callers must
check for failure before reading, adding, or advancing. These internal scalars
never become term IDs or theory arithmetic.

Scanning allocates no pairs and writes no bytes. Outer framing allocates three
pairs; layout success wraps that payload in one pair, and an inner failure
allocates four rejection pairs. This stage therefore uses at most seven pairs
total, with no per-word or per-row allocation. All row loops consume bounded
input, and nesting follows the fixed wire grammar rather than input-controlled
recursion. The [complete generic profile](CHECKING.md) budgets indexes, theory
formation, comparison, substitution, and proof state separately; layout checking
alone does not establish that profile.

## Deliberately deferred checks

Zero sort or reference values, empty proof or template tables, wrong clause
counts, unbound slots, cyclic or forward references, wrong argument sorts, and
false rule conclusions can all pass layout checking. They must fail in later
formation, [ground checking](GROUND.md), or proof checking, and are not accepted
here. Unknown tags, variable tags in ground tables, wrong field counts, and
record overflows are already physical errors.

Diagnostic tests must preserve this boundary, including positive layout cases
whose semantics are invalid. Diagnostics report structured checker results, not
compiler artifacts or proof verdicts. Outer evaluator failures and host timeouts
are not layout results.
