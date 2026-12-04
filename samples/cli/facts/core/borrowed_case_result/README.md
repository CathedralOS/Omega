# Borrowing a returned case payload

Fact: an active case selected on an owned result retains the source place needed to borrow its payload without changing the returned slice's input provenance.

The callback reads the returned slice's length and bytes after selecting the
actual case. The result holds a lifetime tied to the supplied input. A whole
owned carrier, its discriminator evidence, and a descriptor's pointee are
separate subjects; neither a type nor an input loan alone selects a payload.

The negative twins test whether the payload exists while the owned result is
still live. On a path guarded by `result in BorrowedCase::Missing`, they try
to pass `result.value` to the byte-slice reader before dispatching the result
by value. The checker reports that the path does not establish the case
required for payload access. Returning zero on that path restores the valid
program.

The producer returns a slice window whose extent is read from the input,
reproducing the library blob-result failure.

The row carries the owned case result through local storage, a field, a parameter,
a returned call, a match join, nested and separate machines, and a named selected
target implementation. The const-name place evaluates the same producer and
payload observation, then retains its scalar result as an ordinary constant.
A reference-containing case is not copy-eligible constant storage; no reference
or temporary input escapes constant evaluation.

Every positive binds all four hosted targets. Native and Terminal execution
must agree at exit zero. Wrong content, lost length, a wrong selected branch or
a wrong payload projection makes the positive trap.

The case source and borrowed pointee are separate: forming a descriptor from an
already authenticated payload read retains that exact source-access occurrence,
without inventing a pointee place. Its existing discriminator obligation still
must pass. Normalizing a terminal invocation into a call retains that same
call's original authored selection for ordinary constant-evaluation custody.
Neither repair reconstructs authorization from spelling, type or a prior value.
