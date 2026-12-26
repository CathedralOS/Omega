# Copying a record with a shared view

The caller keeps a record containing a shared view of the middle two readings
in a four-element array. It passes the record by value twice. Each call
releases its own descriptor. Both calls must see the original window, and
the caller must still be able to read it afterwards.

`local` checks both readings and then reads the first one again. The distinct
outer values catch an implementation that loses the starting offset.
`invalid_local` changes only the second index from 1 to 2. The backing array
has that index, but the view ends before it. The call must fail its length
precondition.

Run both cases from the repository root with
`./target/release/xtask sample-gate --filter copied_record_view --saved-psi --no-cache`.
