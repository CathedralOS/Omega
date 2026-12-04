# Copied payload before a nested call

NESTED-MACHINE-UNIFICATION: a copied case payload ends its source observation
before the helper mutates that source. `take` forwards the saved scalar to its
nested helper, which clears the original case. The second call observes Empty;
both engines must return exit 0. The ../invalid_copied_payload control forwards a shared reference
instead of a copied payload, so the mutation still overlaps a retained loan.

This is an additional control for the existing nested-machine fact, not a new
transport matrix. The standard-library customer is `Permissions::set_readonly`.

The [structural composition](structural/main.omg) copies a two-field payload out
of a case below a borrowed record, then clears that case in the nested helper.
The captured fields and surrounding canaries must retain their values. The
[negative twin](invalid_structural/main.omg) removes the payload's `copy`
property. Passing that field binding by value now fails at the extraction.
The arm may still inspect or borrow the field. An explicitly named mutable
place permits an ordinary move followed by restoration.
[Pattern binding rules](../../../../../wiki/spec/language/patterns.md#irrefutable-data-bindings).

System's recursive directory traversal also copies a structural payload, the
selected `DirEntry`. The call path preserves the selected case and field.
