# Validating a copied dependency registration

All three Builds register the same local supplier before evaluating a conditional. The helper receives the issued `DependencyRegistration` by value.

| Project | Value passed to `Build::validate` | Expected result |
| --- | --- | --- |
| `copied` | A copy of the issued registration | The compiler validates `receipt_supplier`. |
| `invalid_authored` | An authored `DependencyRegistration {}` | The Build fails at the validation call in `build.omg`. |
| `inactive_authored` | The same authored value is in an uncalled helper. | The Build succeeds and requests no supplier validation. |

Only the assignment inside the helper changes between the first two projects. The last two have identical `build.omg` files and change the boolean returned by `gate.omg`.

[Build validation subjects](../../../../wiki/spec/build/validation_subjects.md#buildvalidate)
