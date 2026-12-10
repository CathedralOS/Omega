# Reuse an alias in a successor Build and its Product

The initial Build supplies `build_supplier` to `configure.omg` under the alias `shared_alias`. The successor uses that package to set the application name to `scope_read`. It registers `product_supplier` under `shared_alias` for the application.

Both suppliers export `name` and `value`. The application checks that its import returns 23. The Build supplier returns 17, so selecting it for the application changes the program’s result.

[Build and Product dependency scopes](../../../../wiki/spec/build/scoped_execution.md#two-checked-contexts)
