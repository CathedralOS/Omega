# Conditional path dependency registration

Both projects construct the same dependency description, set its alias to `selected`, and compile a Product that calls the supplier. They differ only in the boolean returned by the Build helper in `gate.omg` and the expected verdict in `sample.json`.

When the helper returns true, the Build calls `Build::dependency` and the Product runs. When it returns false, the Build returns with no `selected` dependency and the Product import fails.

[Dependency declarations and binding](../../../../wiki/spec/build/scoped_execution.md#dependency-declarations-and-binding)
