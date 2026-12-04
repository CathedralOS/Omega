# foreign_binding_forms

First sample enumerating external leaf binding forms:
`ForeignBinding::Syscall(n)`, an evaluated typed
`DllImport` locator (`ForeignBinding<17, 5, 0>`
const-generic result with `MachODylibSymbol`
install-name/symbol), and named `VtableField(field)` —
each `satisfies` clause picks its mechanism, including a
machine call as the via-target. Target-scoped to
macos_arm64; checked every compile.

The syscall leaf sits on its own boundary trait with the `{system}`
`LinuxX86ByteViewCalling` policy: a syscall binding needs a calling policy
whose entry control is `SupervisorCall`, so the build registers the bundled
`system` dependency.

Compile-checked only: no `Main::exit` — run a check target, not native.
