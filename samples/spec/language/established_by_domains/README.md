# established by domains

Compile-scope probe. No standard-library dependency.

`File::Writable` names one establisher (`Filesystem::open`).
`Folder::Writable` names two through `IssuedByAny`: the boundary requirement
`Desktop::choose_folder` and the exact machine `default_folder`.

- A declared conformer runs only through its requirement, so a policy names
  the requirement (`Desktop::choose_folder`), never the conformer
  (`desktop_provider_choose_folder`). The provider's `ensures result in
  Folder::Writable` is established by the boundary crossing.
- An exact-machine route establishes its own result with a written
  `as +Writable` cast; the `ensures` clause alone is an obligation, not
  evidence.

Compile-checked only (no ProcessExit provider):

```sh
mbx run -p omega -- --check samples/spec/language/established_by_domains/build.omg
```
