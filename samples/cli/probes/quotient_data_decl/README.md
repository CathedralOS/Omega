# quotient data decl

Compile-scope probe. No standard-library dependency.

- quotient_data_decl: `data Q = Rep % equiv requires equiv satisfies
  MereEquivalence<Rep,equiv> as Impl` declares quotient data in user
  code. The relation is an `Identity`, the named implementation proves
  its four laws, and `as Q` forms a class.
- discreteness_calls: `x <= 7` recovers `x < 8` — kernel
  discreteness discharges a strict-order callee requires.
- [layout_access_plan](../layout_access_plan/) checks a field policy and the byte offsets selected by a separate fixed layout.
- transitive_effect: callee-declared `reaches Console` propagates
  through an undeclared caller. Binding-field needs a Fused
  provider even at --check (filed gap); effect inference checked
  without the call.

Compile-checked only (no ProcessExit provider):

```sh
mbx run -p omega -- --check samples/cli/probes/quotient_data_decl/main.omg
mbx run -p omega -- packages update --project samples/cli/probes/quotient_data_decl
```
