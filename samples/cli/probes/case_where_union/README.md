# Case Where Union

Per-case `where` clauses on generic enum
data — the first sample declaring `case ... where` bounds.

- `Value<T>` gates each case on the type parameter: `Integer` admits only
  `T == i32`, `Boolean` only `T == bool`. The same declaration is a
  different union per instantiation — `Boolean` is refuted on
  `Value<i32>`, so transitions on `Value<i32>` never arm that case.
- Construction is the gate: `Value::Integer { value: 7 }` at
  `Value<i32>` proves `T == i32` at build time.
- Transition destructuring binds the payload by its declared field name
  (`Value::Boolean { value }`); renaming inside the pattern is not
  spellable — rename the carrier instead.

The machine stores Integer(7) and Boolean(true) at their own
instantiations, destructures each, and accepts on 7 && true.

The program exits 0 when its checks pass and traps on a wrong result.

```sh
mbx xtask sample-gate --filter samples/cli/probes/case_where_union
```
