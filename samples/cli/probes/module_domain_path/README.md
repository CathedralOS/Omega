# module domain path

Compile-scope probe. No standard-library dependency.

- `units/units.omg` sibling file: `public domain u64::Distance
  requires self > 0` and the checked `public machine +
  u64::Distance::add` operator home.
- `u64 in |units|::u64::Distance` as a parameter constraint; each
  literal at `measure(...)` gains the domain through a cast and
  proves `> 0` there.
- `3 as u64 + |units|::u64::Distance` names the same domain through
  its module path in a cast.

Compile-checked only (no ProcessExit provider):

```sh
mbx run -p omega -- --check samples/cli/probes/module_domain_path/main.omg
mbx run -p omega -- packages update --project samples/cli/probes/module_domain_path
```
