# Regex bytecode and PikeVM

This sample matches a whole borrowed UTF-8 byte slice. For example,
`π(猫|ab)*(é)` on `πab猫é` captures the final repetition `猫` at
bytes [4, 7) and `é` at [7, 9). A present empty span differs from
a group skipped by an alternative.

1. `parser.omg` parses literals, parentheses, postfix star, implicit
   concatenation and alternation into a tree, in that precedence order.
2. `nfa.omg` builds Thompson fragments against a continuation. Each
   capture adds two save states. A star loops through a greedy split.
3. `bytecode.omg` encodes the graph as three-byte instructions with
   absolute instruction indices.
4. `vm.omg` expands epsilon edges in priority order and advances all
   consuming threads together. The first thread at each instruction wins
   because captures never influence control flow. Only acceptance at the
   end of the input counts.
5. `main.omg` checks spans, competing paths, cycles and malformed patterns.

The parser accepts nonempty branches, up to two groups and 31 syntax
nodes. Zero terminates pattern scanning and is rejected inside a pattern.
Operators work on bytes. Group a multibyte literal to repeat it as a unit.
There are no escapes, character classes, backreferences or Unicode
normalization. Input and pattern storage remain with the caller.
