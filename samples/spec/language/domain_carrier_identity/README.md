# Domain carrier identity

Both programs declare `u16::Small` with the predicate `self <= 10`. They store 7 in a `u8` local named `narrow` and convert it to a `u16` local named `level`. Only the subject of the executable membership test changes.

| Program | Membership test | Expected result |
| --- | --- | --- |
| [Local](local/main.omg) | `level in Small` | The true arm calls `measured(level)`. It checks that `headroom(7)` is 3 and `headroom(2)` is 8, then exits 0. |
| [Invalid local](invalid_local/main.omg) | `narrow in Small` | The compiler rejects the test in `main` because the subject is `u8` and the domain classifies `u16`. |

Membership requires the domain’s exact carrier even when the numeric value fits and satisfies its predicate. [Carrier-exact membership](../../../../wiki/spec/language/domains.md#carrier-exact-membership)
