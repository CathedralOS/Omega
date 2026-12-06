/*
We compute the single-pass byte and virtual-address layout (`MachoContainerPlan`)
for Mach-O `MH_EXECUTE` and `MH_DYLIB` containers across `__PAGEZERO`,
`__TEXT`, optional `__DATA`, and `__LINKEDIT` (rebase, bind, export trie, and
code-signature payloads).
*/

pub(crate) mod bytes;

pub(crate) mod constants;

pub(crate) mod layout;

pub(crate) mod plan;
