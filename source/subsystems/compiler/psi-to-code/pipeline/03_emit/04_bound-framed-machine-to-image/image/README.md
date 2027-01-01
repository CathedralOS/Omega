# Native image primitives

The [shared-library input](../../../../targets/target/image/shared_library.omg)
describes frozen text and initialized bytes, including materialized
`Bits(...)` fields. Exports refer to a slice of the name pool and a symbol
index. Private callback targets stay in the symbol table without appearing
in the public roster. Text fixups arrive in increasing instruction order.
Absolute64 data pointers can arrive in any order.

The [ELF writer](../image-elf/shared_library.omg) needs one span per pointer.
It emits protected dynamic symbols and relative relocations ordered by
destination. The [Mach-O writer](../image-macho/shared_library.omg) needs a
[trie node](../image-macho/export_trie.omg) per distinct name prefix, including
the empty prefix, plus one rebase input and site per pointer. Its export
addresses are image-relative. Each stored pointer uses a preferred virtual
address and dyld applies the slide.

Both writers borrow caller-owned scratch and return the file size on success.
A zero size rejects the image. Discard any partial writes on rejection.
The [plugin fixture](shared_library_fixture_test.omg) exercises both entry
points with a scalar, a callback, a vtable and a getter.

* [Instruction references to internal symbols](shared_text.omg)
* [Relocation encoding and patching](relocations.omg)
* [Import slots and thunks](imports_and_thunks.omg)
* [Object verification](verification/obj_verify.omg)
