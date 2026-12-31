# Generating code with Chi

Suppose a generator wants to produce this machine without writing a file
of Omega source.

```omega
machine read_byte(bytes: @[u8], index: u64) -> u8
    requires index < bytes.length
    reaches none
{
    bytes[index]
}
```

The equivalent structured input looks like this in pseudocode. These are
illustrative operations, not API spellings or an executable sample.

```text
bytes = parameter(shared_slice(u8))
index = parameter(u64)
requires(less_than(index, length(bytes)))
returns(load(bytes, index))
```

Use the [Chi library](../spec/packages/toolchain.md#compiler-libraries) to
construct the machine in caller storage. Supply a stable origin for each
operation so a failed load can point back to the generated instruction.
A separate generator process can send the same input as a versioned Chi
artifact. Neither path needs an Omega source printer.

An authored caller can call `read_byte` if it establishes the precondition.
Remove that condition without supplying another bound and the load fails
checking. A generated machine can also call an authored helper or borrow
a host record by importing its declaration. Copying the record's field
layout cannot establish that identity.

Use the compiler interface when the application itself needs to compile.
It resolves imports and checks the combined program before publishing
[Psi](../spec/terminal-psi/product.md). To understand what the generator
may describe and what the compiler must establish, see [Chi admission](../spec/chi/chi.md#admission-and-checking).
