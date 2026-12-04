# Encoded recast views

`PortableByte.value` declares an `i8` at byte offset zero. The program
initializes the backing byte to 128 and the neighboring byte to 85, then
recasts an exclusive loan to the signed-byte view. Reading the field as
`i64` must produce -128. Writing 127 must update the same byte and leave
the neighboring byte at 85. A failed observation traps.
