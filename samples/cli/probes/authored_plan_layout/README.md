# Authored fixed layout

`SignedByte` is an ordinary named `FixedLayout<PortableByte>` implementation.
`PortableByte.value` declares an `i8`, and the plan places it at offset zero.
`RawView` selects the plan with `LayoutStorage<PortableByte, SignedByte>`.

This remains a checking probe. Its local success/failure values are not a
process-exit oracle, so it does not establish native/Psi runtime agreement.
