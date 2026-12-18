// Reference, view-descriptor, runtime-addressing, and x86-64 descriptor-table lowering
// for structural instruction selection.
//
// `runtime_address` resolves root pointers, chases `PreparedPointerChase` slots, scales
// runtime array indices, and records indexed memory footprints. `reference` builds 8- or
// 16-byte reference/view descriptors (`EstablishReference`, `BorrowAt`, `ElementViewFixedArray`)
// and resolves borrowed or opened-package call arguments. `descriptor_operands` extracts
// backing pointers and lengths from byte/element views and lowers `UpgradeMutability`.
// `descriptor_tables` lowers x86-64 GDT/TR/segment-selector register operations.

pub(crate) mod descriptor_operands;
pub(crate) mod descriptor_tables;
pub(crate) mod reference;
pub(crate) mod runtime_address;
