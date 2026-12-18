// We define the zero-sized `BindingIssuer` capability and `BINDER` token that stage 09
// (installation binding) holds while constructing `BoundFunctionBody` and `BoundEntry` records.
// Consumers depend only on the bound representation crate, which never hands the token back.
#![forbid(unsafe_code)]

pub struct BindingIssuer(());
pub const BINDER: BindingIssuer = BindingIssuer(());
