//! Private issuer token held only by stage 14 (`object-file`).
#![forbid(unsafe_code)]

#[derive(Debug, Clone, Copy)]
pub struct ObjectPublisher(());

pub const OBJECT_PUBLISHER: ObjectPublisher = ObjectPublisher(());
