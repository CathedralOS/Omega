//! Selected-form encoding (stage 11) alone issues encoded bodies and entries.
#![forbid(unsafe_code)]

pub struct EncodingIssuer(());

pub const ENCODER: EncodingIssuer = EncodingIssuer(());
