// We define the zero-sized `EncodingIssuer` capability and `ENCODER` token that only stage 11
// (selected-form encoding) holds to mint encoded function bodies and entry records.
#![forbid(unsafe_code)]

pub struct EncodingIssuer(());

pub const ENCODER: EncodingIssuer = EncodingIssuer(());
