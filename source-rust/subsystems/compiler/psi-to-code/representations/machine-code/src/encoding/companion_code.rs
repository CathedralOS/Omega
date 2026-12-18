// Encoded auxiliary exports carried to container construction so file publication never encodes instructions.

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EncodedAuxiliaryExport {
    pub bytes: Vec<u8>,
    pub effects: calling_conventions::StateEffectsEvidence,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WindowsInternetProviderCode {
    pub make_address: EncodedAuxiliaryExport,
    pub local_address: EncodedAuxiliaryExport,
}
