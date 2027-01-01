//! Closed round operations grouped by explicit register arity.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
#[repr(u8)]
pub enum PackedUnaryRound {
    AesMixColumns,
    AesInverseMixColumns,
}
impl PackedUnaryRound {
    pub(crate) const ALL: [Self; 2] = [Self::AesMixColumns, Self::AesInverseMixColumns];
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
#[repr(u8)]
pub enum PackedBinaryRound {
    AesEncryptRound,
    AesEncryptLastRound,
    AesDecryptRound,
    AesDecryptLastRound,
    AesEncryptAfterKey,
    AesDecryptAfterKey,
    Sha256Message1,
    Sha256Message2,
    RotateAndExclusiveOr1,
}
impl PackedBinaryRound {
    pub(crate) const ALL: [Self; 9] = [
        Self::AesEncryptRound,
        Self::AesEncryptLastRound,
        Self::AesDecryptRound,
        Self::AesDecryptLastRound,
        Self::AesEncryptAfterKey,
        Self::AesDecryptAfterKey,
        Self::Sha256Message1,
        Self::Sha256Message2,
        Self::RotateAndExclusiveOr1,
    ];
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
#[repr(u8)]
pub enum PackedTernaryRound {
    Sha256Rounds2,
    Sha256HashUpper,
    Sha256HashLower,
    Sha256Schedule1,
    ExclusiveOr3,
    BitClearExclusiveOr,
}
impl PackedTernaryRound {
    pub(crate) const ALL: [Self; 6] = [
        Self::Sha256Rounds2,
        Self::Sha256HashUpper,
        Self::Sha256HashLower,
        Self::Sha256Schedule1,
        Self::ExclusiveOr3,
        Self::BitClearExclusiveOr,
    ];
}
