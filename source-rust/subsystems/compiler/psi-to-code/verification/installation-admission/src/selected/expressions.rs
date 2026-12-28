// Support module for installation-admission::selected: reconstructs normalized
// symbolic word expressions over SSA virtual registers and private spill slots.

use super::Error;
use register_model::RegisterOperandAccess;
use selected_instructions::{
    FrameStorageSlotId, SelectedFunction, SelectedImageAddressReference, SelectedInstruction,
    SelectedInstructionId, SelectedInstructionKind as Kind, VirtualRegisterId,
    VirtualRegisterOrigin,
};
use semantic_vocabulary::{IntegerValue, PlaceId, ValueId};
use std::sync::Arc;
#[derive(Clone, Debug)]
pub struct Expr(Arc<Word>);
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RootBoundary {
    RetainedStart,
    ActivationBase,
}
#[derive(Debug, PartialEq, Eq)]
pub enum Word {
    Constant(u64),
    Parameter(PlaceId),
    Value(ValueId),
    Frame(FrameStorageSlotId),
    Image(SelectedImageAddressReference),
    RootBoundary {
        kind: RootBoundary,
        instruction: Option<SelectedInstructionId>,
    },
    Load {
        address: Expr,
        bytes: u8,
        instruction: Option<SelectedInstructionId>,
    },
    Binary(Binary, Expr, Expr),
    Cpu {
        gdt: Expr,
        task: Expr,
        scratch: Expr,
        bytes: u32,
    },
    Call(SelectedInstructionId),
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Binary {
    Add,
    Subtract,
    Multiply,
    And,
    Or,
    Xor,
    Left,
    Right,
    RightSigned,
    Equal,
    Less,
    AtMost,
}
// Structural equality ignores the `instruction` provenance tag on `RootBoundary`
// and `Load` so two expressions computing the same boundary or memory address
// compare equal regardless of which instruction observed them.
impl PartialEq for Expr {
    fn eq(&self, other: &Self) -> bool {
        match (self.word(), other.word()) {
            (
                Word::RootBoundary {
                    kind: left_kind, ..
                },
                Word::RootBoundary {
                    kind: right_kind, ..
                },
            ) => left_kind == right_kind,
            (
                Word::Load {
                    address: left_address,
                    bytes: left_bytes,
                    ..
                },
                Word::Load {
                    address: right_address,
                    bytes: right_bytes,
                    ..
                },
            ) => left_address == right_address && left_bytes == right_bytes,
            (left_word, right_word) => left_word == right_word,
        }
    }
}
impl Eq for Expr {}
impl Expr {
    pub fn new(word: Word) -> Self {
        Self(Arc::new(word))
    }
    pub fn word(&self) -> &Word {
        &self.0
    }
    fn shifted(input: Self, direction: selected_instructions::ShiftDirection, shift: u8) -> Self {
        use selected_instructions::ShiftDirection;
        let binary_op = match direction {
            ShiftDirection::Left => Binary::Left,
            ShiftDirection::RightUnsigned => Binary::Right,
            ShiftDirection::RightSigned => Binary::RightSigned,
        };
        Self::binary(binary_op, input, Self::constant(u64::from(shift)))
    }
    fn low_word(self) -> Self {
        Self::binary(Binary::And, self, Self::constant(u64::from(u32::MAX)))
    }
    fn shifted_word(
        input: Self,
        direction: selected_instructions::ShiftDirection,
        shift: u8,
    ) -> Self {
        let input = if direction == selected_instructions::ShiftDirection::RightSigned {
            Self::binary(
                Binary::RightSigned,
                Self::binary(Binary::Left, input, Self::constant(32)),
                Self::constant(32),
            )
        } else {
            input.low_word()
        };
        Self::shifted(input, direction, shift).low_word()
    }
    pub fn constant(value: u64) -> Self {
        Self::new(Word::Constant(value))
    }
    pub fn binary(kind: Binary, left: Self, right: Self) -> Self {
        if let (Word::Constant(left_value), Word::Constant(right_value)) =
            (left.word(), right.word())
        {
            let value = match kind {
                Binary::Add => left_value.wrapping_add(*right_value),
                Binary::Subtract => left_value.wrapping_sub(*right_value),
                Binary::Multiply => left_value.wrapping_mul(*right_value),
                Binary::And => left_value & right_value,
                Binary::Or => left_value | right_value,
                Binary::Xor => left_value ^ right_value,
                Binary::Left => left_value.wrapping_shl(*right_value as u32),
                Binary::Right => left_value.wrapping_shr(*right_value as u32),
                Binary::RightSigned => {
                    (*left_value as i64).wrapping_shr(*right_value as u32) as u64
                }
                Binary::Equal => u64::from(left_value == right_value),
                Binary::Less => u64::from(left_value < right_value),
                Binary::AtMost => u64::from(left_value <= right_value),
            };
            return Self::constant(value);
        }
        if kind == Binary::Add {
            if let (Word::Binary(Binary::Add, base, previous), Word::Constant(extra)) =
                (left.word(), right.word())
                && let Word::Constant(offset) = previous.word()
            {
                return Self::binary(
                    Binary::Add,
                    base.clone(),
                    Self::constant(offset.wrapping_add(*extra)),
                );
            }
            if matches!(left.word(), Word::Constant(_))
                && !matches!(right.word(), Word::Constant(_))
            {
                return Self::binary(kind, right, left);
            }
        }
        if matches!(kind, Binary::Add | Binary::Or | Binary::Xor)
            && matches!(right.word(), Word::Constant(0))
        {
            return left;
        }
        if matches!(kind, Binary::Add | Binary::Or | Binary::Xor)
            && matches!(left.word(), Word::Constant(0))
        {
            return right;
        }
        if kind == Binary::Multiply {
            if matches!(right.word(), Word::Constant(1)) {
                return left;
            }
            if let Word::Constant(factor) = *right.word()
                && factor >= 2
                && factor.is_power_of_two()
            {
                return Self::new(Word::Binary(
                    Binary::Left,
                    left,
                    Self::constant(u64::from(factor.trailing_zeros())),
                ));
            }
        }
        if kind == Binary::And && matches!(right.word(), Word::Constant(u64::MAX)) {
            return left;
        }
        Self::new(Word::Binary(kind, left, right))
    }
    pub fn offset(self, offset: u32) -> Self {
        Self::binary(Binary::Add, self, Self::constant(u64::from(offset)))
    }
    pub fn load(self, bytes: u8) -> Self {
        Self::new(Word::Load {
            address: self,
            bytes,
            instruction: None,
        })
    }
}

pub fn operand(row: &SelectedInstruction, index: u16) -> Result<VirtualRegisterId, Error> {
    let mut found = row.operands.iter().filter(|value| value.operand == index);
    match (found.next(), found.next()) {
        (Some(value), None) => Ok(value.virtual_register),
        _ => Err(Error::Mismatch(
            "installation instruction has missing or duplicate operand",
        )),
    }
}

pub struct Expressions<'a> {
    function: &'a SelectedFunction,
    graph: &'a super::Graph,
    definitions: Vec<Option<&'a SelectedInstruction>>, // Indexed by `VirtualRegisterId`; enforces at most one defining instruction per register.
    preceding: Vec<(SelectedInstructionId, Option<&'a SelectedInstruction>)>, // Sorted by ID; lets flag-reading Boolean materializations find their preceding compare.
    memo: Vec<Option<Expr>>, // Cached normalized `Expr` per `VirtualRegisterId`.
    active: Vec<bool>,       // Recursion guard detecting cyclic register definitions.
    spills: super::spill_values::SpillValues<'a>,
}
impl<'a> Expressions<'a> {
    pub fn new(function: &'a SelectedFunction, graph: &'a super::Graph) -> Result<Self, Error> {
        let mut definitions = vec![None; function.virtual_registers.len()];
        let total_instructions: usize = function
            .blocks
            .iter()
            .map(|block| block.instructions.len() + 1)
            .sum();
        let mut preceding = Vec::with_capacity(total_instructions);
        for block in &function.blocks {
            let mut previous = None;
            for row in block.instructions.iter().chain(std::iter::once(
                selected_instructions::terminator_instruction(&block.terminator),
            )) {
                preceding.push((row.id, previous));
                previous = Some(row);
                for value in &row.operands {
                    if matches!(
                        value.access,
                        RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                    ) {
                        let slot = definitions
                            .get_mut(value.virtual_register.0 as usize)
                            .ok_or(Error::Mismatch("installation definition has no register"))?;
                        if slot.replace(row).is_some() {
                            return Err(Error::Mismatch(
                                "installation replay requires a unique register definition",
                            ));
                        }
                    }
                }
            }
        }
        if preceding.len() > 1 && !preceding.is_sorted_by_key(|row| row.0) {
            preceding.sort_unstable_by_key(|row| row.0);
        }
        let count = definitions.len();
        Ok(Self {
            function,
            graph,
            definitions,
            preceding,
            memo: vec![None; count],
            active: vec![false; count],
            spills: super::spill_values::SpillValues::new(function).map_err(Error::Mismatch)?,
        })
    }
    pub fn input(&mut self, row: &SelectedInstruction, index: u16) -> Result<Expr, Error> {
        let register = operand(row, index)?;
        self.require_available(register, row.id)?;
        self.value(register)
    }
    fn loaded(&mut self, row: &SelectedInstruction, offset: u32, bytes: u8) -> Result<Expr, Error> {
        let address = self.input(row, 0)?;
        if let Word::Frame(FrameStorageSlotId::Local(
            home @ selected_instructions::LocalStorageSlotId::Spill { .. },
        )) = address.word()
        {
            if bytes != 8 || offset != 0 {
                return Err(Error::Mismatch(
                    "spill reload changes the stored word width or offset",
                ));
            }
            let writer = self.spills.writer(row.id, *home).map_err(Error::Mismatch)?;
            return self.input(writer, 0);
        }
        Ok(Expr::new(Word::Load {
            address: address.offset(offset),
            bytes,
            instruction: Some(row.id),
        }))
    }
    fn require_available(
        &self,
        register: VirtualRegisterId,
        use_at: SelectedInstructionId,
    ) -> Result<(), Error> {
        let definition = self
            .definitions
            .get(register.0 as usize)
            .ok_or(Error::Mismatch("installation use names a missing register"))?;
        if let Some(definition) = definition {
            if !self.graph.precedes(definition.id, use_at)? {
                return Err(Error::Mismatch(
                    "installation uses a value before its definition on this path",
                ));
            }
        } else {
            let register = self
                .function
                .virtual_register(register)
                .ok_or(Error::Mismatch("installation input register is missing"))?;
            if let VirtualRegisterOrigin::BlockParameter { block, .. } = register.origin {
                if !self.graph.block_dominates(block, use_at)? {
                    return Err(Error::Mismatch(
                        "installation uses a block parameter outside its incoming scope",
                    ));
                }
            } else if !self.function.is_entry_register(register) {
                return Err(Error::Mismatch(
                    "installation input has no definition or entry supply",
                ));
            }
        }
        Ok(())
    }
    pub fn defining_instruction(
        &self,
        register: VirtualRegisterId,
    ) -> Result<SelectedInstructionId, Error> {
        self.definitions
            .get(register.0 as usize)
            .and_then(|row| *row)
            .map(|row| row.id)
            .ok_or(Error::Mismatch(
                "installation result register has no actual defining instruction",
            ))
    }
    pub fn value(&mut self, register: VirtualRegisterId) -> Result<Expr, Error> {
        let index = register.0 as usize;
        if let Some(value) = self.memo.get(index).and_then(|value| value.clone()) {
            return Ok(value);
        }
        let active = self.active.get_mut(index).ok_or(Error::Mismatch(
            "installation expression references missing register",
        ))?;
        if *active {
            return Err(Error::Mismatch(
                "installation expression has cyclic definitions",
            ));
        }
        *active = true;
        let row = self.definitions[index];
        let value = if let Some(row) = row {
            self.definition(row, register)?
        } else {
            match self
                .function
                .virtual_register(register)
                .ok_or(Error::Mismatch("installation input register is missing"))?
                .origin
            {
                VirtualRegisterOrigin::StructuralParameter {
                    place,
                    parameter_index,
                } => {
                    let parameter = self
                        .function
                        .structural
                        .as_ref()
                        .and_then(|row| row.parameters.get(parameter_index))
                        .ok_or(Error::Mismatch(
                            "installation parameter lost its structural declaration",
                        ))?;
                    if parameter.semantic.place != place {
                        return Err(Error::Mismatch(
                            "installation parameter names different source storage",
                        ));
                    }
                    Expr::new(Word::Parameter(place))
                }
                VirtualRegisterOrigin::EntryParameter { source_value, .. }
                | VirtualRegisterOrigin::BlockParameter { source_value, .. } => {
                    Expr::new(Word::Value(source_value))
                }
                VirtualRegisterOrigin::ActivationOwner
                | VirtualRegisterOrigin::InstructionScratch { .. }
                | VirtualRegisterOrigin::StructuralObservation { .. }
                | VirtualRegisterOrigin::ScalarAbiAddress { .. }
                | VirtualRegisterOrigin::SpillAddress { .. }
                | VirtualRegisterOrigin::AbiTransport { .. }
                | VirtualRegisterOrigin::InstructionResult { .. } => {
                    return Err(Error::Mismatch(
                        "installation expression has no definition or admitted input",
                    ));
                }
            }
        };
        self.active[index] = false;
        self.memo[index] = Some(value.clone());
        Ok(value)
    }
    fn definition(
        &mut self,
        row: &SelectedInstruction,
        register: VirtualRegisterId,
    ) -> Result<Expr, Error> {
        // Fail-closed refusal of all unsupported SelectedInstructionKind variants.
        #[allow(clippy::wildcard_enum_match_arm)]
        Ok(match &row.kind {
            Kind::MaterializeI64 { value } => Expr::constant(match value {
                IntegerValue::Unsigned(value) => u64::try_from(*value)
                    .map_err(|_| Error::Mismatch("installation constant exceeds machine word"))?,
                IntegerValue::Signed(value) => i64::try_from(*value).map_err(|_| {
                    Error::Mismatch("installation signed constant exceeds machine word")
                })? as u64,
            }),
            Kind::CopyI64 => self.input(row, 0)?,
            Kind::FrameAddress {
                slot: FrameStorageSlotId::ActivationBase,
                byte_offset,
            } => {
                if *byte_offset != 0 {
                    return Err(Error::Mismatch(
                        "activation base observation has a displacement",
                    ));
                }
                Expr::new(Word::RootBoundary {
                    kind: RootBoundary::ActivationBase,
                    instruction: Some(row.id),
                })
            }
            Kind::ImageAddress {
                reference: SelectedImageAddressReference::RetainedEntryStorageStart,
            } => Expr::new(Word::RootBoundary {
                kind: RootBoundary::RetainedStart,
                instruction: Some(row.id),
            }),
            Kind::FrameAddress { slot, byte_offset } => {
                Expr::new(Word::Frame(*slot)).offset(*byte_offset)
            }
            Kind::ImageAddress { reference } => Expr::new(Word::Image(*reference)),
            Kind::AddressOffset { byte_offset } => self.input(row, 0)?.offset(*byte_offset),
            Kind::Load8 { byte_offset } => self.loaded(row, *byte_offset, 1)?,
            Kind::Load16 { byte_offset } => self.loaded(row, *byte_offset, 2)?,
            Kind::Load32 { byte_offset } => self.loaded(row, *byte_offset, 4)?,
            Kind::Load64 { byte_offset } => self.loaded(row, *byte_offset, 8)?,
            Kind::WrappingAddI64 | Kind::ByteViewAddress => self.binary(row, Binary::Add)?,
            Kind::AddShiftedLeftI64 { shift } if (1..=63).contains(shift) => Expr::binary(
                Binary::Add,
                self.input(row, 0)?,
                Expr::binary(
                    Binary::Left,
                    self.input(row, 1)?,
                    Expr::constant(u64::from(*shift)),
                ),
            ),
            Kind::WrappingSubtractI64 => self.binary(row, Binary::Subtract)?,
            Kind::WrappingSubtractI64Immediate { immediate } => {
                let imm = match immediate {
                    IntegerValue::Unsigned(value) => u64::try_from(*value).map_err(|_| {
                        Error::Mismatch("installation immediate exceeds machine word")
                    })?,
                    IntegerValue::Signed(value) => i64::try_from(*value).map_err(|_| {
                        Error::Mismatch("installation signed immediate exceeds machine word")
                    })? as u64,
                };
                Expr::binary(Binary::Subtract, self.input(row, 0)?, Expr::constant(imm))
            }
            Kind::WrappingMultiplyI64 => self.binary(row, Binary::Multiply)?,
            Kind::MultiplyAddI64 => Expr::binary(
                Binary::Add,
                self.input(row, 2)?,
                Expr::binary(Binary::Multiply, self.input(row, 0)?, self.input(row, 1)?),
            ),
            Kind::ShiftedAluI32 {
                op: alu_op,
                shift_kind,
                shift,
            }
            | Kind::ShiftedAluI64 {
                op: alu_op,
                shift_kind,
                shift,
            } if *shift
                < (if matches!(row.kind, Kind::ShiftedAluI32 { .. }) {
                    32
                } else {
                    64
                }) =>
            {
                let narrow = matches!(row.kind, Kind::ShiftedAluI32 { .. });
                let alu = match alu_op {
                    selected_instructions::ShiftedAluOp::Add => Binary::Add,
                    selected_instructions::ShiftedAluOp::Subtract => Binary::Subtract,
                    selected_instructions::ShiftedAluOp::BitwiseAnd => Binary::And,
                    selected_instructions::ShiftedAluOp::BitwiseOr => Binary::Or,
                    selected_instructions::ShiftedAluOp::BitwiseXor => Binary::Xor,
                };
                let right_operand = self.input(row, 1)?;
                let left_operand = self.input(row, 0)?;
                if narrow {
                    Expr::binary(
                        alu,
                        left_operand,
                        Expr::shifted_word(right_operand, *shift_kind, *shift),
                    )
                    .low_word()
                } else {
                    Expr::binary(
                        alu,
                        left_operand,
                        Expr::shifted(right_operand, *shift_kind, *shift),
                    )
                }
            }
            Kind::BitwiseAndI64 => self.binary(row, Binary::And)?,
            Kind::BitwiseAndI64Mask { width } if (1..=63).contains(width) => Expr::binary(
                Binary::And,
                self.input(row, 0)?,
                Expr::constant((1u64 << *width) - 1),
            ),
            Kind::ExtractBitsU64 { shift, width }
                if *shift >= 1 && *width >= 1 && u16::from(*shift) + u16::from(*width) <= 64 =>
            {
                let shifted = Expr::binary(
                    Binary::Right,
                    self.input(row, 0)?,
                    Expr::constant(u64::from(*shift)),
                );
                if *width == 64 {
                    shifted
                } else {
                    Expr::binary(Binary::And, shifted, Expr::constant((1u64 << *width) - 1))
                }
            }
            Kind::BitwiseAndI64Immediate { mask } => {
                Expr::binary(Binary::And, self.input(row, 0)?, Expr::constant(*mask))
            }
            Kind::BitwiseOrI64 => self.binary(row, Binary::Or)?,
            Kind::BitwiseOrI64Immediate { mask } => {
                Expr::binary(Binary::Or, self.input(row, 0)?, Expr::constant(*mask))
            }
            Kind::BitwiseXorI64 => self.binary(row, Binary::Xor)?,
            Kind::BitwiseXorI64Immediate { mask } => {
                Expr::binary(Binary::Xor, self.input(row, 0)?, Expr::constant(*mask))
            }
            Kind::WrappingShiftLeftI64 => self.binary(row, Binary::Left)?,
            Kind::ShiftLeftI64Immediate { shift } if (1..=63).contains(shift) => Expr::binary(
                Binary::Left,
                self.input(row, 0)?,
                Expr::constant(u64::from(*shift)),
            ),
            Kind::WrappingShiftRightU64 => self.binary(row, Binary::Right)?,
            Kind::ShiftRightU64Immediate { shift } if (1..=63).contains(shift) => Expr::binary(
                Binary::Right,
                self.input(row, 0)?,
                Expr::constant(u64::from(*shift)),
            ),
            Kind::RotateRightI64Immediate { shift } if (1..=63).contains(shift) => {
                let source = self.input(row, 0)?;
                Expr::binary(
                    Binary::Or,
                    Expr::binary(
                        Binary::Right,
                        source.clone(),
                        Expr::constant(u64::from(*shift)),
                    ),
                    Expr::binary(Binary::Left, source, Expr::constant(u64::from(64 - *shift))),
                )
            }
            Kind::RotateRightI32Immediate { shift } if (1..=31).contains(shift) => {
                let source = Expr::binary(
                    Binary::And,
                    self.input(row, 0)?,
                    Expr::constant(0xffff_ffff),
                );
                Expr::binary(
                    Binary::And,
                    Expr::binary(
                        Binary::Or,
                        Expr::binary(
                            Binary::Right,
                            source.clone(),
                            Expr::constant(u64::from(*shift)),
                        ),
                        Expr::binary(Binary::Left, source, Expr::constant(u64::from(32 - *shift))),
                    ),
                    Expr::constant(0xffff_ffff),
                )
            }
            Kind::MaterializeBooleanEqual
            | Kind::MaterializeBooleanU64LessThan
            | Kind::MaterializeBooleanU64LessOrEqual => {
                let compare = self
                    .preceding
                    .binary_search_by_key(&row.id, |entry| entry.0)
                    .ok()
                    .and_then(|index| self.preceding[index].1)
                    .ok_or(Error::Mismatch("installation Boolean has no comparison"))?;
                let kind = if row.kind == Kind::MaterializeBooleanEqual {
                    Binary::Equal
                } else if row.kind == Kind::MaterializeBooleanU64LessThan {
                    Binary::Less
                } else {
                    Binary::AtMost
                };
                // Fail-closed refusal of all non-comparison SelectedInstructionKind variants.
                #[allow(clippy::wildcard_enum_match_arm)]
                match &compare.kind {
                    Kind::TestShiftedI32 { shift_kind, shift }
                        if *shift < 32 && kind == Binary::Equal =>
                    {
                        Expr::binary(
                            Binary::Equal,
                            Expr::binary(
                                Binary::And,
                                self.input(compare, 0)?.low_word(),
                                Expr::shifted_word(self.input(compare, 1)?, *shift_kind, *shift),
                            ),
                            Expr::constant(0),
                        )
                    }
                    Kind::CompareShiftedI32 { shift_kind, shift } if *shift < 32 => Expr::binary(
                        kind,
                        self.input(compare, 0)?.low_word(),
                        Expr::shifted_word(self.input(compare, 1)?, *shift_kind, *shift),
                    ),
                    Kind::TestShiftedI64 { shift_kind, shift }
                        if *shift < 64 && kind == Binary::Equal =>
                    {
                        Expr::binary(
                            Binary::Equal,
                            Expr::binary(
                                Binary::And,
                                self.input(compare, 0)?,
                                Expr::shifted(self.input(compare, 1)?, *shift_kind, *shift),
                            ),
                            Expr::constant(0),
                        )
                    }
                    Kind::CompareShiftedI64 { shift_kind, shift } if *shift < 64 => Expr::binary(
                        kind,
                        self.input(compare, 0)?,
                        Expr::shifted(self.input(compare, 1)?, *shift_kind, *shift),
                    ),
                    Kind::CompareI64 => self.binary(compare, kind)?,
                    Kind::CompareI64Zero => {
                        Expr::binary(kind, self.input(compare, 0)?, Expr::constant(0))
                    }
                    Kind::CompareI64Immediate { immediate } => {
                        let imm = match immediate {
                            IntegerValue::Unsigned(value) => {
                                u64::try_from(*value).map_err(|_| {
                                    Error::Mismatch("installation immediate exceeds machine word")
                                })?
                            }
                            IntegerValue::Signed(value) => i64::try_from(*value).map_err(|_| {
                                Error::Mismatch(
                                    "installation signed immediate exceeds machine word",
                                )
                            })? as u64,
                        };
                        Expr::binary(kind, self.input(compare, 0)?, Expr::constant(imm))
                    }
                    _ => {
                        return Err(Error::Mismatch(
                            "installation Boolean does not read the expected comparison flags",
                        ));
                    }
                }
            }
            Kind::InstalledInterruptCpuCheck { gdt_bytes } => {
                if operand(row, 3)? != register {
                    return Err(Error::Mismatch(
                        "CPU check scratch is not its Boolean result",
                    ));
                }
                Expr::new(Word::Cpu {
                    gdt: self.input(row, 0)?,
                    task: self.input(row, 1)?,
                    scratch: self.input(row, 2)?,
                    bytes: *gdt_bytes,
                })
            }
            Kind::CallScalar { .. } => {
                if row.operands.last().map(|value| value.virtual_register) != Some(register) {
                    return Err(Error::Mismatch(
                        "installation call scratch is not its result",
                    ));
                }
                Expr::new(Word::Call(row.id))
            }
            _ => {
                return Err(Error::Mismatch(
                    "installation expression uses an unsupported selected definition",
                ));
            }
        })
    }
    fn binary(&mut self, row: &SelectedInstruction, kind: Binary) -> Result<Expr, Error> {
        Ok(Expr::binary(kind, self.input(row, 0)?, self.input(row, 1)?))
    }
}
