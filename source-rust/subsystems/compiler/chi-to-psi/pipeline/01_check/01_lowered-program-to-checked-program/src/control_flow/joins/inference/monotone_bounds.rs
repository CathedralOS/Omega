// Monotone join input bound discovery across loop edges and recurrences.

use super::*;

impl MonotoneInputBounds {
    pub(super) fn value_slot(tables: &MachineTables, value: ValueId) -> Option<usize> {
        usize::try_from(value.get().checked_sub(1)?)
            .ok()
            .filter(|at| *at < tables.values.len())
    }

    pub(super) fn compute(
        machine: &TerminalMachine,
        tables: &MachineTables,
        graph: &Graph,
        view_roots: &ForwardedViewRoots,
    ) -> Checked<Self> {
        use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue};
        use terminal_check_tables::values::ValueOrigin;

        if machine.contract.ensures.is_empty()
            || !machine.blocks.iter().any(|block| {
                block
                    .parameters
                    .iter()
                    .any(|param| matches!(param.scalar_type, ScalarType::Integer(_)))
            })
        {
            return Ok(Self {
                entries: Vec::new(),
            });
        }

        // Collect integer machine parameters and formal view extents named in `ensures`.
        let mut tracked: Vec<(ValueId, IntegerType, Option<semantic_vocabulary::PlaceId>)> =
            Vec::new();
        let mut push_tracked =
            |value: ValueId,
             integer: IntegerType,
             formal_view: Option<semantic_vocabulary::PlaceId>| {
                if !tracked.iter().any(|(existing, _, _)| *existing == value) {
                    tracked.push((value, integer, formal_view));
                }
            };
        for clause in &machine.contract.ensures {
            clause.proposition.visit_value_ids(|value| {
                if let Some(row) = tables.values.get(value)
                    && row.rigid.is_none()
                    && matches!(row.origin, ValueOrigin::MachineParameter { .. })
                    && let ScalarType::Integer(integer) = row.scalar_type
                {
                    push_tracked(value, integer, None);
                }
            });
            clause.proposition.visit_scalar_terms(|term| {
                if let ScalarTerm::ViewExtent {
                    root,
                    path,
                    scalar_type,
                } = term
                    && path.is_empty()
                    && machine.signature_structural_parameter(*root).is_some()
                    && let Some((value, ScalarType::Integer(integer))) =
                        formal_extent_snapshot(tables, *root)
                    && integer == *scalar_type
                {
                    push_tracked(value, integer, Some(*root));
                }
            });
        }
        if tracked.is_empty() {
            return Ok(Self {
                entries: Vec::new(),
            });
        }

        let rpo = graph.reverse_postorder()?;
        let block_count = machine.blocks.len();
        let mut reachable = crate::storage::places::InlineBitset::new();
        for &block in rpo {
            if let Some(block_index) = usize::try_from(block.get().saturating_sub(1))
                .ok()
                .filter(|block_index| *block_index < block_count)
            {
                reachable.insert(block_index);
            }
        }

        let value_count = tables.values.len();
        let mut const_int: Vec<Option<IntegerValue>> = vec![None; value_count];
        // For unsigned integer values `v`, `diff_bound[v] = Some((minuend, subtrahend))`
        // records that `0 <= v <= minuend - subtrahend` (from `ExactIntegerSubtract`,
        // preserved under unsigned division, right shift, and remainder), so
        // `subtrahend + v <= minuend`.
        let mut diff_bound: Vec<Option<(ValueId, ValueId)>> = vec![None; value_count];
        for &block_id in rpo {
            let block = &machine.blocks[usize::try_from(block_id.get() - 1).expect("dense block")];
            for operation in &block.operations {
                let Some(result) = operation.result.as_scalar() else {
                    continue;
                };
                let Some(at) = Self::value_slot(tables, result.id) else {
                    continue;
                };
                match &operation.kind {
                    terminal_psi::OperationKind::IntegerConstant { value } => {
                        const_int[at] = Some(*value);
                    }
                    terminal_psi::OperationKind::ExactIntegerSubtract { left, right, .. }
                        if matches!(
                            result.scalar_type,
                            ScalarType::Integer(int_ty) if int_ty.sign() == IntegerSign::Unsigned
                        ) =>
                    {
                        diff_bound[at] = Some((*left, *right));
                    }
                    terminal_psi::OperationKind::ExactIntegerDivide { left, .. }
                    | terminal_psi::OperationKind::ExactIntegerRemainder { left, .. }
                    | terminal_psi::OperationKind::ExactIntegerShiftRight { value: left, .. }
                        if matches!(
                            result.scalar_type,
                            ScalarType::Integer(int_ty) if int_ty.sign() == IntegerSign::Unsigned
                        ) =>
                    {
                        if let Some(left_at) = Self::value_slot(tables, *left) {
                            diff_bound[at] = diff_bound[left_at];
                        }
                    }
                    terminal_psi::OperationKind::CpuSupports { .. }
                    | terminal_psi::OperationKind::ActivateTaskRegister { .. }
                    | terminal_psi::OperationKind::PackedIntegerUnary { .. }
                    | terminal_psi::OperationKind::PackedIntegerBinary { .. }
                    | terminal_psi::OperationKind::PackedIntegerTernary { .. }
                    | terminal_psi::OperationKind::PackedFloatUnary { .. }
                    | terminal_psi::OperationKind::PackedFloatBinary { .. }
                    | terminal_psi::OperationKind::PackedFloatTernary { .. }
                    | terminal_psi::OperationKind::ReadTaskRegister { .. }
                    | terminal_psi::OperationKind::ReloadSegmentDescriptors { .. }
                    | terminal_psi::OperationKind::ReadSegmentSelector { .. }
                    | terminal_psi::OperationKind::ReadScalarApplication { .. }
                    | terminal_psi::OperationKind::EstablishNativeCodeLayout { .. }
                    | terminal_psi::OperationKind::MachineAddress { .. }
                    | terminal_psi::OperationKind::BorrowAt { .. }
                    | terminal_psi::OperationKind::UpgradeMutability { .. }
                    | terminal_psi::OperationKind::StorageAddress { .. }
                    | terminal_psi::OperationKind::StorageAlignment { .. }
                    | terminal_psi::OperationKind::FixedArrayLength { .. }
                    | terminal_psi::OperationKind::GlobalDescriptorTable { .. }
                    | terminal_psi::OperationKind::FxState { .. }
                    | terminal_psi::OperationKind::EstablishAccessReference { .. }
                    | terminal_psi::OperationKind::EstablishReference { .. }
                    | terminal_psi::OperationKind::ReleaseReference { .. }
                    | terminal_psi::OperationKind::EstablishScalarArray { .. }
                    | terminal_psi::OperationKind::EstablishActivationClaim { .. }
                    | terminal_psi::OperationKind::ReleaseActivationClaim { .. }
                    | terminal_psi::OperationKind::SplitActivationClaim { .. }
                    | terminal_psi::OperationKind::MergeActivationClaim { .. }
                    | terminal_psi::OperationKind::EstablishStructuralArray { .. }
                    | terminal_psi::OperationKind::EstablishZeroedStructural { .. }
                    | terminal_psi::OperationKind::EstablishStructuralLocal { .. }
                    | terminal_psi::OperationKind::EstablishPrimitiveLocal { .. }
                    | terminal_psi::OperationKind::PrimitiveScalarRead { .. }
                    | terminal_psi::OperationKind::StructuralByteSequenceFieldLength { .. }
                    | terminal_psi::OperationKind::StructuralByteSequenceFieldByteStore {
                        ..
                    }
                    | terminal_psi::OperationKind::WriteOnlyPrimitiveStore { .. }
                    | terminal_psi::OperationKind::ByteSequenceStore { .. }
                    | terminal_psi::OperationKind::StructuralByteSequenceFieldStore { .. }
                    | terminal_psi::OperationKind::StructuralByteViewFieldStore { .. }
                    | terminal_psi::OperationKind::StructuralByteSequenceFieldRead { .. }
                    | terminal_psi::OperationKind::StructuralScalarFieldStore { .. }
                    | terminal_psi::OperationKind::MoveStructuralField { .. }
                    | terminal_psi::OperationKind::StoreStructuralField { .. }
                    | terminal_psi::OperationKind::EstablishScalarCase { .. }
                    | terminal_psi::OperationKind::EstablishStructuralCase { .. }
                    | terminal_psi::OperationKind::StructuralCaseMembership { .. }
                    | terminal_psi::OperationKind::MoveStructuralValue { .. }
                    | terminal_psi::OperationKind::DecomposeStructuralValue { .. }
                    | terminal_psi::OperationKind::TransformContent { .. }
                    | terminal_psi::OperationKind::StructuralLeafCopy { .. }
                    | terminal_psi::OperationKind::StructuralCaseLeafCopy { .. }
                    | terminal_psi::OperationKind::EstablishByteSequenceConcatenation { .. }
                    | terminal_psi::OperationKind::EstablishByteSequenceLiteral { .. }
                    | terminal_psi::OperationKind::ByteSequenceLength { .. }
                    | terminal_psi::OperationKind::ByteSequenceRead { .. }
                    | terminal_psi::OperationKind::ByteSequenceWrite { .. }
                    | terminal_psi::OperationKind::ByteSequenceSubslice { .. }
                    | terminal_psi::OperationKind::ByteSequencePredicate { .. }
                    | terminal_psi::OperationKind::ByteSequenceEqual { .. }
                    | terminal_psi::OperationKind::EstablishElementView { .. }
                    | terminal_psi::OperationKind::EstablishMutableElementView { .. }
                    | terminal_psi::OperationKind::ElementViewLength { .. }
                    | terminal_psi::OperationKind::ElementViewRead { .. }
                    | terminal_psi::OperationKind::ElementViewSubslice { .. }
                    | terminal_psi::OperationKind::ElementViewFixedArray { .. }
                    | terminal_psi::OperationKind::ElementViewWrite { .. }
                    | terminal_psi::OperationKind::EstablishTrivialAffineLocal { .. }
                    | terminal_psi::OperationKind::EstablishRecord { .. }
                    | terminal_psi::OperationKind::SelectMachine { .. }
                    | terminal_psi::OperationKind::CallMachine { .. }
                    | terminal_psi::OperationKind::Call { .. }
                    | terminal_psi::OperationKind::CallUnit { .. }
                    | terminal_psi::OperationKind::CallStructuralScalar { .. }
                    | terminal_psi::OperationKind::CallStructural { .. }
                    | terminal_psi::OperationKind::CallStructuralWithScalarArguments { .. }
                    | terminal_psi::OperationKind::BoundaryCall { .. }
                    | terminal_psi::OperationKind::PortWrite { .. }
                    | terminal_psi::OperationKind::RegisterAccess { .. }
                    | terminal_psi::OperationKind::BooleanConstant { .. }
                    | terminal_psi::OperationKind::IeeeFloatConstant { .. }
                    | terminal_psi::OperationKind::FloatResultPolicy { .. }
                    | terminal_psi::OperationKind::IeeeFloatCompare { .. }
                    | terminal_psi::OperationKind::ScalarRepresentationView { .. }
                    | terminal_psi::OperationKind::NearestIeeeFloatFusedMultiplyAdd { .. }
                    | terminal_psi::OperationKind::ScalarStructuralField { .. }
                    | terminal_psi::OperationKind::BooleanNot { .. }
                    | terminal_psi::OperationKind::BooleanEqual { .. }
                    | terminal_psi::OperationKind::IntegerEqual { .. }
                    | terminal_psi::OperationKind::IntegerLessThan { .. }
                    | terminal_psi::OperationKind::IntegerLessOrEqual { .. }
                    | terminal_psi::OperationKind::IntegerBitwiseNot { .. }
                    | terminal_psi::OperationKind::IntegerBitOp { .. }
                    | terminal_psi::OperationKind::IntegerWiden { .. }
                    | terminal_psi::OperationKind::IntegerExactCast { .. }
                    | terminal_psi::OperationKind::IntegerBitwiseAnd { .. }
                    | terminal_psi::OperationKind::IntegerBitwiseOr { .. }
                    | terminal_psi::OperationKind::IntegerBitwiseXor { .. }
                    | terminal_psi::OperationKind::WrappingIntegerShiftLeft { .. }
                    | terminal_psi::OperationKind::WrappingIntegerShiftRight { .. }
                    | terminal_psi::OperationKind::ExactIntegerShiftLeft { .. }
                    | terminal_psi::OperationKind::ExactIntegerShiftRight { .. }
                    | terminal_psi::OperationKind::ExactIntegerAdd { .. }
                    | terminal_psi::OperationKind::ExactIntegerSubtract { .. }
                    | terminal_psi::OperationKind::ExactIntegerMultiply { .. }
                    | terminal_psi::OperationKind::ExactIntegerDivide { .. }
                    | terminal_psi::OperationKind::ExactIntegerRemainder { .. }
                    | terminal_psi::OperationKind::WrappingIntegerDivide { .. }
                    | terminal_psi::OperationKind::WrappingIntegerRemainder { .. }
                    | terminal_psi::OperationKind::SaturatingIntegerDivide { .. }
                    | terminal_psi::OperationKind::SaturatingIntegerRemainder { .. }
                    | terminal_psi::OperationKind::WrappingIntegerAdd { .. }
                    | terminal_psi::OperationKind::SaturatingIntegerAdd { .. }
                    | terminal_psi::OperationKind::WrappingIntegerSubtract { .. }
                    | terminal_psi::OperationKind::SaturatingIntegerSubtract { .. }
                    | terminal_psi::OperationKind::WrappingIntegerMultiply { .. }
                    | terminal_psi::OperationKind::SaturatingIntegerMultiply { .. }
                    | terminal_psi::OperationKind::TrappingInteger { .. }
                    | terminal_psi::OperationKind::AtomicAccess { .. }
                    | terminal_psi::OperationKind::ScalarSelect { .. }
                    | terminal_psi::OperationKind::ScalarClassify { .. }
                    | terminal_psi::OperationKind::ScalarDeclassify { .. }
                    | terminal_psi::OperationKind::ReclassifyStorage { .. }
                    | terminal_psi::OperationKind::AtomicFence { .. } => {}
                }
            }
        }

        // Incoming arguments per reachable integer block parameter.
        let mut incoming: Vec<Option<(IntegerType, Vec<Option<ValueId>>)>> =
            vec![None; value_count];
        for &block_id in rpo {
            let block = &machine.blocks[usize::try_from(block_id.get() - 1).expect("dense block")];
            for param in &block.parameters {
                if let ScalarType::Integer(integer) = param.scalar_type
                    && let Some(at) = Self::value_slot(tables, param.id)
                {
                    incoming[at] = Some((integer, Vec::new()));
                }
            }
        }
        for &block_id in rpo {
            let block = &machine.blocks[usize::try_from(block_id.get() - 1).expect("dense block")];
            let mut record = |target: BlockId, args: &[ValueId]| {
                let Some(dest_pos) =
                    usize::try_from(target.get().saturating_sub(1))
                        .ok()
                        .filter(|block_index| {
                            *block_index < block_count && reachable.contains(*block_index)
                        })
                else {
                    return;
                };
                let dest = &machine.blocks[dest_pos];
                for (param_index, param) in dest.parameters.iter().enumerate() {
                    if let Some((_, rows)) =
                        Self::value_slot(tables, param.id).and_then(|at| incoming[at].as_mut())
                    {
                        rows.push(args.get(param_index).copied());
                    }
                }
            };
            match &block.terminator {
                terminal_psi::Terminator::Jump {
                    target, arguments, ..
                } => record(*target, arguments),
                terminal_psi::Terminator::Conditional {
                    when_true,
                    when_false,
                    ..
                } => {
                    record(when_true.target, &when_true.arguments);
                    record(when_false.target, &when_false.arguments);
                }
                terminal_psi::Terminator::StructuralCase { cases, .. } => {
                    for case in cases {
                        record(case.target, &[]);
                    }
                }
                terminal_psi::Terminator::EliminateEmpty { .. }
                | terminal_psi::Terminator::InvokeNoNormal { .. }
                | terminal_psi::Terminator::ExternalCompletion { .. }
                | terminal_psi::Terminator::Return { .. }
                | terminal_psi::Terminator::ReturnUnit { .. }
                | terminal_psi::Terminator::ReturnStructural { .. }
                | terminal_psi::Terminator::Crash { .. }
                | terminal_psi::Terminator::PrivilegeExit { .. } => {}
            }
        }

        let is_zero = |value: ValueId| -> bool {
            Self::value_slot(tables, value)
                .and_then(|at| const_int[at])
                .is_some_and(|int_value| {
                    matches!(
                        int_value,
                        IntegerValue::Unsigned(0) | IntegerValue::Signed(0)
                    )
                })
        };
        let is_nonneg_const = |value: ValueId| -> bool {
            Self::value_slot(tables, value)
                .and_then(|at| const_int[at])
                .is_some_and(|int_value| match int_value {
                    IntegerValue::Unsigned(_) => true,
                    IntegerValue::Signed(signed) => signed >= 0,
                })
        };
        let is_nonpos_const = |value: ValueId| -> bool {
            Self::value_slot(tables, value)
                .and_then(|at| const_int[at])
                .is_some_and(|int_value| match int_value {
                    IntegerValue::Unsigned(unsigned) => unsigned == 0,
                    IntegerValue::Signed(signed) => signed <= 0,
                })
        };

        #[derive(Clone, Copy)]
        enum MonotoneOpKind {
            UnsignedAdd {
                left: Option<usize>,
                right: Option<usize>,
                left_zero: bool,
                right_zero: bool,
                left_diff_minuend: Option<usize>,
                right_diff_minuend: Option<usize>,
            },
            SignedAdd {
                left: Option<usize>,
                right: Option<usize>,
                left_nonneg: bool,
                right_nonneg: bool,
                left_nonpos: bool,
                right_nonpos: bool,
            },
            UnsignedSub {
                left: Option<usize>,
                right_zero: bool,
            },
            SignedSub {
                left: Option<usize>,
                right_nonpos: bool,
                right_nonneg: bool,
            },
            UnsignedHiCopy {
                left: Option<usize>,
            },
            ViewLength {
                formal_place: semantic_vocabulary::PlaceId,
                exact: bool,
            },
        }

        #[derive(Clone, Copy)]
        struct MonotoneOp {
            res_slot: usize,
            integer: IntegerType,
            kind: MonotoneOpKind,
        }

        impl MonotoneOp {
            fn eval(
                &self,
                lower: &crate::storage::places::InlineBitset,
                upper: &crate::storage::places::InlineBitset,
                formal_view: Option<semantic_vocabulary::PlaceId>,
            ) -> (bool, bool) {
                let is_lower = |slot: Option<usize>| slot.is_some_and(|at| lower.contains(at));
                let is_upper = |slot: Option<usize>| slot.is_some_and(|at| upper.contains(at));
                match self.kind {
                    MonotoneOpKind::UnsignedAdd {
                        left,
                        right,
                        left_zero,
                        right_zero,
                        left_diff_minuend,
                        right_diff_minuend,
                    } => (
                        is_lower(left) || is_lower(right),
                        (is_upper(left) && right_zero)
                            || (is_upper(right) && left_zero)
                            || is_upper(left_diff_minuend)
                            || is_upper(right_diff_minuend),
                    ),
                    MonotoneOpKind::SignedAdd {
                        left,
                        right,
                        left_nonneg,
                        right_nonneg,
                        left_nonpos,
                        right_nonpos,
                    } => (
                        (is_lower(left) && right_nonneg) || (is_lower(right) && left_nonneg),
                        (is_upper(left) && right_nonpos) || (is_upper(right) && left_nonpos),
                    ),
                    MonotoneOpKind::UnsignedSub { left, right_zero } => {
                        (is_lower(left) && right_zero, is_upper(left))
                    }
                    MonotoneOpKind::SignedSub {
                        left,
                        right_nonpos,
                        right_nonneg,
                    } => (
                        is_lower(left) && right_nonpos,
                        is_upper(left) && right_nonneg,
                    ),
                    MonotoneOpKind::UnsignedHiCopy { left } => (false, is_upper(left)),
                    MonotoneOpKind::ViewLength {
                        formal_place,
                        exact,
                    } => {
                        if Some(formal_place) == formal_view {
                            (exact, true)
                        } else {
                            (false, false)
                        }
                    }
                }
            }

            fn push_dep_edges(&self, op_index: usize, dep_edges: &mut Vec<(usize, u32)>) {
                let tag = (op_index as u32) << 1;
                let mut add = |slot: Option<usize>| {
                    if let Some(at) = slot {
                        dep_edges.push((at, tag));
                    }
                };
                match self.kind {
                    MonotoneOpKind::UnsignedAdd {
                        left,
                        right,
                        left_diff_minuend,
                        right_diff_minuend,
                        ..
                    } => {
                        add(left);
                        add(right);
                        add(left_diff_minuend);
                        add(right_diff_minuend);
                    }
                    MonotoneOpKind::SignedAdd { left, right, .. } => {
                        add(left);
                        add(right);
                    }
                    MonotoneOpKind::UnsignedSub { left, .. }
                    | MonotoneOpKind::SignedSub { left, .. }
                    | MonotoneOpKind::UnsignedHiCopy { left } => add(left),
                    MonotoneOpKind::ViewLength { .. } => {}
                }
            }
        }

        // Pre-extract monotone-relevant operations once in RPO order rather than
        // rescanning every operation in the machine for each input and round.
        let mut monotone_ops: Vec<MonotoneOp> = Vec::new();
        for &block_id in rpo {
            let block = &machine.blocks[usize::try_from(block_id.get() - 1).expect("dense block")];
            for operation in &block.operations {
                let Some(result) = operation.result.as_scalar() else {
                    continue;
                };
                let ScalarType::Integer(integer) = result.scalar_type else {
                    continue;
                };
                let Some(res_slot) = Self::value_slot(tables, result.id) else {
                    continue;
                };
                let diff_minuend = |base: ValueId, delta: ValueId| -> Option<usize> {
                    Self::value_slot(tables, delta)
                        .and_then(|at| diff_bound[at])
                        .filter(|&(_, subtrahend)| subtrahend == base)
                        .and_then(|(minuend, _)| Self::value_slot(tables, minuend))
                };
                let kind = match &operation.kind {
                    terminal_psi::OperationKind::ExactIntegerAdd { left, right, .. } => {
                        match integer.sign() {
                            IntegerSign::Unsigned => Some(MonotoneOpKind::UnsignedAdd {
                                left: Self::value_slot(tables, *left),
                                right: Self::value_slot(tables, *right),
                                left_zero: is_zero(*left),
                                right_zero: is_zero(*right),
                                left_diff_minuend: diff_minuend(*left, *right),
                                right_diff_minuend: diff_minuend(*right, *left),
                            }),
                            IntegerSign::Signed => Some(MonotoneOpKind::SignedAdd {
                                left: Self::value_slot(tables, *left),
                                right: Self::value_slot(tables, *right),
                                left_nonneg: is_nonneg_const(*left),
                                right_nonneg: is_nonneg_const(*right),
                                left_nonpos: is_nonpos_const(*left),
                                right_nonpos: is_nonpos_const(*right),
                            }),
                        }
                    }
                    terminal_psi::OperationKind::ExactIntegerSubtract { left, right, .. } => {
                        match integer.sign() {
                            IntegerSign::Unsigned => Some(MonotoneOpKind::UnsignedSub {
                                left: Self::value_slot(tables, *left),
                                right_zero: is_zero(*right),
                            }),
                            IntegerSign::Signed => Some(MonotoneOpKind::SignedSub {
                                left: Self::value_slot(tables, *left),
                                right_nonpos: is_nonpos_const(*right),
                                right_nonneg: is_nonneg_const(*right),
                            }),
                        }
                    }
                    terminal_psi::OperationKind::ExactIntegerDivide { left, .. }
                    | terminal_psi::OperationKind::ExactIntegerRemainder { left, .. }
                    | terminal_psi::OperationKind::ExactIntegerShiftRight { value: left, .. }
                        if integer.sign() == IntegerSign::Unsigned =>
                    {
                        Some(MonotoneOpKind::UnsignedHiCopy {
                            left: Self::value_slot(tables, *left),
                        })
                    }
                    terminal_psi::OperationKind::ByteSequenceLength { source }
                    | terminal_psi::OperationKind::ElementViewLength { source }
                        if source.path.is_empty() =>
                    {
                        match view_roots.root(machine, source.place) {
                            Some(ViewRoot::Formal { place, exact }) => {
                                Some(MonotoneOpKind::ViewLength {
                                    formal_place: place,
                                    exact,
                                })
                            }
                            _ => None,
                        }
                    }
                    terminal_psi::OperationKind::CpuSupports { .. }
                    | terminal_psi::OperationKind::ActivateTaskRegister { .. }
                    | terminal_psi::OperationKind::PackedIntegerUnary { .. }
                    | terminal_psi::OperationKind::PackedIntegerBinary { .. }
                    | terminal_psi::OperationKind::PackedIntegerTernary { .. }
                    | terminal_psi::OperationKind::PackedFloatUnary { .. }
                    | terminal_psi::OperationKind::PackedFloatBinary { .. }
                    | terminal_psi::OperationKind::PackedFloatTernary { .. }
                    | terminal_psi::OperationKind::ReadTaskRegister { .. }
                    | terminal_psi::OperationKind::ReloadSegmentDescriptors { .. }
                    | terminal_psi::OperationKind::ReadSegmentSelector { .. }
                    | terminal_psi::OperationKind::ReadScalarApplication { .. }
                    | terminal_psi::OperationKind::EstablishNativeCodeLayout { .. }
                    | terminal_psi::OperationKind::MachineAddress { .. }
                    | terminal_psi::OperationKind::BorrowAt { .. }
                    | terminal_psi::OperationKind::UpgradeMutability { .. }
                    | terminal_psi::OperationKind::StorageAddress { .. }
                    | terminal_psi::OperationKind::StorageAlignment { .. }
                    | terminal_psi::OperationKind::FixedArrayLength { .. }
                    | terminal_psi::OperationKind::GlobalDescriptorTable { .. }
                    | terminal_psi::OperationKind::FxState { .. }
                    | terminal_psi::OperationKind::EstablishAccessReference { .. }
                    | terminal_psi::OperationKind::EstablishReference { .. }
                    | terminal_psi::OperationKind::ReleaseReference { .. }
                    | terminal_psi::OperationKind::EstablishScalarArray { .. }
                    | terminal_psi::OperationKind::EstablishActivationClaim { .. }
                    | terminal_psi::OperationKind::ReleaseActivationClaim { .. }
                    | terminal_psi::OperationKind::SplitActivationClaim { .. }
                    | terminal_psi::OperationKind::MergeActivationClaim { .. }
                    | terminal_psi::OperationKind::EstablishStructuralArray { .. }
                    | terminal_psi::OperationKind::EstablishZeroedStructural { .. }
                    | terminal_psi::OperationKind::EstablishStructuralLocal { .. }
                    | terminal_psi::OperationKind::EstablishPrimitiveLocal { .. }
                    | terminal_psi::OperationKind::PrimitiveScalarRead { .. }
                    | terminal_psi::OperationKind::StructuralByteSequenceFieldLength { .. }
                    | terminal_psi::OperationKind::StructuralByteSequenceFieldByteStore {
                        ..
                    }
                    | terminal_psi::OperationKind::WriteOnlyPrimitiveStore { .. }
                    | terminal_psi::OperationKind::ByteSequenceStore { .. }
                    | terminal_psi::OperationKind::StructuralByteSequenceFieldStore { .. }
                    | terminal_psi::OperationKind::StructuralByteViewFieldStore { .. }
                    | terminal_psi::OperationKind::StructuralByteSequenceFieldRead { .. }
                    | terminal_psi::OperationKind::StructuralScalarFieldStore { .. }
                    | terminal_psi::OperationKind::MoveStructuralField { .. }
                    | terminal_psi::OperationKind::StoreStructuralField { .. }
                    | terminal_psi::OperationKind::EstablishScalarCase { .. }
                    | terminal_psi::OperationKind::EstablishStructuralCase { .. }
                    | terminal_psi::OperationKind::StructuralCaseMembership { .. }
                    | terminal_psi::OperationKind::MoveStructuralValue { .. }
                    | terminal_psi::OperationKind::DecomposeStructuralValue { .. }
                    | terminal_psi::OperationKind::TransformContent { .. }
                    | terminal_psi::OperationKind::StructuralLeafCopy { .. }
                    | terminal_psi::OperationKind::StructuralCaseLeafCopy { .. }
                    | terminal_psi::OperationKind::EstablishByteSequenceConcatenation { .. }
                    | terminal_psi::OperationKind::EstablishByteSequenceLiteral { .. }
                    | terminal_psi::OperationKind::ByteSequenceLength { .. }
                    | terminal_psi::OperationKind::ByteSequenceRead { .. }
                    | terminal_psi::OperationKind::ByteSequenceWrite { .. }
                    | terminal_psi::OperationKind::ByteSequenceSubslice { .. }
                    | terminal_psi::OperationKind::ByteSequencePredicate { .. }
                    | terminal_psi::OperationKind::ByteSequenceEqual { .. }
                    | terminal_psi::OperationKind::EstablishElementView { .. }
                    | terminal_psi::OperationKind::EstablishMutableElementView { .. }
                    | terminal_psi::OperationKind::ElementViewLength { .. }
                    | terminal_psi::OperationKind::ElementViewRead { .. }
                    | terminal_psi::OperationKind::ElementViewSubslice { .. }
                    | terminal_psi::OperationKind::ElementViewFixedArray { .. }
                    | terminal_psi::OperationKind::ElementViewWrite { .. }
                    | terminal_psi::OperationKind::EstablishTrivialAffineLocal { .. }
                    | terminal_psi::OperationKind::EstablishRecord { .. }
                    | terminal_psi::OperationKind::SelectMachine { .. }
                    | terminal_psi::OperationKind::CallMachine { .. }
                    | terminal_psi::OperationKind::Call { .. }
                    | terminal_psi::OperationKind::CallUnit { .. }
                    | terminal_psi::OperationKind::CallStructuralScalar { .. }
                    | terminal_psi::OperationKind::CallStructural { .. }
                    | terminal_psi::OperationKind::CallStructuralWithScalarArguments { .. }
                    | terminal_psi::OperationKind::BoundaryCall { .. }
                    | terminal_psi::OperationKind::PortWrite { .. }
                    | terminal_psi::OperationKind::RegisterAccess { .. }
                    | terminal_psi::OperationKind::IntegerConstant { .. }
                    | terminal_psi::OperationKind::BooleanConstant { .. }
                    | terminal_psi::OperationKind::IeeeFloatConstant { .. }
                    | terminal_psi::OperationKind::FloatResultPolicy { .. }
                    | terminal_psi::OperationKind::IeeeFloatCompare { .. }
                    | terminal_psi::OperationKind::ScalarRepresentationView { .. }
                    | terminal_psi::OperationKind::NearestIeeeFloatFusedMultiplyAdd { .. }
                    | terminal_psi::OperationKind::ScalarStructuralField { .. }
                    | terminal_psi::OperationKind::BooleanNot { .. }
                    | terminal_psi::OperationKind::BooleanEqual { .. }
                    | terminal_psi::OperationKind::IntegerEqual { .. }
                    | terminal_psi::OperationKind::IntegerLessThan { .. }
                    | terminal_psi::OperationKind::IntegerLessOrEqual { .. }
                    | terminal_psi::OperationKind::IntegerBitwiseNot { .. }
                    | terminal_psi::OperationKind::IntegerBitOp { .. }
                    | terminal_psi::OperationKind::IntegerWiden { .. }
                    | terminal_psi::OperationKind::IntegerExactCast { .. }
                    | terminal_psi::OperationKind::IntegerBitwiseAnd { .. }
                    | terminal_psi::OperationKind::IntegerBitwiseOr { .. }
                    | terminal_psi::OperationKind::IntegerBitwiseXor { .. }
                    | terminal_psi::OperationKind::WrappingIntegerShiftLeft { .. }
                    | terminal_psi::OperationKind::WrappingIntegerShiftRight { .. }
                    | terminal_psi::OperationKind::ExactIntegerShiftLeft { .. }
                    | terminal_psi::OperationKind::ExactIntegerShiftRight { .. }
                    | terminal_psi::OperationKind::ExactIntegerMultiply { .. }
                    | terminal_psi::OperationKind::ExactIntegerDivide { .. }
                    | terminal_psi::OperationKind::ExactIntegerRemainder { .. }
                    | terminal_psi::OperationKind::WrappingIntegerDivide { .. }
                    | terminal_psi::OperationKind::WrappingIntegerRemainder { .. }
                    | terminal_psi::OperationKind::SaturatingIntegerDivide { .. }
                    | terminal_psi::OperationKind::SaturatingIntegerRemainder { .. }
                    | terminal_psi::OperationKind::WrappingIntegerAdd { .. }
                    | terminal_psi::OperationKind::SaturatingIntegerAdd { .. }
                    | terminal_psi::OperationKind::WrappingIntegerSubtract { .. }
                    | terminal_psi::OperationKind::SaturatingIntegerSubtract { .. }
                    | terminal_psi::OperationKind::WrappingIntegerMultiply { .. }
                    | terminal_psi::OperationKind::SaturatingIntegerMultiply { .. }
                    | terminal_psi::OperationKind::TrappingInteger { .. }
                    | terminal_psi::OperationKind::AtomicAccess { .. }
                    | terminal_psi::OperationKind::ScalarSelect { .. }
                    | terminal_psi::OperationKind::ScalarClassify { .. }
                    | terminal_psi::OperationKind::ScalarDeclassify { .. }
                    | terminal_psi::OperationKind::ReclassifyStorage { .. }
                    | terminal_psi::OperationKind::AtomicFence { .. } => None,
                };
                if let Some(kind) = kind {
                    monotone_ops.push(MonotoneOp {
                        res_slot,
                        integer,
                        kind,
                    });
                }
            }
        }

        let incoming_slots: Vec<Option<(IntegerType, Vec<Option<usize>>)>> = incoming
            .into_iter()
            .map(|row| {
                row.map(|(integer, args)| {
                    let resolved = args
                        .into_iter()
                        .map(|arg| arg.and_then(|value_id| Self::value_slot(tables, value_id)))
                        .collect();
                    (integer, resolved)
                })
            })
            .collect();

        let mut entries = Vec::with_capacity(tracked.len());
        let mut worklist: Vec<usize> = Vec::new();
        let mut in_worklist = crate::storage::places::InlineBitset::new();
        let mut params: Vec<usize> = Vec::new();
        let mut relevant_ops: Vec<MonotoneOp> = Vec::new();
        let mut dep_edges: Vec<(usize, u32)> = Vec::new();
        let mut dep_offsets: Vec<usize> = Vec::new();
        let mut dep_targets: Vec<u32> = Vec::new();
        for (input_val, integer, formal_view) in tracked {
            let Some(input_slot) = Self::value_slot(tables, input_val) else {
                continue;
            };
            let mut lower = crate::storage::places::InlineBitset::new();
            let mut upper = crate::storage::places::InlineBitset::new();
            lower.insert(input_slot);
            upper.insert(input_slot);

            // Start block parameters of matching integer type optimistically.
            params.clear();
            for (slot, row) in incoming_slots.iter().enumerate() {
                if let Some((param_int, args)) = row
                    && *param_int == integer
                    && !args.is_empty()
                {
                    lower.insert(slot);
                    upper.insert(slot);
                    params.push(slot);
                }
            }
            if params.is_empty() {
                continue;
            }

            let target_scalar = ScalarType::Integer(integer);
            relevant_ops.clear();
            relevant_ops.extend(
                monotone_ops
                    .iter()
                    .copied()
                    .filter(|operation| operation.integer == integer),
            );

            // Round 1: evaluate relevant ops in RPO order, then meet parameters.
            for operation in &relevant_ops {
                let (new_lo, new_hi) = operation.eval(&lower, &upper, formal_view);
                lower.set(operation.res_slot, new_lo);
                upper.set(operation.res_slot, new_hi);
            }
            worklist.clear();
            in_worklist.clear_dirty();
            for &slot in &params {
                let Some((_, args)) = &incoming_slots[slot] else {
                    continue;
                };
                let prev_lo = lower.contains(slot);
                let prev_hi = upper.contains(slot);
                let new_lo = prev_lo
                    && args
                        .iter()
                        .all(|arg| arg.is_some_and(|at| lower.contains(at)));
                let new_hi = prev_hi
                    && args
                        .iter()
                        .all(|arg| arg.is_some_and(|at| upper.contains(at)));
                if new_lo != prev_lo || new_hi != prev_hi {
                    lower.set(slot, new_lo);
                    upper.set(slot, new_hi);
                    in_worklist.insert(slot);
                    worklist.push(slot);
                }
            }

            // Subsequent narrowing: values only drop from `true` to `false`, so
            // propagate drops along a flat dependency CSR worklist (at most 2 pops per value).
            if !worklist.is_empty() {
                dep_edges.clear();
                for (op_index, operation) in relevant_ops.iter().enumerate() {
                    operation.push_dep_edges(op_index, &mut dep_edges);
                }
                for (param_index, &slot) in params.iter().enumerate() {
                    if let Some((_, args)) = &incoming_slots[slot] {
                        let tag = ((param_index as u32) << 1) | 1;
                        for &arg in args {
                            if let Some(at) = arg {
                                dep_edges.push((at, tag));
                            }
                        }
                    }
                }
                dep_edges.sort_unstable();
                dep_edges.dedup();
                dep_offsets.clear();
                dep_offsets.resize(value_count + 1, 0);
                for &(source_slot, _) in &dep_edges {
                    dep_offsets[source_slot + 1] += 1;
                }
                for slot in 0..value_count {
                    dep_offsets[slot + 1] += dep_offsets[slot];
                }
                dep_targets.clear();
                dep_targets.extend(dep_edges.iter().map(|&(_, tag)| tag));

                while let Some(source_slot) = worklist.pop() {
                    in_worklist.remove(source_slot);
                    let dep_start = dep_offsets[source_slot];
                    let dep_end = dep_offsets[source_slot + 1];
                    for &tag in &dep_targets[dep_start..dep_end] {
                        let dep_index = (tag >> 1) as usize;
                        if (tag & 1) == 0 {
                            let operation = relevant_ops[dep_index];
                            let (new_lo, new_hi) = operation.eval(&lower, &upper, formal_view);
                            if new_lo != lower.contains(operation.res_slot)
                                || new_hi != upper.contains(operation.res_slot)
                            {
                                lower.set(operation.res_slot, new_lo);
                                upper.set(operation.res_slot, new_hi);
                                if in_worklist.insert(operation.res_slot) {
                                    worklist.push(operation.res_slot);
                                }
                            }
                        } else {
                            let param_slot = params[dep_index];
                            let Some((_, args)) = &incoming_slots[param_slot] else {
                                continue;
                            };
                            let prev_lo = lower.contains(param_slot);
                            let prev_hi = upper.contains(param_slot);
                            let new_lo = prev_lo
                                && args
                                    .iter()
                                    .all(|arg| arg.is_some_and(|at| lower.contains(at)));
                            let new_hi = prev_hi
                                && args
                                    .iter()
                                    .all(|arg| arg.is_some_and(|at| upper.contains(at)));
                            if new_lo != prev_lo || new_hi != prev_hi {
                                lower.set(param_slot, new_lo);
                                upper.set(param_slot, new_hi);
                                if in_worklist.insert(param_slot) {
                                    worklist.push(param_slot);
                                }
                            }
                        }
                    }
                }
            }

            if params
                .iter()
                .any(|&slot| lower.contains(slot) || upper.contains(slot))
            {
                entries.push((input_val, target_scalar, lower, upper));
            }
        }
        Ok(Self { entries })
    }

    pub(super) fn bounds_for(&self, join: &terminal_psi::Block) -> Vec<Proposition> {
        if self.entries.is_empty() || join.parameters.is_empty() {
            return Vec::new();
        }
        let mut output_propositions = Vec::new();
        for parameter in &join.parameters {
            let Some(slot) = usize::try_from(parameter.id.get().saturating_sub(1)).ok() else {
                continue;
            };
            for (input_val, scalar_type, lower, upper) in &self.entries {
                if parameter.scalar_type != *scalar_type || parameter.id == *input_val {
                    continue;
                }
                let has_lower = lower.contains(slot);
                let has_upper = upper.contains(slot);
                let parameter_term = ScalarTerm::value(parameter.id, *scalar_type);
                let input_term = ScalarTerm::value(*input_val, *scalar_type);
                match (has_lower, has_upper) {
                    (true, true) => {
                        output_propositions.push(Proposition::Equal(parameter_term, input_term))
                    }
                    (true, false) => output_propositions
                        .push(Proposition::LessOrEqual(input_term, parameter_term)),
                    (false, true) => output_propositions
                        .push(Proposition::LessOrEqual(parameter_term, input_term)),
                    (false, false) => {}
                }
            }
        }
        output_propositions
    }
}
