// Expands single-activation scalar selector expressions into `ReadCell` lookup
// keys and binds contract projections to captured runtime or fixed array
// indices.

use super::super::{
    Construct, Lineage, MachineTables, OperationKind, PlaceId, ProgramPoint, ScalarTerm, Segment,
    Shape, Storage, StructuralTypeShape, ValueId, ValueOrigin, extended,
};
use arena::NumericId;
use semantic_vocabulary::IntegerValue;
use terminal_semantics::descriptor_results::TerminalScalarExpressions;

/// The root and coordinates of a checked scalar read. Only the lookup key
/// expands scalar definitions. Address formation and write invalidation still
/// operate on the original path with its captured selectors and bounds.
#[derive(PartialEq, Eq, PartialOrd, Ord)]
pub(in crate::storage::places) struct ReadCell {
    root: PlaceId,
    coordinates: Vec<ReadCoordinate>, // Expanded single-activation terms for lookup only; physical write invalidation uses original segments.
}

#[derive(PartialEq, Eq, PartialOrd, Ord)]
enum ReadCoordinate {
    Physical(Segment),
    Expression(std::sync::Arc<ScalarTerm>),
}

impl ReadCoordinate {
    fn from_term(term: ScalarTerm) -> Self {
        if let Some((_, literal)) = term.integer_value()
            && let Some(index) = fixed_index(literal)
        {
            return Self::Physical(Segment::FixedIndex(index));
        }
        match term {
            ScalarTerm::Value { id, .. } => Self::Physical(Segment::RuntimeIndex { selector: id }),
            expression @ ScalarTerm::DeclarationApplication { .. }
            | expression @ ScalarTerm::Application { .. }
            | expression @ ScalarTerm::StructuralRead { .. }
            | expression @ ScalarTerm::IeeeFloatLiteral(_)
            | expression @ ScalarTerm::BooleanField { .. }
            | expression @ ScalarTerm::IntegerField { .. }
            | expression @ ScalarTerm::IeeeFloatField { .. }
            | expression @ ScalarTerm::ViewExtent { .. }
            | expression @ ScalarTerm::Boolean(_)
            | expression @ ScalarTerm::BooleanNot { .. }
            | expression @ ScalarTerm::BooleanEqual { .. }
            | expression @ ScalarTerm::IntegerEqual { .. }
            | expression @ ScalarTerm::IntegerLessThan { .. }
            | expression @ ScalarTerm::IntegerLessOrEqual { .. }
            | expression @ ScalarTerm::IntegerBitwiseAnd { .. }
            | expression @ ScalarTerm::IntegerBitwiseNot { .. }
            | expression @ ScalarTerm::IntegerWiden { .. }
            | expression @ ScalarTerm::IntegerExactCast { .. }
            | expression @ ScalarTerm::IntegerBitwiseOr { .. }
            | expression @ ScalarTerm::IntegerBitwiseXor { .. }
            | expression @ ScalarTerm::WrappingIntegerShiftLeft { .. }
            | expression @ ScalarTerm::WrappingIntegerShiftRight { .. }
            | expression @ ScalarTerm::ExactIntegerShiftLeft { .. }
            | expression @ ScalarTerm::ExactIntegerShiftRight { .. }
            | expression @ ScalarTerm::ExactIntegerAdd { .. }
            | expression @ ScalarTerm::ExactIntegerSubtract { .. }
            | expression @ ScalarTerm::ExactIntegerMultiply { .. }
            | expression @ ScalarTerm::ExactIntegerDivide { .. }
            | expression @ ScalarTerm::ExactIntegerRemainder { .. }
            | expression @ ScalarTerm::WrappingIntegerDivide { .. }
            | expression @ ScalarTerm::WrappingIntegerRemainder { .. }
            | expression @ ScalarTerm::SaturatingIntegerDivide { .. }
            | expression @ ScalarTerm::SaturatingIntegerRemainder { .. }
            | expression @ ScalarTerm::Integer { .. }
            | expression @ ScalarTerm::WrappingIntegerAdd { .. }
            | expression @ ScalarTerm::SaturatingIntegerAdd { .. }
            | expression @ ScalarTerm::WrappingIntegerSubtract { .. }
            | expression @ ScalarTerm::SaturatingIntegerSubtract { .. }
            | expression @ ScalarTerm::WrappingIntegerMultiply { .. }
            | expression @ ScalarTerm::SaturatingIntegerMultiply { .. }
            | expression @ ScalarTerm::ByteSequencePredicate { .. }
            | expression @ ScalarTerm::WideInteger { .. }
            | expression @ ScalarTerm::IeeeFloatBits { .. } => {
                Self::Expression(std::sync::Arc::new(expression))
            }
        }
    }
}

impl<'a> Storage<'a> {
    // A repeated evaluation can use a different value of a loop parameter.
    // Match separate instructions only if the expanded leaves keep one
    // identity throughout the activation.
    fn single_activation_leaves(&self, tables: &MachineTables, term: &ScalarTerm) -> bool {
        term.visit_value_ids(|id| match tables.values.get(id).map(|row| row.origin) {
            Some(ValueOrigin::MachineParameter { .. }) => true,
            Some(ValueOrigin::BlockParameter { block, .. }) => {
                matches!(self.graph.in_cycle(block), Ok(false))
            }
            Some(ValueOrigin::Operation(operation)) => matches!(
                self.graph
                    .locate(ProgramPoint::AfterOperation(operation))
                    .and_then(|(block, _)| self.graph.in_cycle(block)),
                Ok(false)
            ),
            _ => false,
        })
    }

    /// Expand operation-defined SSA leaves inside a contract selector term so
    /// constant folding and dominating-read matching see the same expression
    /// as `read_coordinate`.
    fn expand_selector_term(&self, tables: &MachineTables, term: &ScalarTerm) -> ScalarTerm {
        let mut expanded = term.clone();
        self.expand_selector_term_in_place(tables, &mut expanded, 0);
        expanded
    }

    fn expand_selector_term_in_place(
        &self,
        tables: &MachineTables,
        term: &mut ScalarTerm,
        depth: usize,
    ) {
        if depth >= 16 {
            return;
        }
        if let ScalarTerm::Value { id, .. } = *term
            && matches!(
                tables.values.get(id).map(|row| row.origin),
                Some(ValueOrigin::Operation(_))
            )
        {
            let expressions = self
                .read_selectors
                .get_or_init(|| TerminalScalarExpressions::new(self.lowered));
            if let Some(expanded) = expressions.expression(id)
                && self.single_activation_leaves(tables, &expanded)
            {
                *term = expanded;
            }
            return;
        }
        for operand in term.operands_mut() {
            self.expand_selector_term_in_place(tables, operand, depth + 1);
        }
    }

    fn read_coordinate(&self, tables: &MachineTables, step: Segment) -> ReadCoordinate {
        let Segment::RuntimeIndex { selector } = step else {
            return ReadCoordinate::Physical(step);
        };
        if !matches!(
            tables.values.get(selector).map(|row| row.origin),
            Some(ValueOrigin::Operation(_))
        ) {
            return ReadCoordinate::Physical(step);
        }
        let expressions = self
            .read_selectors
            .get_or_init(|| TerminalScalarExpressions::new(self.lowered));
        let Some(term) = expressions.expression(selector) else {
            return ReadCoordinate::Physical(step);
        };
        if !self.single_activation_leaves(tables, &term) {
            return ReadCoordinate::Physical(step);
        }
        ReadCoordinate::from_term(term)
    }

    /// A clause can select a cell with a literal or a pure expression even
    /// when it declares no corresponding scalar parameter. Recover an actual
    /// selector available at this point. Its bounds and its storage identity
    /// are checked by the same path as a named selector.
    fn captured_read_selector(
        &self,
        tables: &MachineTables,
        term: &ScalarTerm,
        at: ProgramPoint,
    ) -> Option<ValueId> {
        let expected = ReadCoordinate::from_term(self.expand_selector_term(tables, term));
        self.lowered.operations().find_map(|operation| {
            if !self
                .graph
                .dominates(ProgramPoint::AfterOperation(operation.id), at)
                .ok()?
            {
                return None;
            }
            match &operation.kind {
                OperationKind::ByteSequenceRead { index, .. }
                | OperationKind::ByteSequenceWrite { index, .. }
                | OperationKind::StructuralByteSequenceFieldRead { index, .. }
                | OperationKind::ElementViewRead { index, .. }
                | OperationKind::ElementViewWrite { index, .. } => (self
                    .read_coordinate(tables, Segment::RuntimeIndex { selector: *index })
                    == expected)
                    .then_some(*index),
                OperationKind::PrimitiveScalarRead { path, .. } => {
                    path.iter().find_map(|segment| {
                        let terminal_psi::StructuralPathSegment::RuntimeIndex { index, .. } =
                            segment
                        else {
                            return None;
                        };
                        (self.read_coordinate(tables, Segment::RuntimeIndex { selector: *index })
                            == expected)
                            .then_some(*index)
                    })
                }
                OperationKind::CpuSupports { .. }
                | OperationKind::ActivateTaskRegister { .. }
                | OperationKind::PackedIntegerUnary { .. }
                | OperationKind::PackedIntegerBinary { .. }
                | OperationKind::PackedIntegerTernary { .. }
                | OperationKind::PackedFloatUnary { .. }
                | OperationKind::PackedFloatBinary { .. }
                | OperationKind::PackedFloatTernary { .. }
                | OperationKind::ReadTaskRegister { .. }
                | OperationKind::ReloadSegmentDescriptors { .. }
                | OperationKind::ReadSegmentSelector { .. }
                | OperationKind::ReadScalarApplication { .. }
                | OperationKind::EstablishNativeCodeLayout { .. }
                | OperationKind::MachineAddress { .. }
                | OperationKind::BorrowAt { .. }
                | OperationKind::UpgradeMutability { .. }
                | OperationKind::StorageAddress { .. }
                | OperationKind::StorageAlignment { .. }
                | OperationKind::FixedArrayLength { .. }
                | OperationKind::GlobalDescriptorTable { .. }
                | OperationKind::FxState { .. }
                | OperationKind::EstablishAccessReference { .. }
                | OperationKind::EstablishReference { .. }
                | OperationKind::ReleaseReference { .. }
                | OperationKind::EstablishScalarArray { .. }
                | OperationKind::EstablishActivationClaim { .. }
                | OperationKind::ReleaseActivationClaim { .. }
                | OperationKind::SplitActivationClaim { .. }
                | OperationKind::MergeActivationClaim { .. }
                | OperationKind::EstablishStructuralArray { .. }
                | OperationKind::EstablishZeroedStructural { .. }
                | OperationKind::EstablishStructuralLocal { .. }
                | OperationKind::EstablishPrimitiveLocal { .. }
                | OperationKind::StructuralByteSequenceFieldLength { .. }
                | OperationKind::StructuralByteSequenceFieldByteStore { .. }
                | OperationKind::WriteOnlyPrimitiveStore { .. }
                | OperationKind::ByteSequenceStore { .. }
                | OperationKind::StructuralByteSequenceFieldStore { .. }
                | OperationKind::StructuralByteViewFieldStore { .. }
                | OperationKind::StructuralScalarFieldStore { .. }
                | OperationKind::MoveStructuralField { .. }
                | OperationKind::StoreStructuralField { .. }
                | OperationKind::EstablishScalarCase { .. }
                | OperationKind::EstablishStructuralCase { .. }
                | OperationKind::StructuralCaseMembership { .. }
                | OperationKind::MoveStructuralValue { .. }
                | OperationKind::DecomposeStructuralValue { .. }
                | OperationKind::TransformContent { .. }
                | OperationKind::StructuralLeafCopy { .. }
                | OperationKind::StructuralCaseLeafCopy { .. }
                | OperationKind::EstablishByteSequenceConcatenation { .. }
                | OperationKind::EstablishByteSequenceLiteral { .. }
                | OperationKind::ByteSequenceLength { .. }
                | OperationKind::ByteSequenceSubslice { .. }
                | OperationKind::ByteSequencePredicate { .. }
                | OperationKind::ByteSequenceEqual { .. }
                | OperationKind::EstablishElementView { .. }
                | OperationKind::EstablishMutableElementView { .. }
                | OperationKind::ElementViewLength { .. }
                | OperationKind::ElementViewSubslice { .. }
                | OperationKind::ElementViewFixedArray { .. }
                | OperationKind::EstablishTrivialAffineLocal { .. }
                | OperationKind::EstablishRecord { .. }
                | OperationKind::SelectMachine { .. }
                | OperationKind::CallMachine { .. }
                | OperationKind::Call { .. }
                | OperationKind::CallUnit { .. }
                | OperationKind::CallStructuralScalar { .. }
                | OperationKind::CallStructural { .. }
                | OperationKind::CallStructuralWithScalarArguments { .. }
                | OperationKind::BoundaryCall { .. }
                | OperationKind::PortWrite { .. }
                | OperationKind::RegisterAccess { .. }
                | OperationKind::IntegerConstant { .. }
                | OperationKind::BooleanConstant { .. }
                | OperationKind::IeeeFloatConstant { .. }
                | OperationKind::FloatResultPolicy { .. }
                | OperationKind::IeeeFloatCompare { .. }
                | OperationKind::ScalarRepresentationView { .. }
                | OperationKind::NearestIeeeFloatFusedMultiplyAdd { .. }
                | OperationKind::ScalarStructuralField { .. }
                | OperationKind::BooleanNot { .. }
                | OperationKind::BooleanEqual { .. }
                | OperationKind::IntegerEqual { .. }
                | OperationKind::IntegerLessThan { .. }
                | OperationKind::IntegerLessOrEqual { .. }
                | OperationKind::IntegerBitwiseNot { .. }
                | OperationKind::IntegerBitOp { .. }
                | OperationKind::IntegerWiden { .. }
                | OperationKind::IntegerExactCast { .. }
                | OperationKind::IntegerBitwiseAnd { .. }
                | OperationKind::IntegerBitwiseOr { .. }
                | OperationKind::IntegerBitwiseXor { .. }
                | OperationKind::WrappingIntegerShiftLeft { .. }
                | OperationKind::WrappingIntegerShiftRight { .. }
                | OperationKind::ExactIntegerShiftLeft { .. }
                | OperationKind::ExactIntegerShiftRight { .. }
                | OperationKind::ExactIntegerAdd { .. }
                | OperationKind::ExactIntegerSubtract { .. }
                | OperationKind::ExactIntegerMultiply { .. }
                | OperationKind::ExactIntegerDivide { .. }
                | OperationKind::ExactIntegerRemainder { .. }
                | OperationKind::WrappingIntegerDivide { .. }
                | OperationKind::WrappingIntegerRemainder { .. }
                | OperationKind::SaturatingIntegerDivide { .. }
                | OperationKind::SaturatingIntegerRemainder { .. }
                | OperationKind::WrappingIntegerAdd { .. }
                | OperationKind::SaturatingIntegerAdd { .. }
                | OperationKind::WrappingIntegerSubtract { .. }
                | OperationKind::SaturatingIntegerSubtract { .. }
                | OperationKind::WrappingIntegerMultiply { .. }
                | OperationKind::SaturatingIntegerMultiply { .. }
                | OperationKind::TrappingInteger { .. }
                | OperationKind::AtomicAccess { .. }
                | OperationKind::ScalarSelect { .. }
                | OperationKind::ScalarClassify { .. }
                | OperationKind::ScalarDeclassify { .. }
                | OperationKind::ReclassifyStorage { .. }
                | OperationKind::AtomicFence { .. } => None,
            }
        })
    }

    pub(in crate::storage::places) fn observation_key(
        &self,
        tables: &MachineTables,
        leaf: &Lineage,
    ) -> ReadCell {
        ReadCell {
            root: leaf.root,
            coordinates: leaf
                .segments
                .iter()
                .map(|&step| self.read_coordinate(tables, step))
                .collect(),
        }
    }
}

/// Bind a contract projection to the receiving machine's checked storage.
/// Each dynamic step must have a selector captured at the point of use.
pub(in crate::storage::places) fn indexed_place<'a>(
    storage: &Storage<'a>,
    references: &mut super::super::DescriptorAnalysis<'a>,
    tables: &MachineTables,
    mut actual: Lineage,
    path: &[semantic_vocabulary::ScalarReadProjection],
    at: ProgramPoint,
) -> Result<Lineage, crate::Unbound> {
    use semantic_vocabulary::ScalarReadProjection;
    for (offset, step) in path.iter().enumerate() {
        let segment = match step {
            ScalarReadProjection::Static(segment) => {
                actual = extended(actual, std::slice::from_ref(segment))?;
                continue;
            }
            ScalarReadProjection::Referent => Segment::Referent,
            ScalarReadProjection::Extent => Segment::Extent,
            ScalarReadProjection::Alignment => {
                return Err(crate::Unbound::Refused(storage.foreign(
                    Construct::Machine,
                    "location alignment has no scalar storage cell",
                )));
            }
            ScalarReadProjection::Index(term) => {
                if let Some(index) = index_literal(storage, tables, term).and_then(fixed_index)
                    && let Some(cell) = storage
                        .captured_array_cell(
                            references,
                            &actual,
                            index,
                            storage.graph.locate(at).map_err(crate::Unbound::Refused)?,
                        )
                        .map_err(crate::Unbound::Refused)?
                {
                    actual = cell;
                    continue;
                }
                let crosses_referent = path[offset + 1..].contains(&ScalarReadProjection::Referent);
                index_segment(storage, tables, &actual, term, at, crosses_referent)?
            }
        };
        actual.segments.push(segment);
    }
    Ok(actual)
}

/// Resolve both a literal selector in a clause and a literal produced by
/// an operation so that they name the same storage position.
pub(in crate::storage::places) fn index_literal(
    storage: &Storage<'_>,
    tables: &MachineTables,
    index: &ScalarTerm,
) -> Option<semantic_vocabulary::IntegerValue> {
    index
        .integer_value()
        .map(|(_, literal)| literal)
        .or_else(|| {
            storage
                .expand_selector_term(tables, index)
                .integer_value()
                .map(|(_, literal)| literal)
        })
        .or_else(|| {
            let ScalarTerm::Value { id, .. } = index else {
                return None;
            };
            selector_literal(storage, tables, *id)
        })
}

pub(in crate::storage::places) fn selector_literal(
    storage: &Storage<'_>,
    tables: &MachineTables,
    selector: ValueId,
) -> Option<semantic_vocabulary::IntegerValue> {
    let ValueOrigin::Operation(producer) = tables.values.get(selector)?.origin else {
        return None;
    };
    let (value_type, literal) = terminal_semantics::scalar_operation_literal(
        storage.lowered.operation(producer)?,
        selector,
    )?;
    value_type.as_integer()?;
    Some(literal)
}

pub(in crate::storage::places) fn fixed_index(value: IntegerValue) -> Option<u64> {
    match value {
        IntegerValue::Unsigned(value) => u64::try_from(value).ok(),
        IntegerValue::Signed(value) => u64::try_from(value).ok(),
    }
}

pub(in crate::storage::places) fn index_segment(
    storage: &Storage<'_>,
    tables: &MachineTables,
    parent: &Lineage,
    term: &ScalarTerm,
    at: ProgramPoint,
    crosses_referent: bool,
) -> Result<Segment, crate::Unbound> {
    use crate::Unbound;
    let value = match term {
        ScalarTerm::Value { id, .. } => Some(*id),
        ScalarTerm::DeclarationApplication { .. }
        | ScalarTerm::Application { .. }
        | ScalarTerm::StructuralRead { .. }
        | ScalarTerm::IeeeFloatLiteral(_)
        | ScalarTerm::BooleanField { .. }
        | ScalarTerm::IntegerField { .. }
        | ScalarTerm::IeeeFloatField { .. }
        | ScalarTerm::ViewExtent { .. }
        | ScalarTerm::Boolean(_)
        | ScalarTerm::BooleanNot { .. }
        | ScalarTerm::BooleanEqual { .. }
        | ScalarTerm::IntegerEqual { .. }
        | ScalarTerm::IntegerLessThan { .. }
        | ScalarTerm::IntegerLessOrEqual { .. }
        | ScalarTerm::IntegerBitwiseAnd { .. }
        | ScalarTerm::IntegerBitwiseNot { .. }
        | ScalarTerm::IntegerWiden { .. }
        | ScalarTerm::IntegerExactCast { .. }
        | ScalarTerm::IntegerBitwiseOr { .. }
        | ScalarTerm::IntegerBitwiseXor { .. }
        | ScalarTerm::WrappingIntegerShiftLeft { .. }
        | ScalarTerm::WrappingIntegerShiftRight { .. }
        | ScalarTerm::ExactIntegerShiftLeft { .. }
        | ScalarTerm::ExactIntegerShiftRight { .. }
        | ScalarTerm::ExactIntegerAdd { .. }
        | ScalarTerm::ExactIntegerSubtract { .. }
        | ScalarTerm::ExactIntegerMultiply { .. }
        | ScalarTerm::ExactIntegerDivide { .. }
        | ScalarTerm::ExactIntegerRemainder { .. }
        | ScalarTerm::WrappingIntegerDivide { .. }
        | ScalarTerm::WrappingIntegerRemainder { .. }
        | ScalarTerm::SaturatingIntegerDivide { .. }
        | ScalarTerm::SaturatingIntegerRemainder { .. }
        | ScalarTerm::Integer { .. }
        | ScalarTerm::WrappingIntegerAdd { .. }
        | ScalarTerm::SaturatingIntegerAdd { .. }
        | ScalarTerm::WrappingIntegerSubtract { .. }
        | ScalarTerm::SaturatingIntegerSubtract { .. }
        | ScalarTerm::WrappingIntegerMultiply { .. }
        | ScalarTerm::SaturatingIntegerMultiply { .. }
        | ScalarTerm::ByteSequencePredicate { .. }
        | ScalarTerm::WideInteger { .. }
        | ScalarTerm::IeeeFloatBits { .. } => None,
    };
    let (extent, is_view) = match storage.shape(parent, Construct::Machine) {
        Ok(Shape::View) => (None, true),
        Ok(Shape::Typed(owner)) => match storage
            .declaration(owner, Construct::Machine)
            .map_err(Unbound::Refused)?
            .shape
        {
            StructuralTypeShape::FixedArray {
                length: terminal_psi::ArrayExtent::Literal(length),
                ..
            } => (Some(length), false),
            StructuralTypeShape::ByteSequence(terminal_psi::ByteSequenceCarrier::BoundedView {
                capacity,
                ..
            }) => (Some(capacity), false),
            StructuralTypeShape::ByteSequence(
                terminal_psi::ByteSequenceCarrier::BorrowedView { .. },
            )
            | StructuralTypeShape::ElementView { .. } => (None, true),
            StructuralTypeShape::Opaque
            | StructuralTypeShape::BorrowingOpaque { .. }
            | StructuralTypeShape::Reference { .. }
            | StructuralTypeShape::PrimitiveScalar(_)
            | StructuralTypeShape::ByteSequence(_)
            | StructuralTypeShape::Record { .. }
            | StructuralTypeShape::FixedArray { .. }
            | StructuralTypeShape::Sum { .. }
            | StructuralTypeShape::Mixed { .. }
            | StructuralTypeShape::TargetSum { .. }
            | StructuralTypeShape::AtomicCell(_)
            | StructuralTypeShape::TypeParameter => (None, false),
        },
        _ => (None, false),
    };
    // Dynamic views have no per-index descriptor slots in `terminal-semantics`,
    // so crossing a stored reference beneath a dynamic view element has no
    // `Storage::backing` resolution. Keep it unbound here so entry, call, and
    // return bindings use `entry_read` with input-stability and write checks.
    if is_view && crosses_referent {
        return Err(Unbound::Unproved(
            "reference beneath a dynamic view element has no captured descriptor slot",
        ));
    }
    let literal = index_literal(storage, tables, term);
    Ok(if let Some(literal) = literal {
        let position = fixed_index(literal).ok_or(Unbound::Unproved(
            "contract selector is outside the collection index range",
        ))?;
        match extent {
            Some(length) if position < length => Segment::FixedIndex(position),
            Some(_) => {
                return Err(Unbound::Unproved(
                    "contract selector is outside the actual collection extent",
                ));
            }
            None if is_view && !parent.segments.contains(&Segment::Referent) => {
                Segment::FixedIndex(position)
            }
            None => Segment::RuntimeIndex {
                selector: value
                    .or_else(|| storage.captured_read_selector(tables, term, at))
                    .ok_or(Unbound::Unproved(
                        "the view has no captured selector for the contract index",
                    ))?,
            },
        }
    } else if let Some(selector) =
        value.or_else(|| storage.captured_read_selector(tables, term, at))
    {
        Segment::RuntimeIndex { selector }
    } else {
        return Err(Unbound::Unproved(
            "no captured storage selector names the indexed contract expression",
        ));
    })
}

impl Storage<'_> {
    /// The entry value a body selector stands for: a value the body reads
    /// from an input field that nothing in the machine writes is the value
    /// that field held at entry, for the whole activation. A clause such as
    /// `c.row.cells[c.idx] <= 80` selects its cell by that entry value, so
    /// naming the body's `c.row.cells[i]` with it lets the two meet.
    pub(in crate::storage::places) fn entry_value_of_selector(
        &self,
        tables: &MachineTables,
        selector: ValueId,
    ) -> Option<ValueId> {
        let ValueOrigin::Operation(producer) = tables.values.get(selector)?.origin else {
            return None;
        };
        let leaf = self.read_leaf(self.lowered.operation(producer)?).ok()??;
        if self.storage_ever_written(leaf.root) {
            return None;
        }
        let place = self.interned(tables, &leaf, Construct::Machine).ok()??;
        self.boundaries
            .entry
            .get(super::super::index(place.get()))
            .copied()
            .flatten()
    }
}
