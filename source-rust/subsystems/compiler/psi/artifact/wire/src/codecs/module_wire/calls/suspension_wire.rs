// Wire codecs and post-decode loan-graph coordinate validation for `TerminalSuspensionCallSite`,
// `TerminalSuspensionCallPlan`, and their arena-backed `TerminalSuspensionLoans` tables.

use crate::sections::semantic_module::CodecError;
use crate::sections::semantic_module::structural_place_wire::{
    decode_structural_path, encode_structural_path,
};
use crate::sections::semantic_module::wire::{Reader, Writer};
use crate::sections::semantic_module::wire_fields::{
    Access, Argument, Digest, Field, Flag, Id, Ids, List, Scalar, U32, wire_enum, wire_record,
};
use arena::{Handle, HandleSpan};
use terminal_psi::{
    TerminalSuspensionCallPlan, TerminalSuspensionCallSite, TerminalSuspensionCallTarget,
    TerminalSuspensionLiveValue, TerminalSuspensionLoan, TerminalSuspensionLoanBacking,
    TerminalSuspensionLoanCapture, TerminalSuspensionLoanResource, TerminalSuspensionLoans,
    TerminalSuspensionPlace, TerminalSuspensionStorage, TerminalSuspensionValueLoans,
    TerminalSuspensionValueType,
};

wire_record! {
    LiveValue: TerminalSuspensionLiveValue {
        place: Place,
        value_type: ValueType,
        storage: Storage,
        claim_count: U32,
        claims: Ids,
        loans: ValueLoans,
    }
    CallSite: TerminalSuspensionCallSite {
        operation: Id,
        crossing: Id,
        target: CallTarget,
        frontier_commitment: Digest,
    }
    Loan: TerminalSuspensionLoan {
        capture: Capture,
        backing: Backing,
        resource: Resource,
        parent: HandleKind,
        suppliers: SpanKind,
        inputs: SpanKind,
        access: Access,
        active_at_call: Flag,
    }
}

wire_enum! {
    Place: TerminalSuspensionPlace, "TerminalSuspensionPlace" {
        1 => Scalar(value: Id),
        2 => Structural(argument: Argument),
    }
    ValueType: TerminalSuspensionValueType, "TerminalSuspensionValueType" {
        1 => Scalar(scalar: Scalar),
        2 => Structural(identity: Id),
    }
    Storage: TerminalSuspensionStorage, "TerminalSuspensionStorage" {
        2 => Parameter,
        3 => Local,
        4 => CallArgument,
    }
    ValueLoans: TerminalSuspensionValueLoans, "TerminalSuspensionValueLoans" {
        0 => Unresolved,
        1 => ViewFree,
        2 => Retained { links: SpanKind },
    }
    CallTarget: TerminalSuspensionCallTarget, "TerminalSuspensionCallTarget" {
        1 => Machine(machine: Id),
        2 => Boundary(boundary: Id),
        5 => Dynamic { interface: U32, slot: U32 },
        6 => Callable { callee: Id, contract: Id },
    }
    Capture: TerminalSuspensionLoanCapture, "TerminalSuspensionLoanCapture" {
        0 => Unresolved,
        1 => Reference {
            formation: Id,
            carrier: Id,
            source: Id,
            source_access: Access,
            source_path: SpanKind,
        },
        2 => RetainedValue { live_value: U32, path: SpanKind },
        3 => CompletedOutput { call: Id, argument: Argument, path: SpanKind },
        4 => CallInput { call: Id, argument: Argument, path: SpanKind, stored: Flag },
        5 => InputDependencies,
        6 => DescriptorTransfer,
    }
    Backing: TerminalSuspensionLoanBacking, "TerminalSuspensionLoanBacking" {
        0 => Unresolved,
        1 => RetainedOwner { live_value: U32 },
        2 => IncomingReferent { argument: Argument },
        3 => CompletedOutput { loan: HandleKind },
        4 => InputDependencies,
        5 => CapturedInput,
    }
    Resource: TerminalSuspensionLoanResource, "TerminalSuspensionLoanResource" {
        0 => Unresolved,
        1 => DirectRoot,
        2 => Reborrow,
        3 => IncomingReference,
        4 => CompletedOutput,
        5 => LifetimeDependency,
        6 => OutputInput,
        7 => DescriptorTransfer,
    }
}

// Freshly decoded arenas assign generation 1 to every live slot and `(0, 0)` to the absent
// handle, so any other `(slot, generation)` pair cannot come from a canonical wire stream.
struct HandleKind;
impl<T> Field<Handle<T>> for HandleKind {
    fn write(writer: &mut Writer, value: &Handle<T>) -> Result<(), CodecError> {
        writer.u32(value.arena_index());
        writer.u32(value.generation());
        Ok(())
    }
    fn read(reader: &mut Reader<'_>) -> Result<Handle<T>, CodecError> {
        let slot = reader.u32()?;
        let generation = reader.u32()?;
        if (slot == 0 && generation != 0) || (slot != 0 && generation != 1) {
            return Err(CodecError::NonCanonicalEncoding);
        }
        Ok(Handle::from_parts(slot, generation))
    }
}

// Empty spans must carry an absent start handle and non-empty spans must carry a valid start
// handle; rejecting `(count == 0) == start.is_valid()` rules out both half-empty forms.
struct SpanKind;
impl<T> Field<HandleSpan<T>> for SpanKind {
    fn write(writer: &mut Writer, value: &HandleSpan<T>) -> Result<(), CodecError> {
        HandleKind::write(writer, &value.start())?;
        writer.u32(value.count());
        Ok(())
    }
    fn read(reader: &mut Reader<'_>) -> Result<HandleSpan<T>, CodecError> {
        let start: Handle<T> = HandleKind::read(reader)?;
        let count = reader.count()?;
        if (count == 0) == start.is_valid() {
            return Err(CodecError::NonCanonicalEncoding);
        }
        Ok(HandleSpan::from_parts_or_empty(start, count))
    }
}

pub(crate) fn encode_suspension_call_plan(
    writer: &mut Writer,
    plan: &TerminalSuspensionCallPlan,
) -> Result<(), CodecError> {
    writer.id(plan.operation);
    writer.id(plan.crossing);
    CallTarget::write(writer, &plan.target)?;
    writer.u32(plan.live_value_count);
    List::<LiveValue>::write(writer, &plan.live_values)?;
    encode_loans(writer, &plan.loans)
}

pub(crate) fn decode_suspension_call_plan(
    reader: &mut Reader<'_>,
) -> Result<TerminalSuspensionCallPlan, CodecError> {
    let operation = reader.id("OperationId")?;
    let crossing = reader.id("SuspensionCrossingId")?;
    let target = CallTarget::read(reader)?;
    let live_value_count = reader.u32()?;
    let live_values = List::<LiveValue>::read(reader)?;
    let loans = decode_loans(reader)?;
    validate_loan_coordinates(&loans, &live_values)?;
    Ok(TerminalSuspensionCallPlan {
        operation,
        crossing,
        target,
        live_value_count,
        live_values,
        loans,
    })
}

fn encode_loans(writer: &mut Writer, loans: &TerminalSuspensionLoans) -> Result<(), CodecError> {
    if loans.paths.is_empty() {
        encode_structural_path(writer, "suspension loan paths", &[])?;
    } else if loans.paths.len() == loans.paths.storage_slice().len() {
        // With no vacant slots, storage order is exactly the live path order.
        encode_structural_path(writer, "suspension loan paths", loans.paths.storage_slice())?;
    } else {
        let paths: Vec<_> = loans
            .paths
            .iter()
            .map(|(_, segment)| segment.clone())
            .collect();
        encode_structural_path(writer, "suspension loan paths", &paths)?;
    }
    writer.len("suspension loan links", loans.value_links.len())?;
    for (_, link) in loans.value_links.iter() {
        HandleKind::write(writer, link)?;
    }
    writer.len("suspension loan suppliers", loans.supplier_links.len())?;
    for (_, supplier) in loans.supplier_links.iter() {
        HandleKind::write(writer, supplier)?;
    }
    writer.len("suspension loan inputs", loans.input_links.len())?;
    for (_, input) in loans.input_links.iter() {
        HandleKind::write(writer, input)?;
    }
    writer.len("suspension loans", loans.occurrences.len())?;
    for (_, loan) in loans.occurrences.iter() {
        Loan::write(writer, loan)?;
    }
    Ok(())
}

fn decode_arena_stream<T: Default, F: Field<T>>(
    reader: &mut Reader<'_>,
    min_item_bytes: usize,
    arena: &mut arena::Arena<T>,
) -> Result<(), CodecError> {
    let count = usize::try_from(reader.count()?).map_err(|_| CodecError::UnexpectedEnd)?;
    if min_item_bytes > 0 && count > reader.remaining() / min_item_bytes {
        return Err(CodecError::UnexpectedEnd);
    }
    for _ in 0..count {
        arena.insert(F::read(reader)?);
    }
    Ok(())
}

fn decode_loans(reader: &mut Reader<'_>) -> Result<TerminalSuspensionLoans, CodecError> {
    let mut loans = TerminalSuspensionLoans::default();
    for segment in decode_structural_path(reader)? {
        loans.paths.insert(segment);
    }
    decode_arena_stream::<_, HandleKind>(reader, 8, &mut loans.value_links)?;
    decode_arena_stream::<_, HandleKind>(reader, 8, &mut loans.supplier_links)?;
    decode_arena_stream::<_, HandleKind>(reader, 8, &mut loans.input_links)?;
    decode_arena_stream::<_, Loan>(reader, 1, &mut loans.occurrences)?;
    Ok(loans)
}

// Verify every cross-arena handle, span, and `(resource, capture, backing)` role invariant right
// after decoding so downstream passes can index the loan arenas directly without re-checking.
fn validate_loan_coordinates(
    loans: &TerminalSuspensionLoans,
    live_values: &[TerminalSuspensionLiveValue],
) -> Result<(), CodecError> {
    if loans.occurrences.is_empty()
        && loans.value_links.is_empty()
        && loans.supplier_links.is_empty()
        && loans.input_links.is_empty()
    {
        for live in live_values {
            if matches!(live.loans, TerminalSuspensionValueLoans::Retained { .. }) {
                return Err(CodecError::NonCanonicalEncoding);
            }
        }
        return Ok(());
    }
    for (_, link) in loans.value_links.iter() {
        if !physical_loan(loans, *link) {
            return Err(CodecError::NonCanonicalEncoding);
        }
    }
    for (_, supplier) in loans.supplier_links.iter() {
        if !loans.occurrences.is_valid(*supplier) {
            return Err(CodecError::NonCanonicalEncoding);
        }
    }
    for (_, input) in loans.input_links.iter() {
        if !loans.occurrences.is_valid(*input)
            || loans.occurrences.get(*input).resource != TerminalSuspensionLoanResource::OutputInput
        {
            return Err(CodecError::NonCanonicalEncoding);
        }
    }
    for (_, loan) in loans.occurrences.iter() {
        if (loan.parent.is_valid() && !physical_loan(loans, loan.parent))
            || loans.supplier_links.span(loan.suppliers).is_none()
            || loans.input_links.span(loan.inputs).is_none()
        {
            return Err(CodecError::NonCanonicalEncoding);
        }
        match loan.capture {
            TerminalSuspensionLoanCapture::CompletedOutput { path, .. }
            | TerminalSuspensionLoanCapture::CallInput { path, .. }
                if loans.paths.span(path).is_none() =>
            {
                return Err(CodecError::NonCanonicalEncoding);
            }
            TerminalSuspensionLoanCapture::Reference { source_path, .. }
                if loans.paths.span(source_path).is_none() =>
            {
                return Err(CodecError::NonCanonicalEncoding);
            }
            TerminalSuspensionLoanCapture::RetainedValue { live_value, path }
                if loans.paths.span(path).is_none()
                    || !live_values.get(live_value as usize).is_some_and(|live| {
                        live.storage
                            == if loan.resource == TerminalSuspensionLoanResource::IncomingReference
                            {
                                TerminalSuspensionStorage::Parameter
                            } else {
                                TerminalSuspensionStorage::CallArgument
                            }
                            && matches!(live.place, TerminalSuspensionPlace::Structural(_))
                    }) =>
            {
                return Err(CodecError::NonCanonicalEncoding);
            }
            TerminalSuspensionLoanCapture::Unresolved
            | TerminalSuspensionLoanCapture::Reference { .. }
            | TerminalSuspensionLoanCapture::RetainedValue { .. }
            | TerminalSuspensionLoanCapture::CompletedOutput { .. }
            | TerminalSuspensionLoanCapture::CallInput { .. }
            | TerminalSuspensionLoanCapture::InputDependencies
            | TerminalSuspensionLoanCapture::DescriptorTransfer => {}
        }
        if loan.resource == TerminalSuspensionLoanResource::IncomingReference
            && (!matches!(
                loan.capture,
                TerminalSuspensionLoanCapture::RetainedValue { .. }
            ) || !matches!(
                loan.backing,
                TerminalSuspensionLoanBacking::IncomingReferent { .. }
            ) || loan.parent.is_valid()
                || !loan.suppliers.is_empty()
                || !loan.active_at_call)
        {
            return Err(CodecError::NonCanonicalEncoding);
        }
        let valid_role = match loan.resource {
            TerminalSuspensionLoanResource::CompletedOutput => {
                matches!(
                    loan.capture,
                    TerminalSuspensionLoanCapture::CompletedOutput { .. }
                ) && matches!(
                    loan.backing,
                    TerminalSuspensionLoanBacking::CompletedOutput { .. }
                ) && !loan.parent.is_valid()
            }
            TerminalSuspensionLoanResource::LifetimeDependency => {
                matches!(
                    loan.capture,
                    TerminalSuspensionLoanCapture::InputDependencies
                ) && matches!(
                    loan.backing,
                    TerminalSuspensionLoanBacking::InputDependencies
                ) && !loan.parent.is_valid()
            }
            TerminalSuspensionLoanResource::OutputInput => {
                matches!(
                    loan.capture,
                    TerminalSuspensionLoanCapture::CallInput { .. }
                ) && !loan.parent.is_valid()
                    && loan.inputs.is_empty()
                    && !loan.active_at_call
            }
            TerminalSuspensionLoanResource::DescriptorTransfer => {
                matches!(
                    loan.capture,
                    TerminalSuspensionLoanCapture::DescriptorTransfer
                        | TerminalSuspensionLoanCapture::RetainedValue { .. }
                        | TerminalSuspensionLoanCapture::CallInput { .. }
                ) && !loan.parent.is_valid()
                    && !loan.suppliers.is_empty()
                    && loan.inputs.is_empty()
            }
            TerminalSuspensionLoanResource::Unresolved
            | TerminalSuspensionLoanResource::DirectRoot
            | TerminalSuspensionLoanResource::Reborrow
            | TerminalSuspensionLoanResource::IncomingReference => loan.inputs.is_empty(),
        };
        if !valid_role {
            return Err(CodecError::NonCanonicalEncoding);
        }
        if matches!(
            loan.backing,
            TerminalSuspensionLoanBacking::InputDependencies
        ) && loan.resource != TerminalSuspensionLoanResource::LifetimeDependency
            || matches!(loan.backing, TerminalSuspensionLoanBacking::CapturedInput)
                && (loan.active_at_call
                    || !matches!(
                        loan.capture,
                        TerminalSuspensionLoanCapture::CallInput { .. }
                    )
                    || !matches!(
                        loan.resource,
                        TerminalSuspensionLoanResource::OutputInput
                            | TerminalSuspensionLoanResource::DirectRoot
                            | TerminalSuspensionLoanResource::Reborrow
                            | TerminalSuspensionLoanResource::DescriptorTransfer
                    ))
        {
            return Err(CodecError::NonCanonicalEncoding);
        }
        if let TerminalSuspensionLoanBacking::CompletedOutput { loan: output } = loan.backing
            && (!loans.occurrences.is_valid(output)
                || loans.occurrences.get(output).resource
                    != TerminalSuspensionLoanResource::CompletedOutput)
        {
            return Err(CodecError::NonCanonicalEncoding);
        }
        if let TerminalSuspensionLoanBacking::RetainedOwner { live_value } = loan.backing
            && live_value as usize >= live_values.len()
        {
            return Err(CodecError::NonCanonicalEncoding);
        }
    }
    for live in live_values {
        if let TerminalSuspensionValueLoans::Retained { links } = live.loans
            && (links.is_empty() || loans.value_links.span(links).is_none())
        {
            return Err(CodecError::NonCanonicalEncoding);
        }
    }
    Ok(())
}

// `LifetimeDependency` and `OutputInput` rows record dependency/input metadata rather than
// physical retained loans, so `value_links` and `loan.parent` edges may not target them.
fn physical_loan(loans: &TerminalSuspensionLoans, loan: Handle<TerminalSuspensionLoan>) -> bool {
    loans.occurrences.is_valid(loan)
        && !matches!(
            loans.occurrences.get(loan).resource,
            TerminalSuspensionLoanResource::LifetimeDependency
                | TerminalSuspensionLoanResource::OutputInput
        )
}

#[cfg(test)]
mod tests {
    use super::{CallTarget, Field, decode_suspension_call_plan, encode_suspension_call_plan};
    use crate::codec_error::CodecError;
    use crate::sections::semantic_module::wire::{Reader, Writer};
    use semantic_vocabulary::{
        MachineId, ObligationId, OperationId, PlaceId, StructuralCaseId, StructuralTypeId,
        SuspensionCrossingId, ValueId,
    };
    use terminal_psi::{
        StructuralAccess, StructuralArgument, StructuralPathSegment, TerminalSuspensionCallPlan,
        TerminalSuspensionCallTarget, TerminalSuspensionLiveValue, TerminalSuspensionPlace,
        TerminalSuspensionStorage, TerminalSuspensionValueType, suspension_frontier_commitment,
    };

    #[test]
    fn suspension_paths_encode_only_live_segments_in_slot_order() {
        use StructuralPathSegment::{AllElements, FixedIndex, Referent};
        use terminal_psi::TerminalSuspensionLoans;

        let mut loans = TerminalSuspensionLoans::default();
        loans.paths.insert(FixedIndex(7));
        let middle = loans.paths.insert(Referent);
        loans.paths.insert(FixedIndex(11));

        let check = |loans: &TerminalSuspensionLoans, path: &[StructuralPathSegment]| {
            let mut expected = Writer::default();
            super::encode_structural_path(&mut expected, "suspension loan paths", path).unwrap();
            expected.bytes(&[0; 16]); // Empty value, supplier, input and occurrence tables.
            let mut actual = Writer::default();
            super::encode_loans(&mut actual, loans).unwrap();
            assert_eq!(actual.finish(), expected.finish());
        };
        check(&loans, &[FixedIndex(7), Referent, FixedIndex(11)]);
        assert!(loans.paths.free(middle));
        check(&loans, &[FixedIndex(7), FixedIndex(11)]);
        loans.paths.insert(AllElements);
        assert!(super::encode_loans(&mut Writer::default(), &loans).is_err());
        loans.paths.clear();
        check(&loans, &[]);
    }

    #[test]
    fn dynamic_suspension_target_keeps_its_slot_and_rejects_retired_tags() {
        for target in [
            TerminalSuspensionCallTarget::Dynamic {
                interface: 0,
                slot: 0,
            },
            TerminalSuspensionCallTarget::Dynamic {
                interface: 7,
                slot: 13,
            },
        ] {
            let mut writer = Writer::default();
            CallTarget::write(&mut writer, &target).unwrap();
            let bytes = writer.finish();
            let mut reader = Reader::new(&bytes);
            assert_eq!(
                CallTarget::read(&mut reader).expect("selector target"),
                target
            );
            assert_eq!(reader.remaining(), 0);
            assert_eq!(bytes[0], 5);
        }
        for retired in [3, 4] {
            let bytes = [retired];
            assert!(matches!(
                CallTarget::read(&mut Reader::new(&bytes)),
                Err(CodecError::InvalidTag("TerminalSuspensionCallTarget", tag)) if tag == retired
            ));
        }
    }

    #[test]
    fn suspension_target_binds_the_callable_value_and_its_contract() {
        let target = TerminalSuspensionCallTarget::Callable {
            callee: ValueId::new(7).unwrap(),
            contract: semantic_vocabulary::CallableContractId::new(19).unwrap(),
        };
        let mut writer = Writer::default();
        CallTarget::write(&mut writer, &target).unwrap();
        let bytes = writer.finish();
        let mut reader = Reader::new(&bytes);
        assert_eq!(bytes[0], 6);
        assert_eq!(CallTarget::read(&mut reader).unwrap(), target);
        assert_eq!(reader.remaining(), 0);
    }

    #[test]
    fn a_suspension_plan_records_the_live_value_and_its_loans() {
        let plan = TerminalSuspensionCallPlan {
            operation: OperationId::new(1).unwrap(),
            crossing: SuspensionCrossingId::new(2).unwrap(),
            target: TerminalSuspensionCallTarget::Machine(MachineId::new(3).unwrap()),
            live_value_count: 1,
            live_values: vec![TerminalSuspensionLiveValue {
                place: TerminalSuspensionPlace::Scalar(ValueId::new(4).unwrap()),
                value_type: TerminalSuspensionValueType::Scalar(
                    semantic_vocabulary::ScalarType::Boolean,
                ),
                storage: TerminalSuspensionStorage::Local,
                claim_count: 0,
                claims: Vec::new(),
                loans: terminal_psi::TerminalSuspensionValueLoans::ViewFree,
            }],
            loans: Default::default(),
        };
        let mut expected = Vec::new();
        expected.extend(1u64.to_le_bytes());
        expected.extend(2u64.to_le_bytes());
        expected.push(1); // Machine call target
        expected.extend(3u64.to_le_bytes());
        expected.extend(1u32.to_le_bytes()); // Live value count
        expected.extend(1u32.to_le_bytes()); // One value follows
        expected.push(1); // Scalar place
        expected.extend(4u64.to_le_bytes());
        expected.extend([1, 1, 3]); // Scalar value type, Boolean, local storage
        expected.extend([0; 8]); // Declared claim count and empty claim list
        expected.push(1); // View-free value
        expected.extend([0; 20]); // Five empty loan tables

        let mut writer = Writer::default();
        encode_suspension_call_plan(&mut writer, &plan).unwrap();
        assert_eq!(writer.finish(), expected);
        let mut reader = Reader::new(&expected);
        assert_eq!(decode_suspension_call_plan(&mut reader).unwrap(), plan);
        assert_eq!(reader.remaining(), 0);
    }

    #[test]
    fn suspension_storage_access_survives_wire_and_changes_identity() {
        let table = terminal_psi::TerminalIdentityTable::from(
            (0..64)
                .map(|identity_index| format!("identity-{identity_index}"))
                .collect::<Vec<_>>(),
        );
        let mut encodings = Vec::new();
        let mut commitments = Vec::new();
        for access in [
            StructuralAccess::Owned,
            StructuralAccess::SharedBorrow,
            StructuralAccess::MutableBorrow,
            StructuralAccess::WriteOnlyBorrow,
        ] {
            let selector = ValueId::new(7).expect("nonzero selector");
            let plan = TerminalSuspensionCallPlan {
                operation: OperationId::new(1).expect("nonzero operation"),
                crossing: SuspensionCrossingId::new(2).expect("nonzero crossing"),
                target: TerminalSuspensionCallTarget::Machine(
                    MachineId::new(3).expect("nonzero machine"),
                ),
                live_value_count: 1,
                live_values: vec![TerminalSuspensionLiveValue {
                    place: TerminalSuspensionPlace::Structural(StructuralArgument {
                        place: PlaceId::new(4).expect("nonzero place"),
                        access,
                        path: vec![
                            StructuralPathSegment::Case(
                                StructuralCaseId::new(5).expect("nonzero case"),
                            ),
                            StructuralPathSegment::Field(terminal_psi::TerminalIdentityIndex(13)),
                            StructuralPathSegment::Referent,
                            StructuralPathSegment::FixedIndex(2),
                            StructuralPathSegment::FixedRange { start: 1, end: 4 },
                            StructuralPathSegment::RuntimeIndex {
                                index: selector,
                                obligation: ObligationId::new(8).expect("nonzero obligation"),
                            },
                        ],
                    }),
                    value_type: TerminalSuspensionValueType::Structural(
                        StructuralTypeId::new(6).expect("nonzero structural type"),
                    ),
                    storage: TerminalSuspensionStorage::Local,
                    claim_count: 0,
                    claims: Vec::new(),
                    loans: terminal_psi::TerminalSuspensionValueLoans::Unresolved,
                }],
                loans: terminal_psi::TerminalSuspensionLoans::default(),
            };
            let mut writer = Writer::default();
            encode_suspension_call_plan(&mut writer, &plan).expect("encode frontier");
            let encoded = writer.finish();
            let mut reader = Reader::new(&encoded);
            let decoded = decode_suspension_call_plan(&mut reader).expect("decode frontier");
            assert_eq!(decoded, plan);
            assert_eq!(reader.remaining(), 0);

            let mut retained_values = Vec::new();
            decoded.live_values[0]
                .place
                .visit_value_ids(|value| retained_values.push(value));
            assert_eq!(retained_values, vec![selector]);
            let mut repeated = plan.clone();
            repeated.live_values.push(repeated.live_values[0].clone());
            repeated.live_value_count = 2;
            let mut writer = Writer::default();
            encode_suspension_call_plan(&mut writer, &repeated).expect("encode repeated storage");
            let bytes = writer.finish();
            assert_eq!(
                decode_suspension_call_plan(&mut Reader::new(&bytes))
                    .expect("decode repeated storage"),
                repeated
            );
            assert_ne!(
                suspension_frontier_commitment(&table, &repeated),
                suspension_frontier_commitment(&table, &plan)
            );
            let commitment = suspension_frontier_commitment(&table, &decoded);
            assert!(!encodings.contains(&encoded));
            assert!(!commitments.contains(&commitment));
            encodings.push(encoded);
            commitments.push(commitment);
        }
    }

    #[test]
    fn suspension_access_wire_rejects_accessless_module_format() {
        let mut encoded = super::super::super::super::super::MAGIC.to_vec();
        encoded.extend_from_slice(&130_u16.to_le_bytes());
        assert!(matches!(
            super::super::super::super::super::decode_module(&encoded),
            Err(CodecError::UnsupportedFormatMarker(130))
        ));
    }

    #[test]
    fn module_format_rejects_previous_layout() {
        let mut encoded = super::super::super::super::super::MAGIC.to_vec();
        let previous = super::super::super::super::super::FORMAT_MARKER - 1;
        encoded.extend_from_slice(&previous.to_le_bytes());
        assert!(matches!(
            super::super::super::super::super::decode_module(&encoded),
            Err(CodecError::UnsupportedFormatMarker(marker)) if marker == previous
        ));
    }

    #[test]
    fn suspension_loan_graph_round_trips_capture_and_dependency_identity() {
        let table = terminal_psi::TerminalIdentityTable::from(
            (0..64)
                .map(|identity_index| format!("identity-{identity_index}"))
                .collect::<Vec<_>>(),
        );
        use arena::HandleSpan;
        use terminal_psi::{
            TerminalSuspensionLoan, TerminalSuspensionLoanBacking, TerminalSuspensionLoanCapture,
            TerminalSuspensionLoanResource, TerminalSuspensionLoans, TerminalSuspensionValueLoans,
        };
        let selector = ValueId::new(17).expect("selector");
        let mut loans = TerminalSuspensionLoans::default();
        let path = loans
            .paths
            .insert_many([StructuralPathSegment::RuntimeIndex {
                index: selector,
                obligation: ObligationId::new(18).expect("bounds obligation"),
            }]);
        let parent = loans.occurrences.insert(TerminalSuspensionLoan {
            capture: TerminalSuspensionLoanCapture::Reference {
                formation: OperationId::new(5).expect("formation"),
                carrier: PlaceId::new(6).expect("carrier"),
                source: PlaceId::new(7).expect("backing"),
                source_access: StructuralAccess::Owned,
                source_path: path,
            },
            backing: TerminalSuspensionLoanBacking::RetainedOwner { live_value: 0 },
            resource: TerminalSuspensionLoanResource::DirectRoot,
            ..Default::default()
        });
        let alternative = loans.occurrences.insert(TerminalSuspensionLoan {
            resource: TerminalSuspensionLoanResource::DirectRoot,
            ..Default::default()
        });
        let suppliers = loans.supplier_links.insert_many([parent, alternative]);
        let child = loans.occurrences.insert(TerminalSuspensionLoan {
            parent,
            suppliers,
            resource: TerminalSuspensionLoanResource::Reborrow,
            access: StructuralAccess::WriteOnlyBorrow,
            active_at_call: true,
            ..Default::default()
        });
        let links = loans.value_links.insert_many([child]);
        let plan = TerminalSuspensionCallPlan {
            operation: OperationId::new(1).expect("call"),
            crossing: SuspensionCrossingId::new(2).expect("crossing"),
            target: TerminalSuspensionCallTarget::Machine(MachineId::new(3).expect("machine")),
            live_value_count: 1,
            live_values: vec![TerminalSuspensionLiveValue {
                place: TerminalSuspensionPlace::Structural(StructuralArgument {
                    place: PlaceId::new(7).expect("backing"),
                    access: StructuralAccess::Owned,
                    path: vec![],
                }),
                value_type: TerminalSuspensionValueType::Structural(
                    StructuralTypeId::new(8).expect("type"),
                ),
                storage: TerminalSuspensionStorage::Local,
                claim_count: 0,
                claims: vec![],
                loans: TerminalSuspensionValueLoans::Retained { links },
            }],
            loans,
        };
        let mut writer = Writer::default();
        encode_suspension_call_plan(&mut writer, &plan).expect("encode graph");
        let bytes = writer.finish();
        let mut reader = Reader::new(&bytes);
        let decoded = decode_suspension_call_plan(&mut reader).expect("decode graph");
        assert_eq!(decoded, plan);
        assert_eq!(reader.remaining(), 0);
        let mut selectors = Vec::new();
        decoded.visit_value_ids(|value| selectors.push(value));
        assert_eq!(selectors, vec![selector]);
        let mut output_plan = plan.clone();
        let call = OperationId::new(11).expect("completed helper call");
        let argument = StructuralArgument {
            place: PlaceId::new(12).expect("original evaluated output argument"),
            path: vec![],
            access: StructuralAccess::MutableBorrow,
        };
        let input = output_plan
            .loans
            .occurrences
            .insert(TerminalSuspensionLoan {
                capture: TerminalSuspensionLoanCapture::CallInput {
                    call,
                    argument: argument.clone(),
                    path,
                    stored: true,
                },
                backing: TerminalSuspensionLoanBacking::CapturedInput,
                resource: TerminalSuspensionLoanResource::OutputInput,
                ..Default::default()
            });
        let inputs = output_plan.loans.input_links.insert_many([input]);
        let output = output_plan
            .loans
            .occurrences
            .insert(TerminalSuspensionLoan {
                capture: TerminalSuspensionLoanCapture::CompletedOutput {
                    call,
                    argument,
                    path: HandleSpan::empty(),
                },
                inputs,
                resource: TerminalSuspensionLoanResource::CompletedOutput,
                ..Default::default()
            });
        output_plan.loans.occurrences.get_mut(output).backing =
            TerminalSuspensionLoanBacking::CompletedOutput { loan: output };
        let debt = output_plan
            .loans
            .occurrences
            .insert(TerminalSuspensionLoan {
                capture: TerminalSuspensionLoanCapture::InputDependencies,
                backing: TerminalSuspensionLoanBacking::InputDependencies,
                resource: TerminalSuspensionLoanResource::LifetimeDependency,
                inputs,
                ..Default::default()
            });
        let output_links = output_plan.loans.value_links.insert_many([output]);
        output_plan.live_values[0].loans = TerminalSuspensionValueLoans::Retained {
            links: output_links,
        };
        let encode = |plan: &TerminalSuspensionCallPlan| {
            let mut writer = Writer::default();
            encode_suspension_call_plan(&mut writer, plan).expect("encode completed output graph");
            writer.finish()
        };
        assert_eq!(
            decode_suspension_call_plan(&mut Reader::new(&encode(&output_plan)))
                .expect("decode completed output graph"),
            output_plan
        );
        let mut ordinary_plan = output_plan.clone();
        let ordinary_suppliers = ordinary_plan.loans.supplier_links.insert_many([parent]);
        let mut ordinary_input = ordinary_plan.loans.occurrences.get(input).clone();
        ordinary_input.resource = TerminalSuspensionLoanResource::DescriptorTransfer;
        ordinary_input.suppliers = ordinary_suppliers;
        let ordinary_input = ordinary_plan.loans.occurrences.insert(ordinary_input);
        assert_eq!(
            decode_suspension_call_plan(&mut Reader::new(&encode(&ordinary_plan)))
                .expect("decode retained ordinary call input"),
            ordinary_plan
        );
        for kind in [
            TerminalSuspensionLoanResource::DirectRoot,
            TerminalSuspensionLoanResource::Reborrow,
            TerminalSuspensionLoanResource::DescriptorTransfer,
        ] {
            let mut plan = ordinary_plan.clone();
            let input = plan.loans.occurrences.get_mut(ordinary_input);
            input.resource = kind;
            if kind == TerminalSuspensionLoanResource::Reborrow {
                input.parent = parent;
            }
            assert_eq!(
                decode_suspension_call_plan(&mut Reader::new(&encode(&plan)))
                    .expect("decode original incoming call input"),
                plan
            );
            plan.loans
                .occurrences
                .get_mut(ordinary_input)
                .active_at_call = true;
            assert!(decode_suspension_call_plan(&mut Reader::new(&encode(&plan))).is_err());
        }
        let mut wrong_capture = ordinary_plan.clone();
        wrong_capture
            .loans
            .occurrences
            .get_mut(ordinary_input)
            .capture = TerminalSuspensionLoanCapture::DescriptorTransfer;
        assert!(decode_suspension_call_plan(&mut Reader::new(&encode(&wrong_capture))).is_err());
        ordinary_plan
            .loans
            .occurrences
            .get_mut(ordinary_input)
            .suppliers = HandleSpan::empty();
        assert!(decode_suspension_call_plan(&mut Reader::new(&encode(&ordinary_plan))).is_err());
        let output_commitment = suspension_frontier_commitment(&table, &output_plan);
        for nonphysical in [input, debt] {
            let mut invalid = output_plan.clone();
            *invalid.loans.value_links.get_mut(output_links.start()) = nonphysical;
            assert!(decode_suspension_call_plan(&mut Reader::new(&encode(&invalid))).is_err());
            let mut invalid = output_plan.clone();
            invalid.loans.occurrences.get_mut(child).parent = nonphysical;
            assert!(decode_suspension_call_plan(&mut Reader::new(&encode(&invalid))).is_err());
        }
        let mut changed_input = output_plan.clone();
        let TerminalSuspensionLoanCapture::CallInput { stored, .. } =
            &mut changed_input.loans.occurrences.get_mut(input).capture
        else {
            unreachable!()
        };
        *stored = false;
        assert_ne!(
            suspension_frontier_commitment(&table, &changed_input),
            output_commitment
        );
        let mut absent_input = output_plan.clone();
        *absent_input.loans.input_links.get_mut(inputs.start()) = parent;
        assert!(decode_suspension_call_plan(&mut Reader::new(&encode(&absent_input))).is_err());
        let commitment = suspension_frontier_commitment(&table, &plan);
        let mut changed = plan.clone();
        changed.loans.occurrences.get_mut(child).suppliers = Default::default();
        assert_ne!(suspension_frontier_commitment(&table, &changed), commitment);
        changed = plan.clone();
        *changed.loans.supplier_links.get_mut(suppliers.start()) = alternative;
        assert_ne!(suspension_frontier_commitment(&table, &changed), commitment);
        changed = plan.clone();
        changed.loans.occurrences.get_mut(child).suppliers =
            HandleSpan::from_parts(suppliers.start(), suppliers.count() + 1);
        let mut writer = Writer::default();
        encode_suspension_call_plan(&mut writer, &changed).expect("encode invalid supplier span");
        assert!(decode_suspension_call_plan(&mut Reader::new(&writer.finish())).is_err());
        changed = plan.clone();
        *changed.loans.supplier_links.get_mut(suppliers.start()) = Default::default();
        let mut writer = Writer::default();
        encode_suspension_call_plan(&mut writer, &changed).expect("encode absent supplier");
        assert!(decode_suspension_call_plan(&mut Reader::new(&writer.finish())).is_err());
        changed = plan.clone();
        changed.loans.occurrences.get_mut(parent).capture =
            TerminalSuspensionLoanCapture::Reference {
                formation: OperationId::new(9).expect("different formation"),
                carrier: PlaceId::new(6).expect("carrier"),
                source: PlaceId::new(7).expect("backing"),
                source_access: StructuralAccess::Owned,
                source_path: HandleSpan::empty(),
            };
        assert_ne!(suspension_frontier_commitment(&table, &changed), commitment);
        let mut ingress = plan.clone();
        ingress.live_values[0].storage = TerminalSuspensionStorage::Parameter;
        let argument = StructuralArgument {
            place: PlaceId::new(7).expect("ingress place"),
            path: Vec::new(),
            access: StructuralAccess::MutableBorrow,
        };
        ingress.live_values[0].place = TerminalSuspensionPlace::Structural(argument.clone());
        *ingress.loans.occurrences.get_mut(child) = TerminalSuspensionLoan {
            capture: TerminalSuspensionLoanCapture::RetainedValue {
                live_value: 0,
                path: HandleSpan::empty(),
            },
            backing: TerminalSuspensionLoanBacking::IncomingReferent { argument },
            resource: TerminalSuspensionLoanResource::IncomingReference,
            access: StructuralAccess::MutableBorrow,
            active_at_call: true,
            ..Default::default()
        };
        let mut writer = Writer::default();
        encode_suspension_call_plan(&mut writer, &ingress).expect("encode ingress capture");
        assert_eq!(
            decode_suspension_call_plan(&mut Reader::new(&writer.finish()))
                .expect("decode ingress capture"),
            ingress
        );
        assert_ne!(suspension_frontier_commitment(&table, &ingress), commitment);
        ingress.live_values[0].storage = TerminalSuspensionStorage::CallArgument;
        let mut writer = Writer::default();
        encode_suspension_call_plan(&mut writer, &ingress).expect("encode wrong ingress role");
        assert!(decode_suspension_call_plan(&mut Reader::new(&writer.finish())).is_err());
        ingress.live_values[0].storage = TerminalSuspensionStorage::Parameter;
        ingress.loans.occurrences.get_mut(child).backing =
            TerminalSuspensionLoanBacking::RetainedOwner { live_value: 0 };
        let mut writer = Writer::default();
        encode_suspension_call_plan(&mut writer, &ingress).expect("encode descriptor as owner");
        assert!(decode_suspension_call_plan(&mut Reader::new(&writer.finish())).is_err());

        changed = plan;
        changed.live_values[0].storage = TerminalSuspensionStorage::CallArgument;
        changed.loans.occurrences.get_mut(child).capture =
            TerminalSuspensionLoanCapture::RetainedValue {
                live_value: 0,
                path: HandleSpan::empty(),
            };
        let mut writer = Writer::default();
        encode_suspension_call_plan(&mut writer, &changed).expect("encode actual capture");
        let decoded = decode_suspension_call_plan(&mut Reader::new(&writer.finish()))
            .expect("decode actual capture");
        assert_eq!(decoded, changed);
        let actual_commitment = suspension_frontier_commitment(&table, &changed);
        changed.loans.occurrences.get_mut(child).capture =
            TerminalSuspensionLoanCapture::RetainedValue {
                live_value: 1,
                path: HandleSpan::empty(),
            };
        assert_ne!(
            suspension_frontier_commitment(&table, &changed),
            actual_commitment
        );
        let mut writer = Writer::default();
        encode_suspension_call_plan(&mut writer, &changed).expect("encode absent actual");
        assert!(decode_suspension_call_plan(&mut Reader::new(&writer.finish())).is_err());
        changed.loans.occurrences.get_mut(child).capture =
            TerminalSuspensionLoanCapture::RetainedValue {
                live_value: 0,
                path,
            };
        assert_ne!(
            suspension_frontier_commitment(&table, &changed),
            actual_commitment
        );
        changed.live_values[0].storage = TerminalSuspensionStorage::Local;
        let mut writer = Writer::default();
        encode_suspension_call_plan(&mut writer, &changed).expect("encode wrong storage role");
        assert!(decode_suspension_call_plan(&mut Reader::new(&writer.finish())).is_err());
        changed.live_values[0].loans = TerminalSuspensionValueLoans::Retained {
            links: HandleSpan::from_parts(links.start(), links.count() + 1),
        };
        let mut writer = Writer::default();
        encode_suspension_call_plan(&mut writer, &changed)
            .expect("encode invalid foreign coordinates");
        assert!(decode_suspension_call_plan(&mut Reader::new(&writer.finish())).is_err());
    }
}
