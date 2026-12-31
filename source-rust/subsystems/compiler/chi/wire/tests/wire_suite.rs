use chi::{
    ChiBinaryOp, ChiBorrowMode, ChiBuilder, ChiCallTarget, ChiCompareOp, ChiCrashCause, ChiModule,
    ChiMultiplicity, ChiOrigin, ChiOverflowPolicy, ChiPattern, ChiRanking, ChiScalarType,
    ChiSecrecy, ChiSimdOp, MachineSpec,
};
use chi_admission::{ChiAdmissionRule, HostMachineSpec, HostRecordSpec, ReceivingEnvironment};
use chi_wire::{
    CHI_WIRE_MAGIC, CHI_WIRE_VERSION, ChiDecodeAndAdmitError, ChiDecodeLimits, ChiWireErrorKind,
    decode_and_admit_chi, decode_chi, encode_chi,
};

fn build_canonical_read_byte(storage: &mut ChiModule) {
    let mut builder = ChiBuilder::new(storage);
    let load_tag = builder.intern("lbz");
    let load_origin = ChiOrigin::GeneratorLocation {
        guest_pc: 0x8000_1000,
        op_index: 3,
        tag: load_tag,
    };

    let u8_ty = builder.ty_public_scalar(ChiScalarType::U8);
    let usize_ty = builder.ty_public_scalar(ChiScalarType::Usize);
    let byte_slice_ty = builder.ty_shared_slice(u8_ty);

    let bytes_param = builder.make_param("bytes", byte_slice_ty, ChiBorrowMode::SharedBorrow);
    let index_param = builder.make_param("index", usize_ty, ChiBorrowMode::Owned);

    let term_bytes = builder.term_param(0, load_origin);
    let term_len = builder.term_slice_length(term_bytes, load_origin);
    let term_index = builder.term_param(1, load_origin);
    let req_in_bounds = builder.prop_compare(ChiCompareOp::Lt, term_index, term_len, load_origin);

    let expr_bytes = builder.expr_param(0, load_origin);
    let expr_index = builder.expr_param(1, load_origin);
    let expr_loaded = builder.expr_index_load(expr_bytes, expr_index, load_origin);
    let stmt_ret = builder.stmt_return(Some(expr_loaded), load_origin);

    let machine_id = builder.add_machine(MachineSpec {
        name: "read_byte",
        is_public: true,
        parent_machine: None,
        parameters: &[bytes_param, index_param],
        return_type: u8_ty,
        requires: &[req_in_bounds],
        ensures: &[],
        reaches: &[],
        crashes: &[],
        ranking: ChiRanking::None,
        body_stmts: &[stmt_ret],
        origin: load_origin,
    });
    builder.set_entry_machine(machine_id);
}

#[test]
fn read_byte_wire_round_trip_determinism_and_admit() {
    let mut storage = ChiModule::new();
    build_canonical_read_byte(&mut storage);

    let bytes_first = encode_chi(storage.view()).expect("encode first");
    let bytes_second = encode_chi(storage.view()).expect("encode second");
    assert_eq!(
        bytes_first, bytes_second,
        "wire encoding must be deterministic"
    );

    const EXPECTED_READ_BYTE_HEX: &str = concat!(
        "434849000100000000000000",
        "04000000030000006c627a05000000627974657305000000696e64657809000000726561645f62797465",
        "0300000002020000020e00000401000000",
        "000000000000000000000000",
        "0300000002000000000200100080000000000300000001000000",
        "04010000000200100080000000000300000001000000",
        "02010000000200100080000000000300000001000000",
        "01000000020303000000020000000200100080000000000300000001000000",
        "0300000004000000000200100080000000000300000001000000",
        "04010000000200100080000000000300000001000000",
        "0d01000000020000000200100080000000000300000001000000",
        "0100000007030000000200100080000000000300000001000000",
        "010000000100000004000000010000000002000000020000000300000001030000000200000000",
        "010000000100000001000000000000000000000000000000000100000001000000",
        "0200100080000000000300000001000000"
    );
    let actual_hex: String = bytes_first
        .iter()
        .map(|byte| format!("{byte:02x}"))
        .collect();
    assert_eq!(bytes_first.len(), 373);
    assert_eq!(
        actual_hex, EXPECTED_READ_BYTE_HEX,
        "read_byte CHI\\0 v1 golden byte vector drifted"
    );
    assert_eq!(&bytes_first[0..4], &CHI_WIRE_MAGIC);
    assert_eq!(
        u32::from_le_bytes([
            bytes_first[4],
            bytes_first[5],
            bytes_first[6],
            bytes_first[7]
        ]),
        CHI_WIRE_VERSION
    );
    assert_eq!(
        u32::from_le_bytes([
            bytes_first[8],
            bytes_first[9],
            bytes_first[10],
            bytes_first[11]
        ]),
        0
    );

    let decoded = decode_chi(&bytes_first, &ChiDecodeLimits::default()).expect("decode read_byte");
    assert_eq!(decoded, storage);

    let reencoded = encode_chi(decoded.view()).expect("reencode");
    assert_eq!(reencoded, bytes_first);

    let env = ReceivingEnvironment::new();
    let admitted = decode_and_admit_chi(&bytes_first, &ChiDecodeLimits::default(), &env)
        .expect("decode_and_admit read_byte");
    assert_eq!(admitted.view().machines.len(), 1);
    assert_eq!(admitted.view().entry_machine, Some(0));
}

#[test]
fn read_byte_truncation_at_every_byte_offset_rejected() {
    let mut storage = ChiModule::new();
    build_canonical_read_byte(&mut storage);
    let valid_bytes = encode_chi(storage.view()).expect("encode");
    let limits = ChiDecodeLimits::default();

    for truncated_len in 0..valid_bytes.len() {
        let err = decode_chi(&valid_bytes[..truncated_len], &limits)
            .expect_err("truncated payload must fail");
        assert_eq!(
            err.kind,
            ChiWireErrorKind::UnexpectedEof,
            "truncation at length {} should yield UnexpectedEof, got {:?}",
            truncated_len,
            err
        );
    }
}

#[test]
fn full_vocabulary_wire_round_trip_and_admit() {
    let mut env = ReceivingEnvironment::new();
    env.admit_service("mmio");
    let h_u32 = env.ty_public_scalar(ChiScalarType::U32);
    let h_unit = env.ty_unit();
    let guest_id = env.register_record(HostRecordSpec {
        package_name: "silicon",
        module_path: "cpu",
        declaration_name: "GuestState",
        type_args: &[],
        multiplicity: ChiMultiplicity::Copy,
        is_visible: true,
        is_stale: false,
        fields: &[("r0", h_u32, true)],
    });
    let _ = guest_id;
    env.register_machine(HostMachineSpec {
        package_name: "silicon",
        module_path: "bus",
        declaration_name: "mmio_out",
        is_requirement_slot: true,
        is_visible: true,
        is_build_admitted: true,
        grants_declassification: false,
        parameters: &[("val", h_u32, ChiBorrowMode::Owned)],
        return_type: h_unit,
        reaches: &["mmio"],
        crashes: &[ChiCrashCause::Trap],
    });

    let mut storage = ChiModule::new();
    let mut b = ChiBuilder::new(&mut storage);
    let origin = ChiOrigin::SourceSpan {
        file_id: 2,
        start_byte: 10,
        byte_len: 42,
    };
    let ty_unit = b.ty_unit();
    let ty_u32 = b.ty_public_scalar(ChiScalarType::U32);
    let ty_ps = b.ty_packed_vector(ChiScalarType::F32, 2, ChiSecrecy::Public);
    let ty_f32 = b.ty_public_scalar(ChiScalarType::F32);
    let local_rec = b.add_local_record("Pair", ChiMultiplicity::Copy, &[("a", ty_u32)], origin);
    let ty_pair = b.ty_local_nominal(local_rec);
    let local_sum = b.add_local_sum(
        "MaybeU32",
        ChiMultiplicity::Copy,
        &[("None", None), ("Some", Some(ty_u32))],
        origin,
    );
    let ty_maybe = b.ty_local_nominal(local_sum);
    let imp_nom = b.add_imported_nominal("silicon", "cpu", "GuestState", &[], origin);
    let ty_guest = b.ty_imported_nominal(imp_nom);
    let ty_guest_mut = b.ty_mutable_ref(ty_guest);

    let p_val = b.make_param("val", ty_u32, ChiBorrowMode::Owned);
    let imp_mmio = b.add_imported_machine(
        "silicon",
        "bus",
        "mmio_out",
        true,
        &[p_val],
        ty_unit,
        &["mmio"],
        origin,
    );

    let e_state = b.expr_param(0, origin);
    let e_r0 = b.expr_field_read(e_state, "r0", origin);
    let e_one = b.expr_const_int(
        1,
        ChiScalarType::U32,
        ChiSecrecy::Public,
        ChiOverflowPolicy::Exact,
        origin,
    );
    let e_sum = b.expr_binary(ChiBinaryOp::Add, e_r0, e_one, origin);
    let e_rec = b.expr_record_literal(ty_pair, &[("a", e_sum)], origin);
    let e_rec_a = b.expr_field_read(e_rec, "a", origin);
    let e_some = b.expr_sum_literal(ty_maybe, "Some", Some(e_rec_a), origin);
    let e_f = b.expr_const_float(2.0f32.to_bits() as u64, ChiScalarType::F32, origin);
    let e_vec = b.expr_simd_op(ChiSimdOp::Splat, &[e_f], 2, origin);
    let e_madd = b.expr_simd_op(
        ChiSimdOp::PairedSingleMulAdd,
        &[e_vec, e_vec, e_vec],
        0,
        origin,
    );
    let s_vec = b.stmt_let(0, "ps", ty_ps, false, e_madd, origin);
    let s_assign = b.stmt_assign_field(e_state, "r0", e_rec_a, origin);
    let e_call = b.expr_call(ChiCallTarget::ImportedMachine(imp_mmio), &[e_rec_a], origin);
    let s_call = b.stmt_expr(e_call, origin);
    let s_ret_some = b.stmt_return(Some(e_rec_a), origin);
    let some_case_name = b.intern("Some");
    let arm_some = b.make_match_arm(
        ChiPattern::SumCase {
            case_name: some_case_name,
            binding_local: Some(1),
        },
        &[s_call, s_ret_some],
        None,
        origin,
    );
    let s_trap = b.stmt_crash(ChiCrashCause::Trap, origin);
    let none_case_name = b.intern("None");
    let arm_none = b.make_match_arm(
        ChiPattern::SumCase {
            case_name: none_case_name,
            binding_local: None,
        },
        &[s_trap],
        None,
        origin,
    );
    let s_match = b.stmt_local_match(e_some, &[arm_some, arm_none], origin);

    let m_p0 = b.make_param("state", ty_guest_mut, ChiBorrowMode::MutableBorrow);
    let r_mmio = b.intern("mmio");
    let _ = ty_f32;
    let m0 = b.add_machine(MachineSpec {
        name: "wire_full",
        is_public: true,
        parent_machine: None,
        parameters: &[m_p0],
        return_type: ty_u32,
        requires: &[],
        ensures: &[],
        reaches: &[r_mmio],
        crashes: &[ChiCrashCause::Trap],
        ranking: ChiRanking::None,
        body_stmts: &[s_vec, s_assign, s_match],
        origin,
    });
    b.set_entry_machine(m0);

    let bytes = encode_chi(storage.view()).expect("encode full vocab");
    let decoded = decode_chi(&bytes, &ChiDecodeLimits::default()).expect("decode full vocab");
    assert_eq!(decoded, storage);
    decode_and_admit_chi(&bytes, &ChiDecodeLimits::default(), &env)
        .expect("full vocab wire should admit");
}

#[test]
fn adversarial_wire_header_tags_limits_postorder_and_trailing_bytes() {
    let mut storage = ChiModule::new();
    build_canonical_read_byte(&mut storage);
    let valid = encode_chi(storage.view()).expect("encode");
    let limits = ChiDecodeLimits::default();

    // 1. Bad magic
    {
        let mut bad = valid.clone();
        bad[0] = b'P';
        assert_eq!(
            decode_chi(&bad, &limits).unwrap_err().kind,
            ChiWireErrorKind::InvalidMagic
        );
    }

    // 2. Stale / future version
    for bad_ver in [0u32, 2u32, 999u32] {
        let mut bad = valid.clone();
        bad[4..8].copy_from_slice(&bad_ver.to_le_bytes());
        assert_eq!(
            decode_chi(&bad, &limits).unwrap_err().kind,
            ChiWireErrorKind::UnsupportedVersion
        );
    }

    // 3. Non-zero reserved flags
    {
        let mut bad = valid.clone();
        bad[8..12].copy_from_slice(&1u32.to_le_bytes());
        assert_eq!(
            decode_chi(&bad, &limits).unwrap_err().kind,
            ChiWireErrorKind::NonZeroReservedFlags
        );
    }

    // 4. Trailing byte
    {
        let mut bad = valid.clone();
        bad.push(0x00);
        assert_eq!(
            decode_chi(&bad, &limits).unwrap_err().kind,
            ChiWireErrorKind::TrailingBytes
        );
    }

    // 5. Invalid UTF-8 in string pool
    {
        let mut bad = Vec::new();
        bad.extend_from_slice(&CHI_WIRE_MAGIC);
        bad.extend_from_slice(&CHI_WIRE_VERSION.to_le_bytes());
        bad.extend_from_slice(&0u32.to_le_bytes());
        bad.extend_from_slice(&1u32.to_le_bytes()); // 1 string
        bad.extend_from_slice(&2u32.to_le_bytes()); // len 2
        bad.extend_from_slice(&[0xFF, 0xFE]); // invalid UTF-8
        assert_eq!(
            decode_chi(&bad, &limits).unwrap_err().kind,
            ChiWireErrorKind::InvalidUtf8
        );
    }

    // 6. Huge count refused before allocation
    {
        let mut bad = Vec::new();
        bad.extend_from_slice(&CHI_WIRE_MAGIC);
        bad.extend_from_slice(&CHI_WIRE_VERSION.to_le_bytes());
        bad.extend_from_slice(&0u32.to_le_bytes());
        bad.extend_from_slice(&u32::MAX.to_le_bytes()); // string_count = u32::MAX
        assert_eq!(
            decode_chi(&bad, &limits).unwrap_err().kind,
            ChiWireErrorKind::LimitExceeded
        );
    }

    // 7. Unknown type tag
    {
        let mut bad = Vec::new();
        bad.extend_from_slice(&CHI_WIRE_MAGIC);
        bad.extend_from_slice(&CHI_WIRE_VERSION.to_le_bytes());
        bad.extend_from_slice(&0u32.to_le_bytes());
        bad.extend_from_slice(&0u32.to_le_bytes()); // 0 strings
        bad.extend_from_slice(&1u32.to_le_bytes()); // 1 type
        bad.push(0xFF); // invalid tag
        assert_eq!(
            decode_chi(&bad, &limits).unwrap_err().kind,
            ChiWireErrorKind::UnknownTag
        );
    }

    // 8. Postorder / cyclic expr on wire (expr 1 references expr 1)
    {
        let mut bad = Vec::new();
        bad.extend_from_slice(&CHI_WIRE_MAGIC);
        bad.extend_from_slice(&CHI_WIRE_VERSION.to_le_bytes());
        bad.extend_from_slice(&0u32.to_le_bytes());
        bad.extend_from_slice(&0u32.to_le_bytes()); // strings
        bad.extend_from_slice(&0u32.to_le_bytes()); // types
        bad.extend_from_slice(&0u32.to_le_bytes()); // local_nominals
        bad.extend_from_slice(&0u32.to_le_bytes()); // imported_nominals
        bad.extend_from_slice(&0u32.to_le_bytes()); // imported_machines
        bad.extend_from_slice(&0u32.to_le_bytes()); // terms
        bad.extend_from_slice(&0u32.to_le_bytes()); // props
        bad.extend_from_slice(&1u32.to_le_bytes()); // 1 expr
        bad.push(7); // Unary
        bad.push(2); // Not
        bad.extend_from_slice(&1u32.to_le_bytes()); // self-reference expr 1!
        bad.push(0); // origin None
        assert_eq!(
            decode_chi(&bad, &limits).unwrap_err().kind,
            ChiWireErrorKind::PostorderViolation
        );
    }

    // 9. Wire decode + admission routes through same admission refusal (shared slice write)
    {
        let mut bad_mod = ChiModule::new();
        let mut b = ChiBuilder::new(&mut bad_mod);
        let ty_unit = b.ty_unit();
        let ty_u8 = b.ty_public_scalar(ChiScalarType::U8);
        let ty_usize = b.ty_public_scalar(ChiScalarType::Usize);
        let ty_shared = b.ty_shared_slice(ty_u8);
        let p0 = b.make_param("bytes", ty_shared, ChiBorrowMode::SharedBorrow);
        let p1 = b.make_param("idx", ty_usize, ChiBorrowMode::Owned);
        let p2 = b.make_param("val", ty_u8, ChiBorrowMode::Owned);
        let e0 = b.expr_param(0, ChiOrigin::None);
        let e1 = b.expr_param(1, ChiOrigin::None);
        let e2 = b.expr_param(2, ChiOrigin::None);
        let s_store = b.stmt_index_store(e0, e1, e2, ChiOrigin::None);
        let s_ret = b.stmt_return(None, ChiOrigin::None);
        b.add_machine(MachineSpec {
            name: "bad_wire_write",
            is_public: true,
            parent_machine: None,
            parameters: &[p0, p1, p2],
            return_type: ty_unit,
            requires: &[],
            ensures: &[],
            reaches: &[],
            crashes: &[],
            ranking: ChiRanking::None,
            body_stmts: &[s_store, s_ret],
            origin: ChiOrigin::None,
        });
        let encoded = encode_chi(bad_mod.view()).expect("encodes syntactically valid IR");
        let err = decode_and_admit_chi(&encoded, &limits, &ReceivingEnvironment::new())
            .expect_err("wire admission must refuse shared slice write");
        match err {
            ChiDecodeAndAdmitError::Admission(adm) => {
                assert_eq!(adm.rule, ChiAdmissionRule::MutabilityViolation);
            }
            ChiDecodeAndAdmitError::Wire(wire_err) => {
                panic!("expected admission error, got wire error: {wire_err:?}");
            }
        }
    }

    // 10. Input exceeding `max_input_bytes` refused before reading
    {
        let tight = ChiDecodeLimits {
            max_input_bytes: 16,
            ..ChiDecodeLimits::default()
        };
        assert_eq!(
            decode_chi(&valid, &tight).unwrap_err().kind,
            ChiWireErrorKind::InputTooLarge
        );
    }

    // 11. Invalid bool tag (`2`) in ConstBool refused
    {
        let mut bad = Vec::new();
        bad.extend_from_slice(&CHI_WIRE_MAGIC);
        bad.extend_from_slice(&CHI_WIRE_VERSION.to_le_bytes());
        bad.extend_from_slice(&0u32.to_le_bytes());
        for _ in 0..7 {
            bad.extend_from_slice(&0u32.to_le_bytes());
        }
        bad.extend_from_slice(&1u32.to_le_bytes()); // 1 expr
        bad.push(1); // ConstBool
        bad.push(2); // invalid bool byte!
        bad.push(0); // origin None
        assert_eq!(
            decode_chi(&bad, &limits).unwrap_err().kind,
            ChiWireErrorKind::InvalidBoolTag
        );
    }

    // 12. Cyclic term on wire rejected via PostorderViolation
    {
        let mut bad = Vec::new();
        bad.extend_from_slice(&CHI_WIRE_MAGIC);
        bad.extend_from_slice(&CHI_WIRE_VERSION.to_le_bytes());
        bad.extend_from_slice(&0u32.to_le_bytes());
        for _ in 0..5 {
            bad.extend_from_slice(&0u32.to_le_bytes());
        }
        bad.extend_from_slice(&1u32.to_le_bytes()); // 1 term
        bad.push(4); // SliceLength
        bad.extend_from_slice(&1u32.to_le_bytes()); // self-reference term 1
        bad.push(0); // origin None
        assert_eq!(
            decode_chi(&bad, &limits).unwrap_err().kind,
            ChiWireErrorKind::PostorderViolation
        );
    }

    // 13. Encoder refuses hand-crafted non-postorder / cyclic module
    {
        let mut cyclic = ChiModule::new();
        cyclic.exprs.push(chi::ChiExprKind::Unary {
            op: chi::ChiUnaryOp::Not,
            operand: chi::ChiExprId(1),
        });
        cyclic.expr_origins.push(ChiOrigin::None);
        assert_eq!(
            encode_chi(cyclic.view()).unwrap_err().kind,
            ChiWireErrorKind::PostorderViolation
        );
    }
}
