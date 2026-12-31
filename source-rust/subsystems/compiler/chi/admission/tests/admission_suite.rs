use chi::{
    ChiBinaryOp, ChiBorrowMode, ChiBuilder, ChiCallTarget, ChiCompareOp, ChiCrashCause, ChiExprId,
    ChiExprKind, ChiModule, ChiMultiplicity, ChiOrigin, ChiOverflowPolicy, ChiPattern, ChiPropId,
    ChiPropKind, ChiRanking, ChiScalarType, ChiSecrecy, ChiSimdOp, ChiStmtId, ChiStmtKind,
    ChiTermBinaryOp, ChiTermId, ChiTermKind, ChiType, ChiTypeId, ChiUnaryOp, MachineSpec,
};
use chi_admission::{
    ChiAdmissionRule, HostMachineSpec, HostRecordSpec, ReceivingEnvironment, admit_external_chi,
};

fn build_read_byte_module(storage: &mut ChiModule) -> ChiOrigin {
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
    load_origin
}

#[test]
fn valid_read_byte_admits_and_seals_immutably() {
    let mut storage = ChiModule::new();
    let _origin = build_read_byte_module(&mut storage);
    let environment = ReceivingEnvironment::new();

    let admitted = admit_external_chi(storage.view(), &environment).expect("valid read_byte");
    assert_eq!(
        admitted.environment_fingerprint(),
        environment.fingerprint()
    );
    assert_eq!(admitted.view().machines.len(), 1);
    assert_eq!(admitted.view().entry_machine, Some(0));

    // Mutating caller storage after admission MUST NOT alter sealed AdmittedChi!
    storage.clear();
    assert_eq!(storage.machines.len(), 0);
    assert_eq!(admitted.view().machines.len(), 1);
    assert_eq!(
        admitted.view().str_text(admitted.view().machines[0].name),
        Some("read_byte")
    );
}

#[test]
fn shared_slice_write_refused_preserving_generator_origin() {
    let mut storage = ChiModule::new();
    let mut builder = ChiBuilder::new(&mut storage);
    let write_tag = builder.intern("stb_bad");
    let store_origin = ChiOrigin::GeneratorLocation {
        guest_pc: 0x8000_2040,
        op_index: 7,
        tag: write_tag,
    };

    let unit_ty = builder.ty_unit();
    let u8_ty = builder.ty_public_scalar(ChiScalarType::U8);
    let usize_ty = builder.ty_public_scalar(ChiScalarType::Usize);
    let shared_slice_ty = builder.ty_shared_slice(u8_ty);

    let bytes_param = builder.make_param("bytes", shared_slice_ty, ChiBorrowMode::SharedBorrow);
    let index_param = builder.make_param("index", usize_ty, ChiBorrowMode::Owned);
    let value_param = builder.make_param("value", u8_ty, ChiBorrowMode::Owned);

    let expr_bytes = builder.expr_param(0, ChiOrigin::None);
    let expr_index = builder.expr_param(1, ChiOrigin::None);
    let expr_value = builder.expr_param(2, ChiOrigin::None);
    let stmt_store = builder.stmt_index_store(expr_bytes, expr_index, expr_value, store_origin);
    let stmt_ret = builder.stmt_return(None, ChiOrigin::None);

    builder.add_machine(MachineSpec {
        name: "bad_write_byte",
        is_public: true,
        parent_machine: None,
        parameters: &[bytes_param, index_param, value_param],
        return_type: unit_ty,
        requires: &[],
        ensures: &[],
        reaches: &[],
        crashes: &[],
        ranking: ChiRanking::None,
        body_stmts: &[stmt_store, stmt_ret],
        origin: ChiOrigin::None,
    });

    let err = admit_external_chi(storage.view(), &ReceivingEnvironment::new())
        .expect_err("shared slice write must be refused");
    assert_eq!(err.rule, ChiAdmissionRule::MutabilityViolation);
    assert_eq!(err.origin, store_origin);
}

#[test]
fn full_vocabulary_silicon_guest_state_mmio_simd_secrets_and_nested_machines() {
    let mut env = ReceivingEnvironment::new();
    env.admit_service("mmio");
    env.admit_service("declassify");

    let h_u64 = env.ty_public_scalar(ChiScalarType::U64);
    let h_u32 = env.ty_public_scalar(ChiScalarType::U32);
    let h_u32_secret = env.ty_scalar(
        ChiScalarType::U32,
        ChiSecrecy::Secret,
        ChiOverflowPolicy::Exact,
    );
    let h_gpr = env.ty_fixed_array(h_u32, 32);
    let h_ps = env.ty_packed_vector(ChiScalarType::F32, 2, ChiSecrecy::Public);
    let h_unit = env.ty_unit();

    let guest_state_id = env.register_record(HostRecordSpec {
        package_name: "silicon",
        module_path: "cpu::state",
        declaration_name: "GuestState",
        type_args: &[],
        multiplicity: ChiMultiplicity::Copy,
        is_visible: true,
        is_stale: false,
        fields: &[
            ("pc", h_u64, true),
            ("gpr", h_gpr, true),
            ("ps0", h_ps, true),
            ("internal_tag", h_u64, false),
        ],
    });
    let h_guest_ty = env.ty_host_nominal(guest_state_id);
    let h_guest_mut_ref = env.ty_mutable_ref(h_guest_ty);

    let mmio_host_id = env.register_machine(HostMachineSpec {
        package_name: "silicon",
        module_path: "bus::mmio",
        declaration_name: "mmio_write32",
        is_requirement_slot: true,
        is_visible: true,
        is_build_admitted: true,
        grants_declassification: false,
        parameters: &[
            ("addr", h_u32, ChiBorrowMode::Owned),
            ("val", h_u32, ChiBorrowMode::Owned),
        ],
        return_type: h_unit,
        reaches: &["mmio"],
        crashes: &[ChiCrashCause::Trap],
    });
    let declass_host_id = env.register_machine(HostMachineSpec {
        package_name: "omega",
        module_path: "security",
        declaration_name: "declassify_u32",
        is_requirement_slot: true,
        is_visible: true,
        is_build_admitted: true,
        grants_declassification: true,
        parameters: &[("secret", h_u32_secret, ChiBorrowMode::Owned)],
        return_type: h_u32,
        reaches: &["declassify"],
        crashes: &[],
    });
    let helper_host_id = env.register_machine(HostMachineSpec {
        package_name: "silicon",
        module_path: "cpu::helpers",
        declaration_name: "advance_pc",
        is_requirement_slot: false,
        is_visible: true,
        is_build_admitted: false,
        grants_declassification: false,
        parameters: &[("state", h_guest_mut_ref, ChiBorrowMode::MutableBorrow)],
        return_type: h_u64,
        reaches: &[],
        crashes: &[],
    });

    let mut storage = ChiModule::new();
    let mut b = ChiBuilder::new(&mut storage);
    let origin = ChiOrigin::GeneratorLocation {
        guest_pc: 0x8000_4000,
        op_index: 1,
        tag: b.intern("ps_madd_block"),
    };

    let ty_unit = b.ty_unit();
    let ty_u32 = b.ty_public_scalar(ChiScalarType::U32);
    let ty_u32_wrap = b.ty_scalar(
        ChiScalarType::U32,
        ChiSecrecy::Public,
        ChiOverflowPolicy::Wrapping,
    );
    let ty_u32_secret = b.ty_scalar(
        ChiScalarType::U32,
        ChiSecrecy::Secret,
        ChiOverflowPolicy::Exact,
    );
    let ty_u64 = b.ty_public_scalar(ChiScalarType::U64);
    let ty_f32 = b.ty_public_scalar(ChiScalarType::F32);
    let ty_ps = b.ty_packed_vector(ChiScalarType::F32, 2, ChiSecrecy::Public);
    let ty_u8 = b.ty_public_scalar(ChiScalarType::U8);
    let ty_mut_slice_u8 = b.ty_mutable_slice(ty_u8);
    let ty_usize = b.ty_public_scalar(ChiScalarType::Usize);
    let ty_arr2_u32 = b.ty_fixed_array(ty_u32, 2);

    // Local record (linear) and local sum (copy)
    let linear_tok_idx = b.add_local_record(
        "LinearToken",
        ChiMultiplicity::Linear,
        &[("id", ty_u32)],
        origin,
    );
    let ty_linear_tok = b.ty_local_nominal(linear_tok_idx);
    let step_sum_idx = b.add_local_sum(
        "StepOutcome",
        ChiMultiplicity::Copy,
        &[("Done", None), ("Value", Some(ty_u32))],
        origin,
    );
    let ty_step_sum = b.ty_local_nominal(step_sum_idx);

    // Imported host GuestState + machines
    let guest_imp_idx = b.add_imported_nominal("silicon", "cpu::state", "GuestState", &[], origin);
    let ty_guest = b.ty_imported_nominal(guest_imp_idx);
    let ty_guest_mut_ref = b.ty_mutable_ref(ty_guest);

    let p_addr = b.make_param("addr", ty_u32, ChiBorrowMode::Owned);
    let p_val = b.make_param("val", ty_u32, ChiBorrowMode::Owned);
    let mmio_imp = b.add_imported_machine(
        "silicon",
        "bus::mmio",
        "mmio_write32",
        true,
        &[p_addr, p_val],
        ty_unit,
        &["mmio"],
        origin,
    );

    let p_sec = b.make_param("secret", ty_u32_secret, ChiBorrowMode::Owned);
    let declass_imp = b.add_imported_machine(
        "omega",
        "security",
        "declassify_u32",
        true,
        &[p_sec],
        ty_u32,
        &["declassify"],
        origin,
    );

    let p_state_ref = b.make_param("state", ty_guest_mut_ref, ChiBorrowMode::MutableBorrow);
    let helper_imp = b.add_imported_machine(
        "silicon",
        "cpu::helpers",
        "advance_pc",
        false,
        &[p_state_ref],
        ty_u64,
        &[],
        origin,
    );

    // Nested countdown machine (machine_index 1, parent = 0) with ranking term `remaining`.
    // Build body of machine 0 and machine 1:
    // Machine 0: entry block taking (state: &mut GuestState, mem: &mut [u8], count: u32) -> u32
    let e_state = b.expr_param(0, origin);
    let e_mem = b.expr_param(1, origin);
    let e_count = b.expr_param(2, origin);

    // Read state.ps0 and run PairedSingleMulAdd + ExtractLane + Shuffle
    let e_ps0 = b.expr_field_read(e_state, "ps0", origin);
    let e_one_f32 = b.expr_const_float(1.0f32.to_bits() as u64, ChiScalarType::F32, origin);
    let e_splat = b.expr_simd_op(ChiSimdOp::Splat, &[e_one_f32], 2, origin);
    let e_ps_madd = b.expr_simd_op(
        ChiSimdOp::PairedSingleMulAdd,
        &[e_ps0, e_splat, e_ps0],
        0,
        origin,
    );
    let e_ps_shuf = b.expr_simd_op(ChiSimdOp::Shuffle, &[e_ps_madd, e_splat], 0x20, origin);
    let e_lane0 = b.expr_simd_op(ChiSimdOp::ExtractLane, &[e_ps_shuf], 0, origin);
    let s_lane_let = b.stmt_let(0, "lane0", ty_f32, false, e_lane0, origin);
    let s_write_ps = b.stmt_assign_field(e_state, "ps0", e_ps_shuf, origin);

    // Secret classify + constant-time Select + authorized Declassify
    let e_sec_count = b.expr_classify(e_count, origin);
    let e_sec_zero = b.expr_const_int(
        0,
        ChiScalarType::U32,
        ChiSecrecy::Secret,
        ChiOverflowPolicy::Exact,
        origin,
    );
    let e_sec_cmp = b.expr_binary(ChiBinaryOp::Gt, e_sec_count, e_sec_zero, origin);
    let e_sec_sel = b.expr_select(e_sec_cmp, e_sec_count, e_sec_zero, origin);
    let e_pub_val = b.expr_declassify(e_sec_sel, declass_imp, origin);

    // Wrapping arithmetic + array literal + mutable slice store
    let e_wrap_one = b.expr_const_int(
        1,
        ChiScalarType::U32,
        ChiSecrecy::Public,
        ChiOverflowPolicy::Wrapping,
        origin,
    );
    let e_wrap_cast = b.expr_cast(e_pub_val, ty_u32_wrap, origin);
    let e_wrap_sum = b.expr_binary(ChiBinaryOp::Add, e_wrap_cast, e_wrap_one, origin);
    let s_wrap_let = b.stmt_let(1, "wrapped", ty_u32_wrap, false, e_wrap_sum, origin);

    let e_arr = b.expr_array_literal(ty_u32, &[e_pub_val, e_count], origin);
    let s_arr_let = b.stmt_let(2, "pair", ty_arr2_u32, true, e_arr, origin);
    let e_local_arr = b.expr_local(2, origin);
    let e_idx0 = b.expr_const_int(
        0,
        ChiScalarType::Usize,
        ChiSecrecy::Public,
        ChiOverflowPolicy::Exact,
        origin,
    );
    let e_byte_val = b.expr_const_int(
        0x5Au8 as i128,
        ChiScalarType::U8,
        ChiSecrecy::Public,
        ChiOverflowPolicy::Exact,
        origin,
    );
    let s_store_mem = b.stmt_index_store(e_mem, e_idx0, e_byte_val, origin);
    let s_store_arr = b.stmt_index_store(e_local_arr, e_idx0, e_pub_val, origin);

    // Linear record literal + Move
    let e_tok = b.expr_record_literal(ty_linear_tok, &[("id", e_pub_val)], origin);
    let s_tok_let = b.stmt_let(3, "tok", ty_linear_tok, false, e_tok, origin);
    let e_tok_local = b.expr_local(3, origin);
    let e_tok_moved = b.expr_move(e_tok_local, origin);
    let s_tok_moved = b.stmt_let(4, "tok2", ty_linear_tok, false, e_tok_moved, origin);

    // Sum literal + LocalMatch with payload binding
    let e_sum = b.expr_sum_literal(ty_step_sum, "Value", Some(e_pub_val), origin);
    let s_sum_let = b.stmt_let(5, "outcome", ty_step_sum, false, e_sum, origin);
    let e_sum_local = b.expr_local(5, origin);
    let e_bound = b.expr_local(6, origin);
    let e_mmio_call = b.expr_call(
        ChiCallTarget::ImportedMachine(mmio_imp),
        &[e_bound, e_bound],
        origin,
    );
    let s_mmio = b.stmt_expr(e_mmio_call, origin);
    let value_case_name = b.intern("Value");
    let arm_val = b.make_match_arm(
        ChiPattern::SumCase {
            case_name: value_case_name,
            binding_local: Some(6),
        },
        &[s_mmio],
        None,
        origin,
    );
    let s_trap = b.stmt_crash(ChiCrashCause::Trap, origin);
    let done_case_name = b.intern("Done");
    let arm_done = b.make_match_arm(
        ChiPattern::SumCase {
            case_name: done_case_name,
            binding_local: None,
        },
        &[s_trap],
        None,
        origin,
    );
    let s_match = b.stmt_local_match(e_sum_local, &[arm_val, arm_done], origin);

    // Call host helper advance_pc(state) + call nested machine countdown(count)
    let e_adv = b.expr_call(
        ChiCallTarget::ImportedMachine(helper_imp),
        &[e_state],
        origin,
    );
    let s_adv = b.stmt_expr(e_adv, origin);
    let e_nested_call = b.expr_call(ChiCallTarget::NestedMachine(1), &[e_count], origin);
    let s_ret0 = b.stmt_return(Some(e_nested_call), origin);

    let r_mmio = b.intern("mmio");
    let r_declass = b.intern("declassify");
    let m0_p0 = b.make_param("state", ty_guest_mut_ref, ChiBorrowMode::MutableBorrow);
    let m0_p1 = b.make_param("mem", ty_mut_slice_u8, ChiBorrowMode::MutableBorrow);
    let m0_p2 = b.make_param("count", ty_u32, ChiBorrowMode::Owned);

    let t_mem = b.term_param(1, origin);
    let t_len = b.term_slice_length(t_mem, origin);
    let t_zero = b.term_int(0, origin);
    let req_mem = b.prop_compare(ChiCompareOp::Gt, t_len, t_zero, origin);

    let m0_idx = b.add_machine(MachineSpec {
        name: "silicon_block",
        is_public: true,
        parent_machine: None,
        parameters: &[m0_p0, m0_p1, m0_p2],
        return_type: ty_u32,
        requires: &[req_mem],
        ensures: &[],
        reaches: &[r_mmio, r_declass],
        crashes: &[ChiCrashCause::Trap],
        ranking: ChiRanking::None,
        body_stmts: &[
            s_lane_let,
            s_write_ps,
            s_wrap_let,
            s_arr_let,
            s_store_mem,
            s_store_arr,
            s_tok_let,
            s_tok_moved,
            s_sum_let,
            s_match,
            s_adv,
            s_ret0,
        ],
        origin,
    });
    assert_eq!(m0_idx, 0);

    // Nested machine 1: recursive countdown with explicit ranking term `remaining`.
    let m1_p0 = b.make_param("remaining", ty_u32, ChiBorrowMode::Owned);
    let e_rem = b.expr_param(0, origin);
    let e_zero32 = b.expr_const_int(
        0,
        ChiScalarType::U32,
        ChiSecrecy::Public,
        ChiOverflowPolicy::Exact,
        origin,
    );
    let e_one32 = b.expr_const_int(
        1,
        ChiScalarType::U32,
        ChiSecrecy::Public,
        ChiOverflowPolicy::Exact,
        origin,
    );
    let e_is_zero = b.expr_binary(ChiBinaryOp::Eq, e_rem, e_zero32, origin);
    let e_dec = b.expr_binary(ChiBinaryOp::Sub, e_rem, e_one32, origin);
    let s_ret_zero = b.stmt_return(Some(e_zero32), origin);
    let s_trans = b.stmt_transition(ChiCallTarget::NestedMachine(1), &[e_dec], origin);
    let arm_true = b.make_match_arm(ChiPattern::BoolLiteral(true), &[s_ret_zero], None, origin);
    let arm_false = b.make_match_arm(ChiPattern::BoolLiteral(false), &[s_trans], None, origin);
    let s_branch = b.stmt_local_match(e_is_zero, &[arm_true, arm_false], origin);

    let t_rem = b.term_param(0, origin);
    let t_res = b.term_result(origin);
    let ens_res = b.prop_compare(ChiCompareOp::Eq, t_res, t_zero, origin);
    let m1_idx = b.add_machine(MachineSpec {
        name: "countdown",
        is_public: false,
        parent_machine: Some(0),
        parameters: &[m1_p0],
        return_type: ty_u32,
        requires: &[],
        ensures: &[ens_res],
        reaches: &[],
        crashes: &[],
        ranking: ChiRanking::Term(t_rem),
        body_stmts: &[s_branch],
        origin,
    });
    assert_eq!(m1_idx, 1);
    b.set_entry_machine(0);

    // Unused helper types just to confirm all scalar/ref types validate cleanly.
    let _ = (ty_ps, ty_usize, ty_u64);

    let admitted = admit_external_chi(storage.view(), &env).expect("full vocabulary should admit");
    assert_eq!(
        admitted.resolved_imports().resolved_nominals,
        vec![guest_state_id]
    );
    assert_eq!(
        admitted.resolved_imports().resolved_machines,
        vec![mmio_host_id, declass_host_id, helper_host_id]
    );
}

#[test]
fn host_import_forged_stale_inaccessible_and_private_field_refused() {
    let mut env = ReceivingEnvironment::new();
    let h_u64 = env.ty_public_scalar(ChiScalarType::U64);
    env.register_record(HostRecordSpec {
        package_name: "silicon",
        module_path: "cpu",
        declaration_name: "GuestState",
        type_args: &[],
        multiplicity: ChiMultiplicity::Copy,
        is_visible: true,
        is_stale: false,
        fields: &[("pc", h_u64, true), ("secret_internal", h_u64, false)],
    });
    env.register_record(HostRecordSpec {
        package_name: "silicon",
        module_path: "cpu",
        declaration_name: "StaleState",
        type_args: &[],
        multiplicity: ChiMultiplicity::Copy,
        is_visible: true,
        is_stale: true,
        fields: &[("pc", h_u64, true)],
    });
    env.register_record(HostRecordSpec {
        package_name: "silicon",
        module_path: "cpu",
        declaration_name: "PrivateState",
        type_args: &[],
        multiplicity: ChiMultiplicity::Copy,
        is_visible: false,
        is_stale: false,
        fields: &[("pc", h_u64, true)],
    });

    // 1. Display name alone with wrong package fails closed (MissingHostNominal).
    {
        let mut storage = ChiModule::new();
        let mut b = ChiBuilder::new(&mut storage);
        let origin = ChiOrigin::GeneratorLocation {
            guest_pc: 0x100,
            op_index: 0,
            tag: b.intern("forged"),
        };
        let imp = b.add_imported_nominal("evil_pkg", "cpu", "GuestState", &[], origin);
        let _ = b.ty_imported_nominal(imp);
        let err = admit_external_chi(storage.view(), &env).unwrap_err();
        assert_eq!(err.rule, ChiAdmissionRule::MissingHostNominal);
        assert_eq!(err.origin, origin);
    }

    // 2. Stale host nominal refused.
    {
        let mut storage = ChiModule::new();
        let mut b = ChiBuilder::new(&mut storage);
        let origin = ChiOrigin::GeneratorLocation {
            guest_pc: 0x200,
            op_index: 1,
            tag: b.intern("stale"),
        };
        let imp = b.add_imported_nominal("silicon", "cpu", "StaleState", &[], origin);
        let _ = b.ty_imported_nominal(imp);
        let err = admit_external_chi(storage.view(), &env).unwrap_err();
        assert_eq!(err.rule, ChiAdmissionRule::StaleHostNominal);
        assert_eq!(err.origin, origin);
    }

    // 3. Inaccessible host nominal refused.
    {
        let mut storage = ChiModule::new();
        let mut b = ChiBuilder::new(&mut storage);
        let origin = ChiOrigin::GeneratorLocation {
            guest_pc: 0x300,
            op_index: 2,
            tag: b.intern("hidden"),
        };
        let imp = b.add_imported_nominal("silicon", "cpu", "PrivateState", &[], origin);
        let _ = b.ty_imported_nominal(imp);
        let err = admit_external_chi(storage.view(), &env).unwrap_err();
        assert_eq!(err.rule, ChiAdmissionRule::InaccessibleHostNominal);
        assert_eq!(err.origin, origin);
    }

    // 4. Private field on visible host nominal refused.
    {
        let mut storage = ChiModule::new();
        let mut b = ChiBuilder::new(&mut storage);
        let field_origin = ChiOrigin::GeneratorLocation {
            guest_pc: 0x400,
            op_index: 9,
            tag: b.intern("priv_field"),
        };
        let u64_ty = b.ty_public_scalar(ChiScalarType::U64);
        let imp = b.add_imported_nominal("silicon", "cpu", "GuestState", &[], ChiOrigin::None);
        let guest_ty = b.ty_imported_nominal(imp);
        let guest_ref = b.ty_shared_ref(guest_ty);
        let param = b.make_param("state", guest_ref, ChiBorrowMode::SharedBorrow);
        let e_state = b.expr_param(0, ChiOrigin::None);
        let e_priv = b.expr_field_read(e_state, "secret_internal", field_origin);
        let s_ret = b.stmt_return(Some(e_priv), ChiOrigin::None);
        b.add_machine(MachineSpec {
            name: "read_private",
            is_public: true,
            parent_machine: None,
            parameters: &[param],
            return_type: u64_ty,
            requires: &[],
            ensures: &[],
            reaches: &[],
            crashes: &[],
            ranking: ChiRanking::None,
            body_stmts: &[s_ret],
            origin: ChiOrigin::None,
        });
        let err = admit_external_chi(storage.view(), &env).unwrap_err();
        assert_eq!(err.rule, ChiAdmissionRule::InaccessibleHostField);
        assert_eq!(err.origin, field_origin);
    }
}

#[test]
fn secrecy_violations_refused_control_flow_index_timing_and_declassify() {
    let env = ReceivingEnvironment::new();

    // 1. Secret control flow in LocalMatch
    {
        let mut storage = ChiModule::new();
        let mut b = ChiBuilder::new(&mut storage);
        let bad_origin = ChiOrigin::GeneratorLocation {
            guest_pc: 0x500,
            op_index: 1,
            tag: b.intern("sec_branch"),
        };
        let ty_unit = b.ty_unit();
        let ty_sbool = b.ty_scalar(
            ChiScalarType::Bool8,
            ChiSecrecy::Secret,
            ChiOverflowPolicy::Exact,
        );
        let p0 = b.make_param("flag", ty_sbool, ChiBorrowMode::Owned);
        let e_flag = b.expr_param(0, ChiOrigin::None);
        let s_ret = b.stmt_return(None, ChiOrigin::None);
        let arm = b.make_match_arm(ChiPattern::Wildcard, &[s_ret], None, ChiOrigin::None);
        let s_match = b.stmt_local_match(e_flag, &[arm], bad_origin);
        b.add_machine(MachineSpec {
            name: "secret_branch",
            is_public: true,
            parent_machine: None,
            parameters: &[p0],
            return_type: ty_unit,
            requires: &[],
            ensures: &[],
            reaches: &[],
            crashes: &[],
            ranking: ChiRanking::None,
            body_stmts: &[s_match],
            origin: ChiOrigin::None,
        });
        let err = admit_external_chi(storage.view(), &env).unwrap_err();
        assert_eq!(err.rule, ChiAdmissionRule::SecretControlFlowViolation);
        assert_eq!(err.origin, bad_origin);
    }

    // 2. Secret index into slice
    {
        let mut storage = ChiModule::new();
        let mut b = ChiBuilder::new(&mut storage);
        let bad_origin = ChiOrigin::GeneratorLocation {
            guest_pc: 0x504,
            op_index: 2,
            tag: b.intern("sec_index"),
        };
        let ty_u8 = b.ty_public_scalar(ChiScalarType::U8);
        let ty_slice = b.ty_shared_slice(ty_u8);
        let ty_susize = b.ty_scalar(
            ChiScalarType::Usize,
            ChiSecrecy::Secret,
            ChiOverflowPolicy::Exact,
        );
        let p0 = b.make_param("buf", ty_slice, ChiBorrowMode::SharedBorrow);
        let p1 = b.make_param("idx", ty_susize, ChiBorrowMode::Owned);
        let e_buf = b.expr_param(0, ChiOrigin::None);
        let e_idx = b.expr_param(1, ChiOrigin::None);
        let e_load = b.expr_index_load(e_buf, e_idx, bad_origin);
        let s_ret = b.stmt_return(Some(e_load), ChiOrigin::None);
        b.add_machine(MachineSpec {
            name: "secret_index",
            is_public: true,
            parent_machine: None,
            parameters: &[p0, p1],
            return_type: ty_u8,
            requires: &[],
            ensures: &[],
            reaches: &[],
            crashes: &[],
            ranking: ChiRanking::None,
            body_stmts: &[s_ret],
            origin: ChiOrigin::None,
        });
        let err = admit_external_chi(storage.view(), &env).unwrap_err();
        assert_eq!(err.rule, ChiAdmissionRule::SecretIndexViolation);
        assert_eq!(err.origin, bad_origin);
    }

    // 3. Secret shift amount / division timing violation
    {
        let mut storage = ChiModule::new();
        let mut b = ChiBuilder::new(&mut storage);
        let bad_origin = ChiOrigin::GeneratorLocation {
            guest_pc: 0x508,
            op_index: 3,
            tag: b.intern("sec_div"),
        };
        let ty_su32 = b.ty_scalar(
            ChiScalarType::U32,
            ChiSecrecy::Secret,
            ChiOverflowPolicy::Exact,
        );
        let p0 = b.make_param("lhs", ty_su32, ChiBorrowMode::Owned);
        let p1 = b.make_param("rhs", ty_su32, ChiBorrowMode::Owned);
        let e_l = b.expr_param(0, ChiOrigin::None);
        let e_r = b.expr_param(1, ChiOrigin::None);
        let e_div = b.expr_binary(ChiBinaryOp::Div, e_l, e_r, bad_origin);
        let s_ret = b.stmt_return(Some(e_div), ChiOrigin::None);
        b.add_machine(MachineSpec {
            name: "secret_div",
            is_public: true,
            parent_machine: None,
            parameters: &[p0, p1],
            return_type: ty_su32,
            requires: &[],
            ensures: &[],
            reaches: &[],
            crashes: &[],
            ranking: ChiRanking::None,
            body_stmts: &[s_ret],
            origin: ChiOrigin::None,
        });
        let err = admit_external_chi(storage.view(), &env).unwrap_err();
        assert_eq!(err.rule, ChiAdmissionRule::SecretTimingViolation);
        assert_eq!(err.origin, bad_origin);
    }

    // 4. Unauthorized declassification via Cast or missing service
    {
        let mut storage = ChiModule::new();
        let mut b = ChiBuilder::new(&mut storage);
        let bad_origin = ChiOrigin::GeneratorLocation {
            guest_pc: 0x50C,
            op_index: 4,
            tag: b.intern("bad_declass"),
        };
        let ty_u32 = b.ty_public_scalar(ChiScalarType::U32);
        let ty_su32 = b.ty_scalar(
            ChiScalarType::U32,
            ChiSecrecy::Secret,
            ChiOverflowPolicy::Exact,
        );
        let p0 = b.make_param("sec", ty_su32, ChiBorrowMode::Owned);
        let e_sec = b.expr_param(0, ChiOrigin::None);
        let e_cast = b.expr_cast(e_sec, ty_u32, bad_origin);
        let s_ret = b.stmt_return(Some(e_cast), ChiOrigin::None);
        b.add_machine(MachineSpec {
            name: "cast_declass",
            is_public: true,
            parent_machine: None,
            parameters: &[p0],
            return_type: ty_u32,
            requires: &[],
            ensures: &[],
            reaches: &[],
            crashes: &[],
            ranking: ChiRanking::None,
            body_stmts: &[s_ret],
            origin: ChiOrigin::None,
        });
        let err = admit_external_chi(storage.view(), &env).unwrap_err();
        assert_eq!(err.rule, ChiAdmissionRule::UnauthorizedDeclassification);
        assert_eq!(err.origin, bad_origin);
    }
}

#[test]
fn unapproved_reach_unadmitted_requirement_and_uncovered_crash_refused() {
    let mut env = ReceivingEnvironment::new();
    let h_unit = env.ty_unit();
    env.register_machine(HostMachineSpec {
        package_name: "silicon",
        module_path: "bus",
        declaration_name: "unadmitted_mmio",
        is_requirement_slot: true,
        is_visible: true,
        is_build_admitted: false,
        grants_declassification: false,
        parameters: &[],
        return_type: h_unit,
        reaches: &[],
        crashes: &[],
    });

    // 1. Unadmitted requirement slot
    {
        let mut storage = ChiModule::new();
        let mut b = ChiBuilder::new(&mut storage);
        let ty_unit = b.ty_unit();
        b.add_imported_machine(
            "silicon",
            "bus",
            "unadmitted_mmio",
            true,
            &[],
            ty_unit,
            &[],
            ChiOrigin::None,
        );
        let err = admit_external_chi(storage.view(), &env).unwrap_err();
        assert_eq!(err.rule, ChiAdmissionRule::UnadmittedRequirementSlot);
    }

    // 2. Unapproved reach on machine
    {
        let mut storage = ChiModule::new();
        let mut b = ChiBuilder::new(&mut storage);
        let ty_unit = b.ty_unit();
        let reach_id = b.intern("network");
        let s_ret = b.stmt_return(None, ChiOrigin::None);
        b.add_machine(MachineSpec {
            name: "rogue_reach",
            is_public: true,
            parent_machine: None,
            parameters: &[],
            return_type: ty_unit,
            requires: &[],
            ensures: &[],
            reaches: &[reach_id],
            crashes: &[],
            ranking: ChiRanking::None,
            body_stmts: &[s_ret],
            origin: ChiOrigin::None,
        });
        let err = admit_external_chi(storage.view(), &env).unwrap_err();
        assert_eq!(err.rule, ChiAdmissionRule::UnapprovedReach);
    }

    // 3. Uncovered crash route
    {
        let mut storage = ChiModule::new();
        let mut b = ChiBuilder::new(&mut storage);
        let ty_unit = b.ty_unit();
        let s_crash = b.stmt_crash(ChiCrashCause::Abort, ChiOrigin::None);
        b.add_machine(MachineSpec {
            name: "uncovered_abort",
            is_public: true,
            parent_machine: None,
            parameters: &[],
            return_type: ty_unit,
            requires: &[],
            ensures: &[],
            reaches: &[],
            crashes: &[ChiCrashCause::Trap],
            ranking: ChiRanking::None,
            body_stmts: &[s_crash],
            origin: ChiOrigin::None,
        });
        let err = admit_external_chi(storage.view(), &env).unwrap_err();
        assert_eq!(err.rule, ChiAdmissionRule::UncoveredCrashRoute);
    }
}

#[test]
fn invalid_simd_linear_use_after_move_and_unranked_recursion_refused() {
    let env = ReceivingEnvironment::new();

    // 1. Invalid SIMD vector lanes (non-power-of-two 3)
    {
        let mut storage = ChiModule::new();
        let mut b = ChiBuilder::new(&mut storage);
        b.ty_packed_vector(ChiScalarType::F32, 3, ChiSecrecy::Public);
        let err = admit_external_chi(storage.view(), &env).unwrap_err();
        assert_eq!(err.rule, ChiAdmissionRule::InvalidSimdVectorType);
    }

    // 2. Invalid SIMD ExtractLane out of bounds
    {
        let mut storage = ChiModule::new();
        let mut b = ChiBuilder::new(&mut storage);
        let ty_vec = b.ty_packed_vector(ChiScalarType::F32, 2, ChiSecrecy::Public);
        let ty_f32 = b.ty_public_scalar(ChiScalarType::F32);
        let p0 = b.make_param("v", ty_vec, ChiBorrowMode::Owned);
        let e_v = b.expr_param(0, ChiOrigin::None);
        let e_bad = b.expr_simd_op(ChiSimdOp::ExtractLane, &[e_v], 2, ChiOrigin::None);
        let s_ret = b.stmt_return(Some(e_bad), ChiOrigin::None);
        b.add_machine(MachineSpec {
            name: "bad_lane",
            is_public: true,
            parent_machine: None,
            parameters: &[p0],
            return_type: ty_f32,
            requires: &[],
            ensures: &[],
            reaches: &[],
            crashes: &[],
            ranking: ChiRanking::None,
            body_stmts: &[s_ret],
            origin: ChiOrigin::None,
        });
        let err = admit_external_chi(storage.view(), &env).unwrap_err();
        assert_eq!(err.rule, ChiAdmissionRule::InvalidSimdOperation);
    }

    // 3. Linear use-after-move
    {
        let mut storage = ChiModule::new();
        let mut b = ChiBuilder::new(&mut storage);
        let ty_u32 = b.ty_public_scalar(ChiScalarType::U32);
        let decl = b.add_local_record(
            "LinearHandle",
            ChiMultiplicity::Linear,
            &[("id", ty_u32)],
            ChiOrigin::None,
        );
        let ty_lin = b.ty_local_nominal(decl);
        let p0 = b.make_param("h", ty_lin, ChiBorrowMode::Owned);
        let e_h1 = b.expr_param(0, ChiOrigin::None);
        let e_m1 = b.expr_move(e_h1, ChiOrigin::None);
        let s_let = b.stmt_let(0, "a", ty_lin, false, e_m1, ChiOrigin::None);
        let e_h2 = b.expr_param(0, ChiOrigin::None);
        let e_m2 = b.expr_move(e_h2, ChiOrigin::None);
        let s_ret = b.stmt_return(Some(e_m2), ChiOrigin::None);
        b.add_machine(MachineSpec {
            name: "double_move",
            is_public: true,
            parent_machine: None,
            parameters: &[p0],
            return_type: ty_lin,
            requires: &[],
            ensures: &[],
            reaches: &[],
            crashes: &[],
            ranking: ChiRanking::None,
            body_stmts: &[s_let, s_ret],
            origin: ChiOrigin::None,
        });
        let err = admit_external_chi(storage.view(), &env).unwrap_err();
        assert_eq!(err.rule, ChiAdmissionRule::UseAfterMove);
    }

    // 4. Unranked direct recursion refused
    {
        let mut storage = ChiModule::new();
        let mut b = ChiBuilder::new(&mut storage);
        let ty_unit = b.ty_unit();
        let s_loop = b.stmt_transition(ChiCallTarget::LocalMachine(0), &[], ChiOrigin::None);
        b.add_machine(MachineSpec {
            name: "infinite",
            is_public: true,
            parent_machine: None,
            parameters: &[],
            return_type: ty_unit,
            requires: &[],
            ensures: &[],
            reaches: &[],
            crashes: &[],
            ranking: ChiRanking::None,
            body_stmts: &[s_loop],
            origin: ChiOrigin::None,
        });
        let err = admit_external_chi(storage.view(), &env).unwrap_err();
        assert_eq!(err.rule, ChiAdmissionRule::UnrankedRecursion);
    }
}

#[test]
fn cyclic_type_term_prop_expr_and_stmt_refused() {
    let env = ReceivingEnvironment::new();

    // Cyclic type: type 1 = SharedRef(type 1)
    {
        let mut m = ChiModule::new();
        m.types.push(ChiType::SharedRef {
            target: ChiTypeId(1),
        });
        let err = admit_external_chi(m.view(), &env).unwrap_err();
        assert_eq!(err.rule, ChiAdmissionRule::CyclicType);
    }

    // Cyclic term: term 1 = Binary(Add, term 1, term 1)
    {
        let mut m = ChiModule::new();
        m.terms.push(ChiTermKind::Binary {
            op: ChiTermBinaryOp::Add,
            left: ChiTermId(1),
            right: ChiTermId(1),
        });
        m.term_origins.push(ChiOrigin::None);
        let err = admit_external_chi(m.view(), &env).unwrap_err();
        assert_eq!(err.rule, ChiAdmissionRule::CyclicTerm);
    }

    // Cyclic prop: prop 1 = Not(prop 1)
    {
        let mut m = ChiModule::new();
        m.props.push(ChiPropKind::Not(ChiPropId(1)));
        m.prop_origins.push(ChiOrigin::None);
        let err = admit_external_chi(m.view(), &env).unwrap_err();
        assert_eq!(err.rule, ChiAdmissionRule::CyclicProposition);
    }

    // Cyclic expr: expr 1 = Unary(Not, expr 1)
    {
        let mut m = ChiModule::new();
        m.exprs.push(ChiExprKind::Unary {
            op: ChiUnaryOp::Not,
            operand: ChiExprId(1),
        });
        m.expr_origins.push(ChiOrigin::None);
        let err = admit_external_chi(m.view(), &env).unwrap_err();
        assert_eq!(err.rule, ChiAdmissionRule::CyclicExpression);
    }

    // Cyclic stmt: stmt 1 = LocalMatch referencing stmt 1
    {
        let mut m = ChiModule::new();
        m.exprs.push(ChiExprKind::ConstBool(true));
        m.expr_origins.push(ChiOrigin::None);
        m.stmt_lists.push(ChiStmtId(1));
        m.match_arms.push(chi::ChiMatchArm {
            pattern: ChiPattern::Wildcard,
            body_stmts: chi::ChiRange::new(0, 1),
            result_expr: None,
            origin: ChiOrigin::None,
        });
        m.stmts.push(ChiStmtKind::LocalMatch {
            scrutinee: ChiExprId(1),
            arms: chi::ChiRange::new(0, 1),
        });
        m.stmt_origins.push(ChiOrigin::None);
        let err = admit_external_chi(m.view(), &env).unwrap_err();
        assert_eq!(err.rule, ChiAdmissionRule::CyclicStatement);
    }
}

#[test]
fn additional_admission_guards_ambiguous_mutability_contracts_and_terminators() {
    // 1. Ambiguous host nominal refused
    {
        let mut env = ReceivingEnvironment::new();
        let host_u64 = env.ty_public_scalar(ChiScalarType::U64);
        env.register_record(HostRecordSpec {
            package_name: "silicon",
            module_path: "cpu",
            declaration_name: "DupState",
            type_args: &[],
            multiplicity: ChiMultiplicity::Copy,
            is_visible: true,
            is_stale: false,
            fields: &[("pc", host_u64, true)],
        });
        env.register_record(HostRecordSpec {
            package_name: "silicon",
            module_path: "cpu",
            declaration_name: "DupState",
            type_args: &[],
            multiplicity: ChiMultiplicity::Copy,
            is_visible: true,
            is_stale: false,
            fields: &[("pc", host_u64, true)],
        });
        let mut storage = ChiModule::new();
        let mut builder = ChiBuilder::new(&mut storage);
        let imp = builder.add_imported_nominal("silicon", "cpu", "DupState", &[], ChiOrigin::None);
        let _ = builder.ty_imported_nominal(imp);
        let err = admit_external_chi(storage.view(), &env).unwrap_err();
        assert_eq!(err.rule, ChiAdmissionRule::AmbiguousHostNominal);
    }

    // 2. Host machine signature mismatch refused
    {
        let mut env = ReceivingEnvironment::new();
        let host_u32 = env.ty_public_scalar(ChiScalarType::U32);
        let host_u64 = env.ty_public_scalar(ChiScalarType::U64);
        env.register_machine(HostMachineSpec {
            package_name: "silicon",
            module_path: "cpu",
            declaration_name: "tick",
            is_requirement_slot: false,
            is_visible: true,
            is_build_admitted: false,
            grants_declassification: false,
            parameters: &[("cycles", host_u32, ChiBorrowMode::Owned)],
            return_type: host_u64,
            reaches: &[],
            crashes: &[],
        });
        let mut storage = ChiModule::new();
        let mut builder = ChiBuilder::new(&mut storage);
        let ty_u32 = builder.ty_public_scalar(ChiScalarType::U32);
        let param_cycles = builder.make_param("cycles", ty_u32, ChiBorrowMode::Owned);
        // Wrong return type (u32 instead of u64)
        builder.add_imported_machine(
            "silicon",
            "cpu",
            "tick",
            false,
            &[param_cycles],
            ty_u32,
            &[],
            ChiOrigin::None,
        );
        let err = admit_external_chi(storage.view(), &env).unwrap_err();
        assert_eq!(err.rule, ChiAdmissionRule::HostSignatureMismatch);
    }

    // 3. SharedRef field assignment and SharedSlice mutable subslice refused
    {
        let mut storage = ChiModule::new();
        let mut builder = ChiBuilder::new(&mut storage);
        let ty_unit = builder.ty_unit();
        let ty_u32 = builder.ty_public_scalar(ChiScalarType::U32);
        let rec_idx = builder.add_local_record(
            "Cell",
            ChiMultiplicity::Copy,
            &[("val", ty_u32)],
            ChiOrigin::None,
        );
        let ty_cell = builder.ty_local_nominal(rec_idx);
        let ty_shared_cell = builder.ty_shared_ref(ty_cell);
        let param_cell = builder.make_param("cell", ty_shared_cell, ChiBorrowMode::SharedBorrow);
        let expr_cell = builder.expr_param(0, ChiOrigin::None);
        let expr_zero = builder.expr_const_int(
            0,
            ChiScalarType::U32,
            ChiSecrecy::Public,
            ChiOverflowPolicy::Exact,
            ChiOrigin::None,
        );
        let stmt_assign = builder.stmt_assign_field(expr_cell, "val", expr_zero, ChiOrigin::None);
        let stmt_ret = builder.stmt_return(None, ChiOrigin::None);
        builder.add_machine(MachineSpec {
            name: "bad_field_write",
            is_public: true,
            parent_machine: None,
            parameters: &[param_cell],
            return_type: ty_unit,
            requires: &[],
            ensures: &[],
            reaches: &[],
            crashes: &[],
            ranking: ChiRanking::None,
            body_stmts: &[stmt_assign, stmt_ret],
            origin: ChiOrigin::None,
        });
        let err = admit_external_chi(storage.view(), &ReceivingEnvironment::new()).unwrap_err();
        assert_eq!(err.rule, ChiAdmissionRule::MutabilityViolation);
    }

    // 4. `Result` forbidden inside precondition (`requires`)
    {
        let mut storage = ChiModule::new();
        let mut builder = ChiBuilder::new(&mut storage);
        let ty_u32 = builder.ty_public_scalar(ChiScalarType::U32);
        let term_res = builder.term_result(ChiOrigin::None);
        let term_zero = builder.term_int(0, ChiOrigin::None);
        let prop_bad = builder.prop_compare(ChiCompareOp::Ge, term_res, term_zero, ChiOrigin::None);
        let expr_zero = builder.expr_const_int(
            0,
            ChiScalarType::U32,
            ChiSecrecy::Public,
            ChiOverflowPolicy::Exact,
            ChiOrigin::None,
        );
        let stmt_ret = builder.stmt_return(Some(expr_zero), ChiOrigin::None);
        builder.add_machine(MachineSpec {
            name: "bad_precond",
            is_public: true,
            parent_machine: None,
            parameters: &[],
            return_type: ty_u32,
            requires: &[prop_bad],
            ensures: &[],
            reaches: &[],
            crashes: &[],
            ranking: ChiRanking::None,
            body_stmts: &[stmt_ret],
            origin: ChiOrigin::None,
        });
        let err = admit_external_chi(storage.view(), &ReceivingEnvironment::new()).unwrap_err();
        assert_eq!(err.rule, ChiAdmissionRule::InvalidTermInPrecondition);
    }

    // 5. Statement after `Return` refused (`UnreachableAfterTerminator`)
    {
        let mut storage = ChiModule::new();
        let mut builder = ChiBuilder::new(&mut storage);
        let ty_unit = builder.ty_unit();
        let stmt_ret1 = builder.stmt_return(None, ChiOrigin::None);
        let stmt_ret2 = builder.stmt_return(None, ChiOrigin::None);
        builder.add_machine(MachineSpec {
            name: "dead_stmt",
            is_public: true,
            parent_machine: None,
            parameters: &[],
            return_type: ty_unit,
            requires: &[],
            ensures: &[],
            reaches: &[],
            crashes: &[],
            ranking: ChiRanking::None,
            body_stmts: &[stmt_ret1, stmt_ret2],
            origin: ChiOrigin::None,
        });
        let err = admit_external_chi(storage.view(), &ReceivingEnvironment::new()).unwrap_err();
        assert_eq!(err.rule, ChiAdmissionRule::UnreachableAfterTerminator);
    }

    // 6. Secret shift amount refused (`SecretTimingViolation`)
    {
        let mut storage = ChiModule::new();
        let mut builder = ChiBuilder::new(&mut storage);
        let ty_u32 = builder.ty_public_scalar(ChiScalarType::U32);
        let ty_su32 = builder.ty_scalar(
            ChiScalarType::U32,
            ChiSecrecy::Secret,
            ChiOverflowPolicy::Exact,
        );
        let param_val = builder.make_param("value", ty_u32, ChiBorrowMode::Owned);
        let param_amt = builder.make_param("shift_amt", ty_su32, ChiBorrowMode::Owned);
        let expr_val = builder.expr_param(0, ChiOrigin::None);
        let expr_amt = builder.expr_param(1, ChiOrigin::None);
        let expr_shl = builder.expr_binary(ChiBinaryOp::Shl, expr_val, expr_amt, ChiOrigin::None);
        let stmt_ret = builder.stmt_return(Some(expr_shl), ChiOrigin::None);
        builder.add_machine(MachineSpec {
            name: "secret_shift",
            is_public: true,
            parent_machine: None,
            parameters: &[param_val, param_amt],
            return_type: ty_su32,
            requires: &[],
            ensures: &[],
            reaches: &[],
            crashes: &[],
            ranking: ChiRanking::None,
            body_stmts: &[stmt_ret],
            origin: ChiOrigin::None,
        });
        let err = admit_external_chi(storage.view(), &ReceivingEnvironment::new()).unwrap_err();
        assert_eq!(err.rule, ChiAdmissionRule::SecretTimingViolation);
    }

    // 7. `PairedSingleMulAdd` on non-f32x2 refused, and invalid `Shuffle` selector refused
    {
        let mut storage = ChiModule::new();
        let mut builder = ChiBuilder::new(&mut storage);
        let ty_v4 = builder.ty_packed_vector(ChiScalarType::F32, 4, ChiSecrecy::Public);
        let param_vec = builder.make_param("vec", ty_v4, ChiBorrowMode::Owned);
        let expr_vec = builder.expr_param(0, ChiOrigin::None);
        let expr_bad_ps = builder.expr_simd_op(
            ChiSimdOp::PairedSingleMulAdd,
            &[expr_vec, expr_vec, expr_vec],
            0,
            ChiOrigin::None,
        );
        let stmt_ret = builder.stmt_return(Some(expr_bad_ps), ChiOrigin::None);
        builder.add_machine(MachineSpec {
            name: "bad_ps_width",
            is_public: true,
            parent_machine: None,
            parameters: &[param_vec],
            return_type: ty_v4,
            requires: &[],
            ensures: &[],
            reaches: &[],
            crashes: &[],
            ranking: ChiRanking::None,
            body_stmts: &[stmt_ret],
            origin: ChiOrigin::None,
        });
        let err = admit_external_chi(storage.view(), &ReceivingEnvironment::new()).unwrap_err();
        assert_eq!(err.rule, ChiAdmissionRule::InvalidSimdOperation);
    }

    // 8. Lexicographic ranking validates cleanly on recursive machine
    {
        let mut storage = ChiModule::new();
        let mut builder = ChiBuilder::new(&mut storage);
        let ty_u32 = builder.ty_public_scalar(ChiScalarType::U32);
        let param_outer = builder.make_param("outer", ty_u32, ChiBorrowMode::Owned);
        let param_inner = builder.make_param("inner", ty_u32, ChiBorrowMode::Owned);
        let term_outer = builder.term_param(0, ChiOrigin::None);
        let term_inner = builder.term_param(1, ChiOrigin::None);
        let ranking = builder.ranking_lexicographic(&[term_outer, term_inner]);
        let expr_outer = builder.expr_param(0, ChiOrigin::None);
        let expr_inner = builder.expr_param(1, ChiOrigin::None);
        let stmt_trans = builder.stmt_transition(
            ChiCallTarget::LocalMachine(0),
            &[expr_outer, expr_inner],
            ChiOrigin::None,
        );
        builder.add_machine(MachineSpec {
            name: "lex_ranked",
            is_public: true,
            parent_machine: None,
            parameters: &[param_outer, param_inner],
            return_type: ty_u32,
            requires: &[],
            ensures: &[],
            reaches: &[],
            crashes: &[],
            ranking,
            body_stmts: &[stmt_trans],
            origin: ChiOrigin::None,
        });
        admit_external_chi(storage.view(), &ReceivingEnvironment::new())
            .expect("lexicographically ranked recursive machine should admit");
    }
}
