#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

use chi::{
    ChiBinaryOp, ChiBorrowMode, ChiBuilder, ChiCallTarget, ChiCompareOp, ChiCrashCause, ChiModule,
    ChiMultiplicity, ChiOrigin, ChiOverflowPolicy, ChiPattern, ChiRanking, ChiScalarType,
    ChiSecrecy, ChiSimdOp, ChiTermBinaryOp, MachineSpec,
};
use chi_admission::{HostRecordSpec, ReceivingEnvironment, admit_external_chi};
use chi_to_psi::{
    ChiCompileDiagnostic, check_admitted_chi, compile_admitted_chi, compile_chi_bytes,
};
use chi_wire::encode_chi;

/// Exact 373-byte `CHI\0` v1 golden vector from `chi/wire/tests/wire_suite.rs`.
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

fn decode_hex_bytes(hex_text: &str) -> Vec<u8> {
    let raw_bytes = hex_text.as_bytes();
    assert_eq!(raw_bytes.len() % 2, 0);
    let mut output = Vec::with_capacity(raw_bytes.len() / 2);
    let mut offset = 0usize;
    while offset < raw_bytes.len() {
        let pair = std::str::from_utf8(&raw_bytes[offset..offset + 2]).expect("ascii hex");
        let parsed = u8::from_str_radix(pair, 16).expect("valid hex byte");
        output.push(parsed);
        offset += 2;
    }
    output
}

fn format_diagnostics(diagnostics: &[ChiCompileDiagnostic]) -> String {
    diagnostics
        .iter()
        .map(|entry| entry.formatted.as_str())
        .collect::<Vec<_>>()
        .join("\n")
}

fn build_read_byte_module(storage: &mut ChiModule, include_bounds_precondition: bool) {
    let mut builder = ChiBuilder::new(storage);
    let load_tag = builder.intern("lbz");
    let load_origin = ChiOrigin::GeneratorLocation {
        guest_pc: 0x8000_1000,
        op_index: 3,
        tag: load_tag,
    };

    let u8_type = builder.ty_public_scalar(ChiScalarType::U8);
    let usize_type = builder.ty_public_scalar(ChiScalarType::Usize);
    let byte_slice_type = builder.ty_shared_slice(u8_type);

    let bytes_param = builder.make_param("bytes", byte_slice_type, ChiBorrowMode::SharedBorrow);
    let index_param = builder.make_param("index", usize_type, ChiBorrowMode::Owned);

    let requires_list = if include_bounds_precondition {
        let term_bytes = builder.term_param(0, load_origin);
        let term_len = builder.term_slice_length(term_bytes, load_origin);
        let term_index = builder.term_param(1, load_origin);
        let req_in_bounds =
            builder.prop_compare(ChiCompareOp::Lt, term_index, term_len, load_origin);
        vec![req_in_bounds]
    } else {
        Vec::new()
    };

    let expr_bytes = builder.expr_param(0, load_origin);
    let expr_index = builder.expr_param(1, load_origin);
    let expr_loaded = builder.expr_index_load(expr_bytes, expr_index, load_origin);
    let stmt_ret = builder.stmt_return(Some(expr_loaded), load_origin);

    let machine_index = builder.add_machine(MachineSpec {
        name: "read_byte",
        is_public: true,
        parent_machine: None,
        parameters: &[bytes_param, index_param],
        return_type: u8_type,
        requires: &requires_list,
        ensures: &[],
        reaches: &[],
        crashes: &[],
        ranking: ChiRanking::None,
        body_stmts: &[stmt_ret],
        origin: load_origin,
    });
    builder.set_entry_machine(machine_index);
}

#[test]
fn canonical_read_byte_valid_builder_and_golden_wire_publish_psi() {
    let environment = ReceivingEnvironment::new();

    // 1. In-memory ChiBuilder path.
    let mut storage = ChiModule::new();
    build_read_byte_module(&mut storage, true);
    let wire_bytes = encode_chi(storage.view()).expect("encode read_byte");
    let golden_bytes = decode_hex_bytes(EXPECTED_READ_BYTE_HEX);
    assert_eq!(golden_bytes.len(), 373);
    assert_eq!(wire_bytes, golden_bytes);

    let admitted = admit_external_chi(storage.view(), &environment).expect("admit read_byte");
    let from_builder = compile_admitted_chi(&admitted, &environment).unwrap_or_else(|errors| {
        panic!("builder read_byte failed:\n{}", format_diagnostics(&errors))
    });
    assert_eq!(
        from_builder.machine_id("read_byte"),
        Some(from_builder.entry())
    );
    assert!(!from_builder.psi().semantic_module().machines.is_empty());

    // 2. Exact 373-byte CHI\0 v1 golden wire path.
    let from_wire = compile_chi_bytes(&golden_bytes, &environment)
        .unwrap_or_else(|errors| panic!("wire read_byte failed:\n{}", format_diagnostics(&errors)));
    assert_eq!(from_wire.machine_id("read_byte"), Some(from_wire.entry()));
    assert_eq!(
        from_builder.psi().view().identity(),
        from_wire.psi().view().identity(),
        "builder and CHI\\0 wire must produce byte-identical semantic Psi identity"
    );
}

#[test]
fn canonical_read_byte_missing_bounds_is_refused_by_stage_06_with_guest_origin() {
    let environment = ReceivingEnvironment::new();
    let mut storage = ChiModule::new();
    build_read_byte_module(&mut storage, false);

    // Passes chi-admission cleanly; MUST be refused by Stage 06 before publication.
    let admitted = admit_external_chi(storage.view(), &environment)
        .expect("read_byte without bounds is structurally admissible");
    let diagnostics = compile_admitted_chi(&admitted, &environment)
        .expect_err("Stage 06 MUST refuse unguarded slice index load");
    assert!(!diagnostics.is_empty());
    let has_guest_origin = diagnostics.iter().any(|entry| {
        matches!(
            entry.origin,
            Some(ChiOrigin::GeneratorLocation {
                guest_pc: 0x8000_1000,
                op_index: 3,
                ..
            })
        ) && entry.origin_tag.as_deref() == Some("lbz")
            && entry.formatted.contains("guest_pc=0x80001000 op#3 (lbz)")
    });
    assert!(
        has_guest_origin,
        "expected guest_pc=0x80001000 op#3 (lbz) in Stage 06 refusal:\n{}",
        format_diagnostics(&diagnostics)
    );
}

#[test]
fn exact_wrapping_and_saturating_arithmetic_twins() {
    let environment = ReceivingEnvironment::new();

    // Negative twin: unguarded Exact u32 add MUST be refused by Stage 06 with guest PC.
    {
        let mut storage = ChiModule::new();
        let mut builder = ChiBuilder::new(&mut storage);
        let add_tag = builder.intern("add_exact");
        let add_origin = ChiOrigin::GeneratorLocation {
            guest_pc: 0x8000_2040,
            op_index: 7,
            tag: add_tag,
        };
        let exact_u32 = builder.ty_scalar(
            ChiScalarType::U32,
            ChiSecrecy::Public,
            ChiOverflowPolicy::Exact,
        );
        let left_param = builder.make_param("left", exact_u32, ChiBorrowMode::Owned);
        let right_param = builder.make_param("right", exact_u32, ChiBorrowMode::Owned);
        let left_expr = builder.expr_param(0, add_origin);
        let right_expr = builder.expr_param(1, add_origin);
        let sum_expr = builder.expr_binary(ChiBinaryOp::Add, left_expr, right_expr, add_origin);
        let ret_stmt = builder.stmt_return(Some(sum_expr), add_origin);
        let machine_index = builder.add_machine(MachineSpec {
            name: "unguarded_add",
            is_public: true,
            parent_machine: None,
            parameters: &[left_param, right_param],
            return_type: exact_u32,
            requires: &[],
            ensures: &[],
            reaches: &[],
            crashes: &[],
            ranking: ChiRanking::None,
            body_stmts: &[ret_stmt],
            origin: add_origin,
        });
        builder.set_entry_machine(machine_index);

        let admitted = admit_external_chi(storage.view(), &environment).expect("admit");
        let diagnostics = compile_admitted_chi(&admitted, &environment)
            .expect_err("Stage 06 MUST refuse unguarded Exact u32 overflow");
        assert!(
            diagnostics.iter().any(|entry| entry
                .formatted
                .contains("guest_pc=0x80002040 op#7 (add_exact)")),
            "missing guest origin in exact overflow refusal:\n{}",
            format_diagnostics(&diagnostics)
        );
    }

    // Positive twins: guarded Exact add, Wrapping add, and Saturating add.
    for (case_name, policy, add_guard) in [
        ("guarded_exact_add", ChiOverflowPolicy::Exact, true),
        ("wrapping_add", ChiOverflowPolicy::Wrapping, false),
        ("saturating_add", ChiOverflowPolicy::Saturating, false),
    ] {
        let mut storage = ChiModule::new();
        let mut builder = ChiBuilder::new(&mut storage);
        let scalar_type = builder.ty_scalar(ChiScalarType::U32, ChiSecrecy::Public, policy);
        let left_param = builder.make_param("left", scalar_type, ChiBorrowMode::Owned);
        let right_param = builder.make_param("right", scalar_type, ChiBorrowMode::Owned);

        let requires = if add_guard {
            let left_term = builder.term_param(0, ChiOrigin::None);
            let right_term = builder.term_param(1, ChiOrigin::None);
            let ceiling = builder.term_int(1_000, ChiOrigin::None);
            let left_bounded =
                builder.prop_compare(ChiCompareOp::Le, left_term, ceiling, ChiOrigin::None);
            let right_bounded =
                builder.prop_compare(ChiCompareOp::Le, right_term, ceiling, ChiOrigin::None);
            vec![left_bounded, right_bounded]
        } else {
            Vec::new()
        };

        let left_expr = builder.expr_param(0, ChiOrigin::None);
        let right_expr = builder.expr_param(1, ChiOrigin::None);
        let sum_expr =
            builder.expr_binary(ChiBinaryOp::Add, left_expr, right_expr, ChiOrigin::None);
        let ret_stmt = builder.stmt_return(Some(sum_expr), ChiOrigin::None);
        let machine_index = builder.add_machine(MachineSpec {
            name: case_name,
            is_public: true,
            parent_machine: None,
            parameters: &[left_param, right_param],
            return_type: scalar_type,
            requires: &requires,
            ensures: &[],
            reaches: &[],
            crashes: &[],
            ranking: ChiRanking::None,
            body_stmts: &[ret_stmt],
            origin: ChiOrigin::None,
        });
        builder.set_entry_machine(machine_index);

        let admitted = admit_external_chi(storage.view(), &environment).expect("admit");
        compile_admitted_chi(&admitted, &environment).unwrap_or_else(|errors| {
            panic!(
                "{case_name} should pass Stage 06:\n{}",
                format_diagnostics(&errors)
            )
        });
    }
}

#[test]
fn secrecy_classify_select_accepted_and_secret_branch_refused() {
    let environment = ReceivingEnvironment::new();

    // Positive twin: Classify + branchless Select on Secret condition.
    {
        let mut storage = ChiModule::new();
        let mut builder = ChiBuilder::new(&mut storage);
        let pub_u32 = builder.ty_scalar(
            ChiScalarType::U32,
            ChiSecrecy::Public,
            ChiOverflowPolicy::Wrapping,
        );
        let sec_u32 = builder.ty_scalar(
            ChiScalarType::U32,
            ChiSecrecy::Secret,
            ChiOverflowPolicy::Wrapping,
        );
        let flag_param = builder.make_param("flag", pub_u32, ChiBorrowMode::Owned);
        let first_param = builder.make_param("first", sec_u32, ChiBorrowMode::Owned);
        let second_param = builder.make_param("second", sec_u32, ChiBorrowMode::Owned);

        let flag_expr = builder.expr_param(0, ChiOrigin::None);
        let secret_flag = builder.expr_classify(flag_expr, ChiOrigin::None);
        let secret_zero = builder.expr_const_int(
            0,
            ChiScalarType::U32,
            ChiSecrecy::Secret,
            ChiOverflowPolicy::Wrapping,
            ChiOrigin::None,
        );
        let cond_expr =
            builder.expr_binary(ChiBinaryOp::Ne, secret_flag, secret_zero, ChiOrigin::None);
        let first_expr = builder.expr_param(1, ChiOrigin::None);
        let second_expr = builder.expr_param(2, ChiOrigin::None);
        let selected = builder.expr_select(cond_expr, first_expr, second_expr, ChiOrigin::None);
        let ret_stmt = builder.stmt_return(Some(selected), ChiOrigin::None);

        let machine_index = builder.add_machine(MachineSpec {
            name: "secret_select",
            is_public: true,
            parent_machine: None,
            parameters: &[flag_param, first_param, second_param],
            return_type: sec_u32,
            requires: &[],
            ensures: &[],
            reaches: &[],
            crashes: &[],
            ranking: ChiRanking::None,
            body_stmts: &[ret_stmt],
            origin: ChiOrigin::None,
        });
        builder.set_entry_machine(machine_index);

        let admitted =
            admit_external_chi(storage.view(), &environment).expect("admit secret_select");
        // Stage 06 (`secret_flow.rs`) MUST accept branchless `Classify` + `Select`.
        let checked = check_admitted_chi(&admitted, &environment).unwrap_or_else(|errors| {
            panic!(
                "secret_select should pass Stage 06:\n{}",
                format_diagnostics(&errors)
            )
        });
        assert_eq!(checked.machine_id("secret_select"), Some(checked.entry()));
        // Stage 07 portable `PSITERM\0` format 341 now encodes classified secret
        // operations cleanly (`#30901`).
        let compiled = checked.publish().unwrap_or_else(|errors| {
            panic!(
                "secret_select should publish cleanly into PublishedPsi:\n{}",
                format_diagnostics(&errors)
            )
        });
        assert_eq!(compiled.machine_id("secret_select"), Some(compiled.entry()));
    }

    // Positive twin B: Public `Select` passes Stage 06 AND publishes portable `PublishedPsi`.
    {
        let mut storage = ChiModule::new();
        let mut builder = ChiBuilder::new(&mut storage);
        let pub_u32 = builder.ty_scalar(
            ChiScalarType::U32,
            ChiSecrecy::Public,
            ChiOverflowPolicy::Wrapping,
        );
        let flag_param = builder.make_param("flag", pub_u32, ChiBorrowMode::Owned);
        let first_param = builder.make_param("first", pub_u32, ChiBorrowMode::Owned);
        let second_param = builder.make_param("second", pub_u32, ChiBorrowMode::Owned);
        let flag_expr = builder.expr_param(0, ChiOrigin::None);
        let zero_expr = builder.expr_const_int(
            0,
            ChiScalarType::U32,
            ChiSecrecy::Public,
            ChiOverflowPolicy::Wrapping,
            ChiOrigin::None,
        );
        let cond_expr = builder.expr_binary(ChiBinaryOp::Ne, flag_expr, zero_expr, ChiOrigin::None);
        let first_expr = builder.expr_param(1, ChiOrigin::None);
        let second_expr = builder.expr_param(2, ChiOrigin::None);
        let selected = builder.expr_select(cond_expr, first_expr, second_expr, ChiOrigin::None);
        let ret_stmt = builder.stmt_return(Some(selected), ChiOrigin::None);
        let machine_index = builder.add_machine(MachineSpec {
            name: "public_select",
            is_public: true,
            parent_machine: None,
            parameters: &[flag_param, first_param, second_param],
            return_type: pub_u32,
            requires: &[],
            ensures: &[],
            reaches: &[],
            crashes: &[],
            ranking: ChiRanking::None,
            body_stmts: &[ret_stmt],
            origin: ChiOrigin::None,
        });
        builder.set_entry_machine(machine_index);
        let admitted =
            admit_external_chi(storage.view(), &environment).expect("admit public_select");
        compile_admitted_chi(&admitted, &environment).unwrap_or_else(|errors| {
            panic!(
                "public_select should publish PublishedPsi:\n{}",
                format_diagnostics(&errors)
            )
        });
    }

    // Negative twin: LocalMatch branching on Secret bool MUST be refused before publication.
    {
        let mut storage = ChiModule::new();
        let mut builder = ChiBuilder::new(&mut storage);
        let secret_bool = builder.ty_scalar(
            ChiScalarType::Bool8,
            ChiSecrecy::Secret,
            ChiOverflowPolicy::Exact,
        );
        let pub_u32 = builder.ty_public_scalar(ChiScalarType::U32);
        let cond_param = builder.make_param("secret_cond", secret_bool, ChiBorrowMode::Owned);

        let one = builder.expr_const_int(
            1,
            ChiScalarType::U32,
            ChiSecrecy::Public,
            ChiOverflowPolicy::Exact,
            ChiOrigin::None,
        );
        let two = builder.expr_const_int(
            2,
            ChiScalarType::U32,
            ChiSecrecy::Public,
            ChiOverflowPolicy::Exact,
            ChiOrigin::None,
        );
        let ret_one = builder.stmt_return(Some(one), ChiOrigin::None);
        let ret_two = builder.stmt_return(Some(two), ChiOrigin::None);
        let arm_true = builder.make_match_arm(
            ChiPattern::BoolLiteral(true),
            &[ret_one],
            None,
            ChiOrigin::None,
        );
        let arm_false = builder.make_match_arm(
            ChiPattern::BoolLiteral(false),
            &[ret_two],
            None,
            ChiOrigin::None,
        );
        let cond_expr = builder.expr_param(0, ChiOrigin::None);
        let match_stmt =
            builder.stmt_local_match(cond_expr, &[arm_true, arm_false], ChiOrigin::None);

        let machine_index = builder.add_machine(MachineSpec {
            name: "secret_branch",
            is_public: true,
            parent_machine: None,
            parameters: &[cond_param],
            return_type: pub_u32,
            requires: &[],
            ensures: &[],
            reaches: &[],
            crashes: &[],
            ranking: ChiRanking::None,
            body_stmts: &[match_stmt],
            origin: ChiOrigin::None,
        });
        builder.set_entry_machine(machine_index);

        let wire_bytes = encode_chi(storage.view()).expect("encode secret_branch");
        let rejected = compile_chi_bytes(&wire_bytes, &environment);
        assert!(
            rejected.is_err(),
            "branching on Secret MUST be refused before publication"
        );
    }
}

#[test]
fn termination_ranking_countdown_accepted_and_unranked_or_nondecreasing_refused() {
    let environment = ReceivingEnvironment::new();

    // Positive twin: ranked countdown via Transition (`remaining > 0 -> self(remaining - 1)`).
    {
        let mut storage = ChiModule::new();
        let mut builder = ChiBuilder::new(&mut storage);
        let u32_type = builder.ty_public_scalar(ChiScalarType::U32);
        let count_param = builder.make_param("remaining", u32_type, ChiBorrowMode::Owned);
        let rank_term = builder.term_param(0, ChiOrigin::None);

        let zero_expr = builder.expr_const_int(
            0,
            ChiScalarType::U32,
            ChiSecrecy::Public,
            ChiOverflowPolicy::Exact,
            ChiOrigin::None,
        );
        let one_expr = builder.expr_const_int(
            1,
            ChiScalarType::U32,
            ChiSecrecy::Public,
            ChiOverflowPolicy::Exact,
            ChiOrigin::None,
        );
        let count_expr_cmp = builder.expr_param(0, ChiOrigin::None);
        let is_zero =
            builder.expr_binary(ChiBinaryOp::Eq, count_expr_cmp, zero_expr, ChiOrigin::None);
        let ret_zero = builder.stmt_return(Some(zero_expr), ChiOrigin::None);
        let count_expr_sub = builder.expr_param(0, ChiOrigin::None);
        let next_count =
            builder.expr_binary(ChiBinaryOp::Sub, count_expr_sub, one_expr, ChiOrigin::None);
        let recurse_stmt = builder.stmt_transition(
            ChiCallTarget::LocalMachine(0),
            &[next_count],
            ChiOrigin::None,
        );

        let done_arm = builder.make_match_arm(
            ChiPattern::BoolLiteral(true),
            &[ret_zero],
            None,
            ChiOrigin::None,
        );
        let step_arm = builder.make_match_arm(
            ChiPattern::BoolLiteral(false),
            &[recurse_stmt],
            None,
            ChiOrigin::None,
        );
        let match_stmt = builder.stmt_local_match(is_zero, &[done_arm, step_arm], ChiOrigin::None);

        let machine_index = builder.add_machine(MachineSpec {
            name: "countdown",
            is_public: true,
            parent_machine: None,
            parameters: &[count_param],
            return_type: u32_type,
            requires: &[],
            ensures: &[],
            reaches: &[],
            crashes: &[],
            ranking: ChiRanking::Term(rank_term),
            body_stmts: &[match_stmt],
            origin: ChiOrigin::None,
        });
        builder.set_entry_machine(machine_index);

        let admitted = admit_external_chi(storage.view(), &environment).expect("admit countdown");
        compile_admitted_chi(&admitted, &environment).unwrap_or_else(|errors| {
            panic!(
                "ranked countdown should pass Stage 06:\n{}",
                format_diagnostics(&errors)
            )
        });
    }

    // Negative twin A: unranked recursive cycle MUST be refused before publication.
    {
        let mut storage = ChiModule::new();
        let mut builder = ChiBuilder::new(&mut storage);
        let u32_type = builder.ty_public_scalar(ChiScalarType::U32);
        let count_param = builder.make_param("remaining", u32_type, ChiBorrowMode::Owned);
        let count_expr = builder.expr_param(0, ChiOrigin::None);
        let recurse_stmt = builder.stmt_transition(
            ChiCallTarget::LocalMachine(0),
            &[count_expr],
            ChiOrigin::None,
        );
        let machine_index = builder.add_machine(MachineSpec {
            name: "unranked_cycle",
            is_public: true,
            parent_machine: None,
            parameters: &[count_param],
            return_type: u32_type,
            requires: &[],
            ensures: &[],
            reaches: &[],
            crashes: &[],
            ranking: ChiRanking::None,
            body_stmts: &[recurse_stmt],
            origin: ChiOrigin::None,
        });
        builder.set_entry_machine(machine_index);

        let wire_bytes = encode_chi(storage.view()).expect("encode unranked_cycle");
        assert!(
            compile_chi_bytes(&wire_bytes, &environment).is_err(),
            "unranked recursive cycle MUST be refused before publication"
        );
    }

    // Negative twin B: ranked cycle whose measure does NOT strictly decrease (`remaining -> remaining`)
    // passes admission and MUST be refused by Stage 06!
    {
        let mut storage = ChiModule::new();
        let mut builder = ChiBuilder::new(&mut storage);
        let u32_type = builder.ty_public_scalar(ChiScalarType::U32);
        let count_param = builder.make_param("remaining", u32_type, ChiBorrowMode::Owned);
        let rank_term = builder.term_param(0, ChiOrigin::None);
        let loop_tag = builder.intern("stuck_branch");
        let loop_origin = ChiOrigin::GeneratorLocation {
            guest_pc: 0x8000_4000,
            op_index: 1,
            tag: loop_tag,
        };
        let count_expr = builder.expr_param(0, loop_origin);
        let recurse_stmt =
            builder.stmt_transition(ChiCallTarget::LocalMachine(0), &[count_expr], loop_origin);
        let machine_index = builder.add_machine(MachineSpec {
            name: "nondecreasing_cycle",
            is_public: true,
            parent_machine: None,
            parameters: &[count_param],
            return_type: u32_type,
            requires: &[],
            ensures: &[],
            reaches: &[],
            crashes: &[],
            ranking: ChiRanking::Term(rank_term),
            body_stmts: &[recurse_stmt],
            origin: loop_origin,
        });
        builder.set_entry_machine(machine_index);

        let admitted = admit_external_chi(storage.view(), &environment)
            .expect("structurally ranked cycle passes admission");
        let diagnostics = compile_admitted_chi(&admitted, &environment)
            .expect_err("Stage 06 MUST refuse non-decreasing ranking transition");
        assert!(!diagnostics.is_empty());
    }
}

#[test]
fn local_nominal_copy_and_linear_records_and_sums_with_payload_match() {
    let environment = ReceivingEnvironment::new();

    // Positive twin: Copy record mutation, Sum with payload binding, and Linear record returned/consumed.
    {
        let mut storage = ChiModule::new();
        let mut builder = ChiBuilder::new(&mut storage);

        let u32_wrap = builder.ty_scalar(
            ChiScalarType::U32,
            ChiSecrecy::Public,
            ChiOverflowPolicy::Wrapping,
        );

        // Copy record: `Point { coord_x: u32, coord_y: u32 }`
        let point_decl = builder.add_local_record(
            "Point",
            ChiMultiplicity::Copy,
            &[("coord_x", u32_wrap), ("coord_y", u32_wrap)],
            ChiOrigin::None,
        );
        let point_type = builder.ty_local_nominal(point_decl);

        // Linear record: `Token { value: u32 }`
        let token_decl = builder.add_local_record(
            "Token",
            ChiMultiplicity::Linear,
            &[("value", u32_wrap)],
            ChiOrigin::None,
        );
        let token_type = builder.ty_local_nominal(token_decl);

        // Copy sum: `Outcome = Empty | Value(u32)`
        let outcome_decl = builder.add_local_sum(
            "Outcome",
            ChiMultiplicity::Copy,
            &[("Empty", None), ("Value", Some(u32_wrap))],
            ChiOrigin::None,
        );
        let outcome_type = builder.ty_local_nominal(outcome_decl);

        let input_param = builder.make_param("seed", u32_wrap, ChiBorrowMode::Owned);

        // Construct mutable Copy Point, mutate `coord_x`, wrap in Sum::Value, match with payload
        // binding, and return a freshly minted Linear Token so the linear value is consumed cleanly.
        let seed_expr = builder.expr_param(0, ChiOrigin::None);
        let ten_expr = builder.expr_const_int(
            10,
            ChiScalarType::U32,
            ChiSecrecy::Public,
            ChiOverflowPolicy::Wrapping,
            ChiOrigin::None,
        );
        let point_init = builder.expr_record_literal(
            point_type,
            &[("coord_x", seed_expr), ("coord_y", ten_expr)],
            ChiOrigin::None,
        );
        let stmt_let_point =
            builder.stmt_let(0, "point", point_type, true, point_init, ChiOrigin::None);

        let point_local_read = builder.expr_local(0, ChiOrigin::None);
        let y_val = builder.expr_field_read(point_local_read, "coord_y", ChiOrigin::None);
        let point_local_write = builder.expr_local(0, ChiOrigin::None);
        let stmt_update_x =
            builder.stmt_assign_field(point_local_write, "coord_x", y_val, ChiOrigin::None);

        let point_local_again = builder.expr_local(0, ChiOrigin::None);
        let x_updated = builder.expr_field_read(point_local_again, "coord_x", ChiOrigin::None);

        let outcome_init =
            builder.expr_sum_literal(outcome_type, "Value", Some(x_updated), ChiOrigin::None);
        let stmt_let_outcome = builder.stmt_let(
            1,
            "outcome",
            outcome_type,
            false,
            outcome_init,
            ChiOrigin::None,
        );

        let empty_name = builder.intern("Empty");
        let value_name = builder.intern("Value");
        let zero_expr = builder.expr_const_int(
            0,
            ChiScalarType::U32,
            ChiSecrecy::Public,
            ChiOverflowPolicy::Wrapping,
            ChiOrigin::None,
        );
        let empty_token =
            builder.expr_record_literal(token_type, &[("value", zero_expr)], ChiOrigin::None);
        let ret_empty_token = builder.stmt_return(Some(empty_token), ChiOrigin::None);
        let arm_empty = builder.make_match_arm(
            ChiPattern::SumCase {
                case_name: empty_name,
                binding_local: None,
            },
            &[ret_empty_token],
            None,
            ChiOrigin::None,
        );

        let payload_local = builder.expr_local(2, ChiOrigin::None);
        let payload_token =
            builder.expr_record_literal(token_type, &[("value", payload_local)], ChiOrigin::None);
        let ret_payload_token = builder.stmt_return(Some(payload_token), ChiOrigin::None);
        let arm_value = builder.make_match_arm(
            ChiPattern::SumCase {
                case_name: value_name,
                binding_local: Some(2),
            },
            &[ret_payload_token],
            None,
            ChiOrigin::None,
        );

        let outcome_scrutinee = builder.expr_local(1, ChiOrigin::None);
        let stmt_match =
            builder.stmt_local_match(outcome_scrutinee, &[arm_empty, arm_value], ChiOrigin::None);

        let machine_index = builder.add_machine(MachineSpec {
            name: "nominal_roundtrip",
            is_public: true,
            parent_machine: None,
            parameters: &[input_param],
            return_type: token_type,
            requires: &[],
            ensures: &[],
            reaches: &[],
            crashes: &[],
            ranking: ChiRanking::None,
            body_stmts: &[stmt_let_point, stmt_update_x, stmt_let_outcome, stmt_match],
            origin: ChiOrigin::None,
        });
        builder.set_entry_machine(machine_index);

        let admitted = admit_external_chi(storage.view(), &environment).expect("admit nominals");
        compile_admitted_chi(&admitted, &environment).unwrap_or_else(|errors| {
            panic!(
                "local nominal record/sum lowering should pass Stage 06:\n{}",
                format_diagnostics(&errors)
            )
        });
    }

    // Negative twin: dropping an unconsumed Linear record MUST be refused by Stage 06!
    {
        let mut storage = ChiModule::new();
        let mut builder = ChiBuilder::new(&mut storage);
        let u32_wrap = builder.ty_scalar(
            ChiScalarType::U32,
            ChiSecrecy::Public,
            ChiOverflowPolicy::Wrapping,
        );
        let token_decl = builder.add_local_record(
            "LinearToken",
            ChiMultiplicity::Linear,
            &[("value", u32_wrap)],
            ChiOrigin::None,
        );
        let token_type = builder.ty_local_nominal(token_decl);
        let val_expr = builder.expr_const_int(
            7,
            ChiScalarType::U32,
            ChiSecrecy::Public,
            ChiOverflowPolicy::Wrapping,
            ChiOrigin::None,
        );
        let token_init =
            builder.expr_record_literal(token_type, &[("value", val_expr)], ChiOrigin::None);
        let stmt_let_token = builder.stmt_let(
            0,
            "leaked_token",
            token_type,
            false,
            token_init,
            ChiOrigin::None,
        );
        let token_local = builder.expr_local(0, ChiOrigin::None);
        let field_val = builder.expr_field_read(token_local, "value", ChiOrigin::None);
        let stmt_ret = builder.stmt_return(Some(field_val), ChiOrigin::None);

        let machine_index = builder.add_machine(MachineSpec {
            name: "leak_linear",
            is_public: true,
            parent_machine: None,
            parameters: &[],
            return_type: u32_wrap,
            requires: &[],
            ensures: &[],
            reaches: &[],
            crashes: &[],
            ranking: ChiRanking::None,
            body_stmts: &[stmt_let_token, stmt_ret],
            origin: ChiOrigin::None,
        });
        builder.set_entry_machine(machine_index);

        let admitted = admit_external_chi(storage.view(), &environment).expect("admit leak_linear");
        let diagnostics = compile_admitted_chi(&admitted, &environment)
            .expect_err("Stage 06 MUST refuse dropping an unconsumed Linear record");
        assert!(
            diagnostics
                .iter()
                .any(|entry| entry.message.contains("linear")),
            "expected linear disposal refusal from Stage 06:\n{}",
            format_diagnostics(&diagnostics)
        );
    }
}

#[test]
fn imported_host_nominal_mutable_guest_state_mutation() {
    let mut environment = ReceivingEnvironment::new();
    let host_u32_wrap = environment.ty_scalar(
        ChiScalarType::U32,
        ChiSecrecy::Public,
        ChiOverflowPolicy::Wrapping,
    );
    let _guest_state_id = environment.register_record(HostRecordSpec {
        package_name: "dolphin",
        module_path: "cpu/state",
        declaration_name: "GuestState",
        type_args: &[],
        multiplicity: ChiMultiplicity::Copy,
        is_visible: true,
        is_stale: false,
        fields: &[
            ("gpr0", host_u32_wrap, true),
            ("gpr1", host_u32_wrap, true),
            ("pc", host_u32_wrap, true),
        ],
    });

    let mut storage = ChiModule::new();
    let mut builder = ChiBuilder::new(&mut storage);
    let unit_type = builder.ty_unit();
    let guest_import =
        builder.add_imported_nominal("dolphin", "cpu/state", "GuestState", &[], ChiOrigin::None);
    let guest_type = builder.ty_imported_nominal(guest_import);
    let guest_mut_ref = builder.ty_mutable_ref(guest_type);

    let state_param = builder.make_param("state", guest_mut_ref, ChiBorrowMode::MutableBorrow);

    // state.gpr0 = state.gpr0 +% state.gpr1; state.pc = state.pc +% 4;
    let state_read_a = builder.expr_param(0, ChiOrigin::None);
    let gpr0 = builder.expr_field_read(state_read_a, "gpr0", ChiOrigin::None);
    let state_read_b = builder.expr_param(0, ChiOrigin::None);
    let gpr1 = builder.expr_field_read(state_read_b, "gpr1", ChiOrigin::None);
    let added = builder.expr_binary(ChiBinaryOp::Add, gpr0, gpr1, ChiOrigin::None);
    let state_write_gpr = builder.expr_param(0, ChiOrigin::None);
    let stmt_set_gpr0 = builder.stmt_assign_field(state_write_gpr, "gpr0", added, ChiOrigin::None);

    let state_read_pc = builder.expr_param(0, ChiOrigin::None);
    let pc_val = builder.expr_field_read(state_read_pc, "pc", ChiOrigin::None);
    let four = builder.expr_const_int(
        4,
        ChiScalarType::U32,
        ChiSecrecy::Public,
        ChiOverflowPolicy::Wrapping,
        ChiOrigin::None,
    );
    let next_pc = builder.expr_binary(ChiBinaryOp::Add, pc_val, four, ChiOrigin::None);
    let state_write_pc = builder.expr_param(0, ChiOrigin::None);
    let stmt_set_pc = builder.stmt_assign_field(state_write_pc, "pc", next_pc, ChiOrigin::None);

    let ret_unit = builder.stmt_return(None, ChiOrigin::None);
    let machine_index = builder.add_machine(MachineSpec {
        name: "step_guest_alu",
        is_public: true,
        parent_machine: None,
        parameters: &[state_param],
        return_type: unit_type,
        requires: &[],
        ensures: &[],
        reaches: &[],
        crashes: &[],
        ranking: ChiRanking::None,
        body_stmts: &[stmt_set_gpr0, stmt_set_pc, ret_unit],
        origin: ChiOrigin::None,
    });
    builder.set_entry_machine(machine_index);

    let admitted = admit_external_chi(storage.view(), &environment).expect("admit GuestState");
    compile_admitted_chi(&admitted, &environment).unwrap_or_else(|errors| {
        panic!(
            "imported GuestState mutation should pass Stage 06:\n{}",
            format_diagnostics(&errors)
        )
    });
}

#[test]
fn nested_machines_fixed_arrays_and_mutable_slice_index_store_twins() {
    let environment = ReceivingEnvironment::new();

    // Positive twin: nested helper + fixed array + guarded mutable slice store.
    {
        let mut storage = ChiModule::new();
        let mut builder = ChiBuilder::new(&mut storage);
        let u8_type = builder.ty_public_scalar(ChiScalarType::U8);
        let usize_type = builder.ty_public_scalar(ChiScalarType::Usize);
        let mut_slice_type = builder.ty_mutable_slice(u8_type);
        let unit_type = builder.ty_unit();

        // Machine 0 (parent): takes `@mutable [u8]`, `index`, checks `index < slice.len`,
        // builds a fixed `[u8; 2]` array and calls nested helper (Machine 1) to write `slice[index]`.
        let slice_param =
            builder.make_param("buffer", mut_slice_type, ChiBorrowMode::MutableBorrow);
        let index_param = builder.make_param("index", usize_type, ChiBorrowMode::Owned);

        let term_buf = builder.term_param(0, ChiOrigin::None);
        let term_len = builder.term_slice_length(term_buf, ChiOrigin::None);
        let term_idx = builder.term_param(1, ChiOrigin::None);
        let req_bounds =
            builder.prop_compare(ChiCompareOp::Lt, term_idx, term_len, ChiOrigin::None);

        let byte_a = builder.expr_const_int(
            0x41,
            ChiScalarType::U8,
            ChiSecrecy::Public,
            ChiOverflowPolicy::Exact,
            ChiOrigin::None,
        );
        let byte_b = builder.expr_const_int(
            0x42,
            ChiScalarType::U8,
            ChiSecrecy::Public,
            ChiOverflowPolicy::Exact,
            ChiOrigin::None,
        );
        let arr_expr = builder.expr_array_literal(u8_type, &[byte_a, byte_b], ChiOrigin::None);
        let arr_type = builder.ty_fixed_array(u8_type, 2);
        let stmt_let_arr =
            builder.stmt_let(0, "fixed_pair", arr_type, false, arr_expr, ChiOrigin::None);
        let arr_local = builder.expr_local(0, ChiOrigin::None);
        let idx_one = builder.expr_const_int(
            1,
            ChiScalarType::Usize,
            ChiSecrecy::Public,
            ChiOverflowPolicy::Exact,
            ChiOrigin::None,
        );
        let loaded_byte = builder.expr_index_load(arr_local, idx_one, ChiOrigin::None);

        let call_buf = builder.expr_param(0, ChiOrigin::None);
        let call_idx = builder.expr_param(1, ChiOrigin::None);
        let call_nested = builder.expr_call(
            ChiCallTarget::NestedMachine(1),
            &[call_buf, call_idx, loaded_byte],
            ChiOrigin::None,
        );
        let stmt_call = builder.stmt_expr(call_nested, ChiOrigin::None);
        let stmt_ret = builder.stmt_return(None, ChiOrigin::None);

        let parent_index = builder.add_machine(MachineSpec {
            name: "write_buffer",
            is_public: true,
            parent_machine: None,
            parameters: &[slice_param, index_param],
            return_type: unit_type,
            requires: &[req_bounds],
            ensures: &[],
            reaches: &[],
            crashes: &[],
            ranking: ChiRanking::None,
            body_stmts: &[stmt_let_arr, stmt_call, stmt_ret],
            origin: ChiOrigin::None,
        });

        // Machine 1 (nested helper inside Machine 0).
        let nested_buf = builder.make_param("buffer", mut_slice_type, ChiBorrowMode::MutableBorrow);
        let nested_idx = builder.make_param("index", usize_type, ChiBorrowMode::Owned);
        let nested_val = builder.make_param("value", u8_type, ChiBorrowMode::Owned);
        let nested_term_buf = builder.term_param(0, ChiOrigin::None);
        let nested_term_len = builder.term_slice_length(nested_term_buf, ChiOrigin::None);
        let nested_term_idx = builder.term_param(1, ChiOrigin::None);
        let nested_req = builder.prop_compare(
            ChiCompareOp::Lt,
            nested_term_idx,
            nested_term_len,
            ChiOrigin::None,
        );

        let expr_buf = builder.expr_param(0, ChiOrigin::None);
        let expr_idx = builder.expr_param(1, ChiOrigin::None);
        let expr_val = builder.expr_param(2, ChiOrigin::None);
        let stmt_store = builder.stmt_index_store(expr_buf, expr_idx, expr_val, ChiOrigin::None);
        let nested_ret = builder.stmt_return(None, ChiOrigin::None);

        let _nested_index = builder.add_machine(MachineSpec {
            name: "store_byte",
            is_public: false,
            parent_machine: Some(parent_index),
            parameters: &[nested_buf, nested_idx, nested_val],
            return_type: unit_type,
            requires: &[nested_req],
            ensures: &[],
            reaches: &[],
            crashes: &[],
            ranking: ChiRanking::None,
            body_stmts: &[stmt_store, nested_ret],
            origin: ChiOrigin::None,
        });
        builder.set_entry_machine(parent_index);

        let admitted = admit_external_chi(storage.view(), &environment).expect("admit nested");
        compile_admitted_chi(&admitted, &environment).unwrap_or_else(|errors| {
            panic!(
                "nested + fixed array + guarded IndexStore should pass Stage 06:\n{}",
                format_diagnostics(&errors)
            )
        });
    }

    // Negative twin: unguarded out-of-bounds IndexStore MUST be refused by Stage 06 with guest origin.
    {
        let mut storage = ChiModule::new();
        let mut builder = ChiBuilder::new(&mut storage);
        let store_tag = builder.intern("stb");
        let store_origin = ChiOrigin::GeneratorLocation {
            guest_pc: 0x8000_5500,
            op_index: 9,
            tag: store_tag,
        };
        let u8_type = builder.ty_public_scalar(ChiScalarType::U8);
        let usize_type = builder.ty_public_scalar(ChiScalarType::Usize);
        let mut_slice_type = builder.ty_mutable_slice(u8_type);
        let unit_type = builder.ty_unit();

        let slice_param =
            builder.make_param("buffer", mut_slice_type, ChiBorrowMode::MutableBorrow);
        let index_param = builder.make_param("index", usize_type, ChiBorrowMode::Owned);
        let value_param = builder.make_param("value", u8_type, ChiBorrowMode::Owned);

        let expr_buf = builder.expr_param(0, store_origin);
        let expr_idx = builder.expr_param(1, store_origin);
        let expr_val = builder.expr_param(2, store_origin);
        let stmt_store = builder.stmt_index_store(expr_buf, expr_idx, expr_val, store_origin);
        let stmt_ret = builder.stmt_return(None, store_origin);

        let machine_index = builder.add_machine(MachineSpec {
            name: "unguarded_store",
            is_public: true,
            parent_machine: None,
            parameters: &[slice_param, index_param, value_param],
            return_type: unit_type,
            requires: &[],
            ensures: &[],
            reaches: &[],
            crashes: &[],
            ranking: ChiRanking::None,
            body_stmts: &[stmt_store, stmt_ret],
            origin: store_origin,
        });
        builder.set_entry_machine(machine_index);

        let admitted =
            admit_external_chi(storage.view(), &environment).expect("admit unguarded store");
        let diagnostics = compile_admitted_chi(&admitted, &environment)
            .expect_err("Stage 06 MUST refuse unguarded IndexStore");
        assert!(
            diagnostics
                .iter()
                .any(|entry| entry.formatted.contains("guest_pc=0x80005500 op#9 (stb)")),
            "expected guest origin in unguarded IndexStore refusal:\n{}",
            format_diagnostics(&diagnostics)
        );
    }
}

#[test]
fn checked_simd_packed_vectors_and_paired_single_mul_add() {
    let environment = ReceivingEnvironment::new();
    let mut storage = ChiModule::new();
    let mut builder = ChiBuilder::new(&mut storage);

    let f32_type = builder.ty_public_scalar(ChiScalarType::F32);
    let f32x4_type = builder.ty_packed_vector(ChiScalarType::F32, 4, ChiSecrecy::Public);
    let ps_type = builder.ty_packed_vector(ChiScalarType::F32, 2, ChiSecrecy::Public);

    let vec_a = builder.make_param("vec_a", f32x4_type, ChiBorrowMode::Owned);
    let vec_b = builder.make_param("vec_b", f32x4_type, ChiBorrowMode::Owned);
    let vec_c = builder.make_param("vec_c", f32x4_type, ChiBorrowMode::Owned);
    let ps_a = builder.make_param("ps_a", ps_type, ChiBorrowMode::Owned);
    let ps_b = builder.make_param("ps_b", ps_type, ChiBorrowMode::Owned);
    let ps_c = builder.make_param("ps_c", ps_type, ChiBorrowMode::Owned);

    let a_expr = builder.expr_param(0, ChiOrigin::None);
    let b_expr = builder.expr_param(1, ChiOrigin::None);
    let c_expr = builder.expr_param(2, ChiOrigin::None);
    let added = builder.expr_simd_op(ChiSimdOp::Add, &[a_expr, b_expr], 0, ChiOrigin::None);
    let mulled = builder.expr_simd_op(ChiSimdOp::Mul, &[added, c_expr], 0, ChiOrigin::None);
    let fma_expr = builder.expr_simd_op(
        ChiSimdOp::Fma,
        &[mulled, b_expr, c_expr],
        0,
        ChiOrigin::None,
    );
    let lane0 = builder.expr_simd_op(ChiSimdOp::ExtractLane, &[fma_expr], 0, ChiOrigin::None);
    let splatted = builder.expr_simd_op(ChiSimdOp::Splat, &[lane0], 4, ChiOrigin::None);
    let inserted = builder.expr_simd_op(
        ChiSimdOp::InsertLane,
        &[splatted, lane0],
        2,
        ChiOrigin::None,
    );
    let extracted_wide =
        builder.expr_simd_op(ChiSimdOp::ExtractLane, &[inserted], 2, ChiOrigin::None);

    let ps_a_expr = builder.expr_param(3, ChiOrigin::None);
    let ps_b_expr = builder.expr_param(4, ChiOrigin::None);
    let ps_c_expr = builder.expr_param(5, ChiOrigin::None);
    let ps_fma = builder.expr_simd_op(
        ChiSimdOp::PairedSingleMulAdd,
        &[ps_a_expr, ps_b_expr, ps_c_expr],
        0,
        ChiOrigin::None,
    );
    let ps_lane1 = builder.expr_simd_op(ChiSimdOp::ExtractLane, &[ps_fma], 1, ChiOrigin::None);
    let combined = builder.expr_binary(ChiBinaryOp::Add, extracted_wide, ps_lane1, ChiOrigin::None);
    let stmt_ret = builder.stmt_return(Some(combined), ChiOrigin::None);

    let machine_index = builder.add_machine(MachineSpec {
        name: "simd_kernel",
        is_public: true,
        parent_machine: None,
        parameters: &[vec_a, vec_b, vec_c, ps_a, ps_b, ps_c],
        return_type: f32_type,
        requires: &[],
        ensures: &[],
        reaches: &[],
        crashes: &[],
        ranking: ChiRanking::None,
        body_stmts: &[stmt_ret],
        origin: ChiOrigin::None,
    });
    builder.set_entry_machine(machine_index);

    let admitted = admit_external_chi(storage.view(), &environment).expect("admit simd_kernel");
    compile_admitted_chi(&admitted, &environment).unwrap_or_else(|errors| {
        panic!(
            "checked SIMD kernel should pass Stage 06:\n{}",
            format_diagnostics(&errors)
        )
    });
}

#[test]
fn crash_trap_declared_accepted_and_undeclared_refused() {
    let environment = ReceivingEnvironment::new();

    // Positive twin: Crash(Trap) with `crashes: &[ChiCrashCause::Trap]`.
    {
        let mut storage = ChiModule::new();
        let mut builder = ChiBuilder::new(&mut storage);
        let unit_type = builder.ty_unit();
        let trap_stmt = builder.stmt_crash(ChiCrashCause::Trap, ChiOrigin::None);
        let machine_index = builder.add_machine(MachineSpec {
            name: "declared_trap",
            is_public: true,
            parent_machine: None,
            parameters: &[],
            return_type: unit_type,
            requires: &[],
            ensures: &[],
            reaches: &[],
            crashes: &[ChiCrashCause::Trap],
            ranking: ChiRanking::None,
            body_stmts: &[trap_stmt],
            origin: ChiOrigin::None,
        });
        builder.set_entry_machine(machine_index);

        let admitted = admit_external_chi(storage.view(), &environment).expect("admit trap");
        compile_admitted_chi(&admitted, &environment).unwrap_or_else(|errors| {
            panic!(
                "declared Crash(Trap) should pass Stage 06:\n{}",
                format_diagnostics(&errors)
            )
        });
    }

    // Negative twin: Crash(Trap) WITHOUT `crashes: &[ChiCrashCause::Trap]` MUST be refused before publication.
    {
        let mut storage = ChiModule::new();
        let mut builder = ChiBuilder::new(&mut storage);
        let unit_type = builder.ty_unit();
        let trap_stmt = builder.stmt_crash(ChiCrashCause::Trap, ChiOrigin::None);
        let machine_index = builder.add_machine(MachineSpec {
            name: "undeclared_trap",
            is_public: true,
            parent_machine: None,
            parameters: &[],
            return_type: unit_type,
            requires: &[],
            ensures: &[],
            reaches: &[],
            crashes: &[],
            ranking: ChiRanking::None,
            body_stmts: &[trap_stmt],
            origin: ChiOrigin::None,
        });
        builder.set_entry_machine(machine_index);

        let wire_bytes = encode_chi(storage.view()).expect("encode undeclared_trap");
        assert!(
            compile_chi_bytes(&wire_bytes, &environment).is_err(),
            "undeclared Crash(Trap) MUST be refused before publication"
        );
    }
}

#[test]
fn mismatched_receiving_environment_fingerprint_refused_fail_closed() {
    let env_admitted = ReceivingEnvironment::new();
    let mut env_different = ReceivingEnvironment::new();
    env_different.admit_service("unrelated_service");
    assert_ne!(env_admitted.fingerprint(), env_different.fingerprint());

    let mut storage = ChiModule::new();
    build_read_byte_module(&mut storage, true);
    let admitted = admit_external_chi(storage.view(), &env_admitted).expect("admit");
    let diagnostics = compile_admitted_chi(&admitted, &env_different)
        .expect_err("mismatched ReceivingEnvironment fingerprint MUST fail closed");
    assert!(
        diagnostics
            .iter()
            .any(|entry| entry.message.contains("fingerprint")),
        "expected fingerprint mismatch message:\n{}",
        format_diagnostics(&diagnostics)
    );
}

#[test]
fn contract_postcondition_and_term_arithmetic_lower_through_stage_06() {
    let environment = ReceivingEnvironment::new();
    let mut storage = ChiModule::new();
    let mut builder = ChiBuilder::new(&mut storage);
    let u32_type = builder.ty_public_scalar(ChiScalarType::U32);
    let input_param = builder.make_param("value", u32_type, ChiBorrowMode::Owned);

    let term_value = builder.term_param(0, ChiOrigin::None);
    let term_limit = builder.term_int(1_000, ChiOrigin::None);
    let req_bounded =
        builder.prop_compare(ChiCompareOp::Le, term_value, term_limit, ChiOrigin::None);

    let term_one = builder.term_int(1, ChiOrigin::None);
    let term_expected =
        builder.term_binary(ChiTermBinaryOp::Add, term_value, term_one, ChiOrigin::None);
    let term_result = builder.term_result(ChiOrigin::None);
    let ens_incremented = builder.prop_compare(
        ChiCompareOp::Eq,
        term_result,
        term_expected,
        ChiOrigin::None,
    );

    let val_expr = builder.expr_param(0, ChiOrigin::None);
    let one_expr = builder.expr_const_int(
        1,
        ChiScalarType::U32,
        ChiSecrecy::Public,
        ChiOverflowPolicy::Exact,
        ChiOrigin::None,
    );
    let sum_expr = builder.expr_binary(ChiBinaryOp::Add, val_expr, one_expr, ChiOrigin::None);
    let ret_stmt = builder.stmt_return(Some(sum_expr), ChiOrigin::None);

    let machine_index = builder.add_machine(MachineSpec {
        name: "increment",
        is_public: true,
        parent_machine: None,
        parameters: &[input_param],
        return_type: u32_type,
        requires: &[req_bounded],
        ensures: &[ens_incremented],
        reaches: &[],
        crashes: &[],
        ranking: ChiRanking::None,
        body_stmts: &[ret_stmt],
        origin: ChiOrigin::None,
    });
    builder.set_entry_machine(machine_index);

    let admitted = admit_external_chi(storage.view(), &environment).expect("admit increment");
    compile_admitted_chi(&admitted, &environment).unwrap_or_else(|errors| {
        panic!(
            "increment with ensures(result == value + 1) should pass Stage 06:\n{}",
            format_diagnostics(&errors)
        )
    });
}

#[test]
fn wrapping_arithmetic_and_mutable_slice_store_lower_directly_without_splits() {
    let environment = ReceivingEnvironment::new();
    let mut storage = ChiModule::new();
    let mut builder = ChiBuilder::new(&mut storage);

    let u64_wrap = builder.ty_scalar(
        ChiScalarType::U64,
        ChiSecrecy::Public,
        ChiOverflowPolicy::Wrapping,
    );
    let u64_exact = builder.ty_scalar(
        ChiScalarType::U64,
        ChiSecrecy::Public,
        ChiOverflowPolicy::Exact,
    );
    let mut_u64_slice = builder.ty_mutable_slice(u64_wrap);

    let regs_param = builder.make_param("regs", mut_u64_slice, ChiBorrowMode::MutableBorrow);
    let idx_param = builder.make_param("idx", u64_exact, ChiBorrowMode::Owned);

    let t_idx = builder.term_param(1, ChiOrigin::None);
    let t_regs = builder.term_param(0, ChiOrigin::None);
    let t_regs_len = builder.term_slice_length(t_regs, ChiOrigin::None);
    let req_idx = builder.prop_compare(ChiCompareOp::Lt, t_idx, t_regs_len, ChiOrigin::None);

    // regs[idx] = (regs[idx] +% 4) ^ (regs[idx] +% 1); return regs[idx];
    let p_regs0 = builder.expr_param(0, ChiOrigin::None);
    let p_idx0 = builder.expr_param(1, ChiOrigin::None);
    let r0 = builder.expr_index_load(p_regs0, p_idx0, ChiOrigin::None);
    let c4 = builder.expr_const_int(
        4,
        ChiScalarType::U64,
        ChiSecrecy::Public,
        ChiOverflowPolicy::Wrapping,
        ChiOrigin::None,
    );
    let sum = builder.expr_binary(ChiBinaryOp::Add, r0, c4, ChiOrigin::None);
    let c1 = builder.expr_const_int(
        1,
        ChiScalarType::U64,
        ChiSecrecy::Public,
        ChiOverflowPolicy::Wrapping,
        ChiOrigin::None,
    );
    let p_regs1 = builder.expr_param(0, ChiOrigin::None);
    let p_idx1 = builder.expr_param(1, ChiOrigin::None);
    let r1 = builder.expr_index_load(p_regs1, p_idx1, ChiOrigin::None);
    let sum2 = builder.expr_binary(ChiBinaryOp::Add, r1, c1, ChiOrigin::None);
    let xored = builder.expr_binary(ChiBinaryOp::BitXor, sum, sum2, ChiOrigin::None);

    let p_regs2 = builder.expr_param(0, ChiOrigin::None);
    let p_idx2 = builder.expr_param(1, ChiOrigin::None);
    let store_stmt = builder.stmt_index_store(p_regs2, p_idx2, xored, ChiOrigin::None);
    let p_regs3 = builder.expr_param(0, ChiOrigin::None);
    let p_idx3 = builder.expr_param(1, ChiOrigin::None);
    let final_read = builder.expr_index_load(p_regs3, p_idx3, ChiOrigin::None);
    let ret_stmt = builder.stmt_return(Some(final_read), ChiOrigin::None);

    let machine_index = builder.add_machine(MachineSpec {
        name: "step_reg",
        is_public: true,
        parent_machine: None,
        parameters: &[regs_param, idx_param],
        return_type: u64_wrap,
        requires: &[req_idx],
        ensures: &[],
        reaches: &[],
        crashes: &[],
        ranking: ChiRanking::None,
        body_stmts: &[store_stmt, ret_stmt],
        origin: ChiOrigin::None,
    });
    builder.set_entry_machine(machine_index);

    let admitted = admit_external_chi(storage.view(), &environment).expect("admit step_reg");
    let lowered = chi_to_psi::lower::external_chi::lower_admitted_chi(&admitted, &environment)
        .expect("lower step_reg");
    let machine = lowered
        .elaboration
        .module
        .machines
        .iter()
        .find(|m| m.id == lowered.entry)
        .expect("entry machine");
    // Straight-line wrapping arithmetic + scalar mutable slice write must stay
    // in a single basic block with zero coercion join blocks and direct
    // ElementViewWrite lowering (no forward_borrow split).
    assert_eq!(
        machine.blocks.len(),
        1,
        "expected 1 basic block without coercion/borrow splits, got {}",
        machine.blocks.len()
    );
    assert!(
        machine.blocks[0].operations.iter().any(|op| matches!(
            op.kind,
            terminal_psi::OperationKind::ElementViewWrite { .. }
        )),
        "expected direct OperationKind::ElementViewWrite in lowered block"
    );

    let compiled = compile_admitted_chi(&admitted, &environment).unwrap_or_else(|errors| {
        panic!(
            "step_reg should pass Stage 06 checking and Stage 07 publication:\n{}",
            format_diagnostics(&errors)
        )
    });
    assert!(
        compiled.psi().published_evidence().is_some(),
        "published Chi artifact should retain in-memory evidence seals"
    );
}

#[test]
fn float_bitcast_arithmetic_and_comparisons_lower_through_stage_06() {
    let environment = ReceivingEnvironment::new();
    let mut storage = ChiModule::new();
    let mut builder = ChiBuilder::new(&mut storage);

    let u32_wrap = builder.ty_scalar(
        ChiScalarType::U32,
        ChiSecrecy::Public,
        ChiOverflowPolicy::Wrapping,
    );
    let u64_wrap = builder.ty_scalar(
        ChiScalarType::U64,
        ChiSecrecy::Public,
        ChiOverflowPolicy::Wrapping,
    );
    let f32_ty = builder.ty_public_scalar(ChiScalarType::F32);
    let f64_ty = builder.ty_public_scalar(ChiScalarType::F64);

    let p_a = builder.make_param("a_bits", u32_wrap, ChiBorrowMode::Owned);
    let p_b = builder.make_param("b_bits", u32_wrap, ChiBorrowMode::Owned);
    let p_c = builder.make_param("c_bits", u64_wrap, ChiBorrowMode::Owned);
    let p_d = builder.make_param("d_bits", u64_wrap, ChiBorrowMode::Owned);

    let pa0 = builder.expr_param(0, ChiOrigin::None);
    let pb0 = builder.expr_param(1, ChiOrigin::None);
    let fa = builder.expr_cast(pa0, f32_ty, ChiOrigin::None);
    let fb = builder.expr_cast(pb0, f32_ty, ChiOrigin::None);
    let fsum = builder.expr_binary(ChiBinaryOp::Add, fa, fb, ChiOrigin::None);
    let fmul = builder.expr_binary(ChiBinaryOp::Mul, fsum, fb, ChiOrigin::None);
    let flt = builder.expr_binary(ChiBinaryOp::Lt, fa, fmul, ChiOrigin::None);
    let out32 = builder.expr_cast(fmul, u32_wrap, ChiOrigin::None);

    let pc0 = builder.expr_param(2, ChiOrigin::None);
    let pd0 = builder.expr_param(3, ChiOrigin::None);
    let da = builder.expr_cast(pc0, f64_ty, ChiOrigin::None);
    let db = builder.expr_cast(pd0, f64_ty, ChiOrigin::None);
    let ddiv = builder.expr_binary(ChiBinaryOp::Div, da, db, ChiOrigin::None);
    let dge = builder.expr_binary(ChiBinaryOp::Ge, ddiv, da, ChiOrigin::None);
    let out64 = builder.expr_cast(ddiv, u64_wrap, ChiOrigin::None);

    let out32_w = builder.expr_cast(out32, u64_wrap, ChiOrigin::None);
    let c1 = builder.expr_const_int(
        1,
        ChiScalarType::U64,
        ChiSecrecy::Public,
        ChiOverflowPolicy::Wrapping,
        ChiOrigin::None,
    );
    let c0 = builder.expr_const_int(
        0,
        ChiScalarType::U64,
        ChiSecrecy::Public,
        ChiOverflowPolicy::Wrapping,
        ChiOrigin::None,
    );
    let sel_lt = builder.expr_select(flt, c1, c0, ChiOrigin::None);
    let sel_ge = builder.expr_select(dge, c1, c0, ChiOrigin::None);
    let bits_xor = builder.expr_binary(ChiBinaryOp::BitXor, out64, out32_w, ChiOrigin::None);
    let cmp_sum = builder.expr_binary(ChiBinaryOp::Add, sel_lt, sel_ge, ChiOrigin::None);
    let mixed = builder.expr_binary(ChiBinaryOp::BitXor, bits_xor, cmp_sum, ChiOrigin::None);
    let ret = builder.stmt_return(Some(mixed), ChiOrigin::None);

    let entry = builder.add_machine(MachineSpec {
        name: "fpu_roundtrip",
        is_public: true,
        parent_machine: None,
        parameters: &[p_a, p_b, p_c, p_d],
        return_type: u64_wrap,
        requires: &[],
        ensures: &[],
        reaches: &[],
        crashes: &[],
        ranking: ChiRanking::None,
        body_stmts: &[ret],
        origin: ChiOrigin::None,
    });
    builder.set_entry_machine(entry);

    let admitted = admit_external_chi(storage.view(), &environment).expect("admit fpu_roundtrip");
    let compiled = compile_admitted_chi(&admitted, &environment).unwrap_or_else(|errors| {
        panic!(
            "fpu_roundtrip should pass Stage 06 checking and Stage 07 publication:\n{}",
            format_diagnostics(&errors)
        )
    });
    assert!(compiled.psi().published_evidence().is_some());
}
