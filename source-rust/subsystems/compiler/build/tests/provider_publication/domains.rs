//! Public domain review uses the exact applications established by the source checker.
use super::*;
use review_evidence::record::{
    PackagePolicyDomainShape, PackageReviewContractFact, PackageReviewDomainEstablishmentRoute,
    PackageReviewDomainRequirements,
};

fn review_domains(
    source: &str,
) -> Result<Vec<PackagePolicyDomainShape>, project_build::build_evaluation_result::CompileFailure> {
    let project = platform_custody::temporary_directory::TemporaryDirectory::create(
        "public-domain-alias-review",
        false,
    )
    .unwrap();
    let build = project.path().join("build.omg");
    std::fs::write(
        &build,
        r#"machine build(builder: @mutable BuildPlan) {
        builder.product = BuildProduct::Package { name: "tickets" };
    }"#,
    )
    .unwrap();
    std::fs::write(project.path().join("main.omg"), source).unwrap();
    try_reviewed_policy(&build, TargetProfile::LinuxX64)
        .map(|checked| checked.policy.public_api.domains)
}

#[test]
fn public_domain_review_expands_aliases_to_applied_domains_with_independent_issuers() {
    let domains = review_domains(r#"
        use {omega}/language/core/memory/access.omg as access;
        use {omega}/language/core/memory/layout.omg as layout;
        use {omega}/language/core/types/reflect.omg as reflect;
        public data Ticket [copy] { number: u64; }
        public domain<T> T::Marked;
        public domain u8::MarkedByte = u8::Marked;
        public domain Ticket::Issued access |layout|::IssuedBy<|reflect|::callable(issue)>;
        public data IssuedTicket = Ticket in Ticket::Issued;
        public domain IssuedTicket::Flag;
        public domain IssuedTicket::MarkedIssued = Ticket::Marked;
        public domain Ticket::Reexported = IssuedTicket::MarkedIssued;
        public domain Ticket::Issued::Copy;
        public domain Ticket::Issued::Active requires self.number > 0;
        public domain Ticket::Stamped access StampAccess;
        StampAccess satisfies |layout|::AccessPolicy {
            machine plan(schema: |reflect|::TypeSchema) -> |layout|::AccessPlan
            reaches none {
                |access|::new_plan(@schema, |layout|::Issuance::Only { routes: [|reflect|::callable(stamp)] })
            }
        }
        public domain Ticket::ID = Ticket::Issued::Active & Ticket::Marked;
        public domain Ticket::Paid = Ticket::Stamped & Ticket::Marked;
        public domain Ticket::Ready = Ticket::Paid & Ticket::ID & Ticket::Marked;
        public domain Ticket::AlsoReady = Ticket::Issued & Ticket::Issued::Active & Ticket::Marked & Ticket::Stamped;
        machine issue() -> Ticket in Ticket::Issued { (Ticket { number: 17 }) as +Ticket::Issued }
        machine stamp() -> Ticket in Ticket::Stamped { (Ticket { number: 23 }) as +Ticket::Stamped }
    "#).unwrap();
    let named = |name: &str| {
        domains
            .iter()
            .find(|domain| {
                domain
                    .identity
                    .path
                    .contains(&format!("path(main.omg::{name})"))
            })
            .unwrap()
    };
    let expansion = |name| {
        let PackageReviewDomainRequirements::Alias(atoms) = &named(name).requirements else {
            panic!("expected an applied alias expansion for {name}")
        };
        atoms.as_slice()
    };
    let ready = expansion("Ticket::Ready");
    assert_eq!(ready, expansion("Ticket::AlsoReady"));
    assert_eq!(ready.len(), 4);
    let atom = |name| {
        ready
            .iter()
            .find(|atom| atom.declaration == named(name).identity)
            .unwrap()
    };
    for (domain, issuer) in [
        ("Ticket::Issued", "main.omg::issue"),
        ("Ticket::Stamped", "main.omg::stamp"),
    ] {
        assert!(
            matches!(atom(domain).issuance.as_deref(), Some([PackageReviewDomainEstablishmentRoute::ExactMachine { machine_identity }]) if machine_identity.path == issuer)
        );
    }
    assert_eq!(atom("Ticket::Issued::Active").issuance, None);
    let parent = atom("Ticket::Issued");
    assert!(
        matches!(&named("Ticket::Issued::Active").requirements, PackageReviewDomainRequirements::Inherited(atoms) if atoms.as_slice() == std::slice::from_ref(parent))
    );
    assert!(matches!(
        named("Ticket::Issued::Active").predicate_facts.as_slice(),
        [PackageReviewContractFact::Expression(_)]
    ));
    let bodyless = named("Ticket::Issued::Copy");
    assert!(
        matches!(&bodyless.requirements, PackageReviewDomainRequirements::Inherited(atoms) if atoms.as_slice() == std::slice::from_ref(parent))
    );
    assert!(bodyless.predicate_facts.is_empty());
    assert_eq!(
        named("IssuedTicket::Flag").requirements,
        bodyless.requirements
    );
    let qualified = expansion("IssuedTicket::MarkedIssued");
    assert_eq!(qualified, expansion("Ticket::Reexported"));
    assert_eq!(qualified.len(), 2);
    assert!(qualified.contains(parent));
    let [byte] = expansion("u8::MarkedByte") else {
        panic!("expected the applied Marked family");
    };
    let on_ticket = atom("Marked");
    assert_eq!(byte.declaration, on_ticket.declaration);
    assert_eq!(byte.arguments.len(), 1);
    assert_eq!(on_ticket.arguments.len(), 1);
    assert_ne!(byte.arguments, on_ticket.arguments);
    assert_eq!(on_ticket.issuance, None);
}

#[test]
fn public_domain_review_and_source_agree_on_nested_alias_carrier_qualifications() {
    const DEFINITIONS: &str = r#"
        use {omega}/language/core/memory/layout.omg as layout;
        use {omega}/language/core/types/reflect.omg as reflect;
        public data Ticket [copy] { number: u64; }
        public domain Ticket::Issued access |layout|::IssuedBy<|reflect|::callable(issue)>;
        public data IssuedTicket = Ticket in Ticket::Issued;
        public domain Ticket::Marked;
        public domain IssuedTicket::MarkedIssued = Ticket::Marked;
        public domain Ticket::Outer = IssuedTicket::MarkedIssued;
        machine issue() -> Ticket in Ticket::Issued { (Ticket { number: 17 }) as +Ticket::Issued }
    "#;
    let review = |machine: &str| review_domains(&format!("{DEFINITIONS}\n{machine}"));
    review(
        "public machine retain(value: Ticket in Ticket::Issued & Ticket::Marked) -> Ticket in Ticket::Outer { value }
         public machine unpack(value: Ticket in Ticket::Outer) -> Ticket in Ticket::Issued & Ticket::Marked { value }",
    )
    .unwrap();
    let failure = review(
        "public machine transfer(value: Ticket in Ticket::Marked) -> Ticket in Ticket::Outer { value }",
    )
    .unwrap_err();
    let messages = failure.into_diagnostics();
    assert!(
        messages
            .iter()
            .any(|diagnostic| diagnostic.message.contains("Ticket::Issued")
                && diagnostic.message.contains("Ticket::Marked")),
        "{messages:?}"
    );
}

#[test]
fn public_domain_review_retains_boundary_issuance_through_a_progress_profile_alias() {
    let domains = review_domains(
        r#"
        use {omega}/language/core/memory/layout.omg as layout;
        use {omega}/language/core/types/reflect.omg as reflect;
        public data Token [copy] { identity: u64; }
        public domain Token::Fair satisfies ProgressProfile access |layout|::IssuedBy<|reflect|::callable(Grants::grant)>;
        public domain Token::Available = Token::Fair;
        public boundary trait Grants {
            machine grant(value: u64) -> Token reaches none ensures result in Token::Fair;
        }
    "#,
    )
    .unwrap();
    let profile = domains
        .iter()
        .find(|domain| {
            domain.classification == Some(language_core::DomainClassification::ProgressProfile)
        })
        .unwrap();
    let alias = domains
        .iter()
        .find_map(|domain| match &domain.requirements {
            PackageReviewDomainRequirements::Alias(atoms) => Some(atoms),
            _ => None,
        })
        .unwrap();
    let [atom] = alias.as_slice() else {
        panic!("expected the progress profile as the alias's sole constituent")
    };
    assert_eq!(atom.declaration, profile.identity);
    assert_eq!(atom.issuance, profile.issuance);
    assert!(
        matches!(atom.issuance.as_deref(), Some([PackageReviewDomainEstablishmentRoute::BoundaryRequirement { trait_identity, requirement_identity }])
        if trait_identity.path.ends_with("::Grants") && requirement_identity.path.contains("::Grants::grant"))
    );
}

#[test]
fn public_domain_review_refuses_a_refinement_of_a_private_domain() {
    let failure = review_domains(
        "domain u32::Private; public domain u32::Private::Small requires self < 100;",
    )
    .unwrap_err();
    assert!(
        failure
            .into_diagnostics()
            .iter()
            .any(|diagnostic| diagnostic.message.contains("private domain")
                && diagnostic.message.contains("u32::Private"))
    );
}

#[test]
fn public_domain_review_keeps_fixed_integer_operators() {
    use review_evidence::record::{
        PackageReviewArithmeticDomain, PackageReviewCastForm,
        PackageReviewContractBinaryOperator::{
            BitwiseAnd, BitwiseOr, BitwiseXor, LessOrEqual, ShiftLeft, ShiftRight,
        },
        PackageReviewContractExpression as Expression, PackageReviewContractFact,
        PackageReviewContractOperatorMeaning::Builtin,
    };
    let domains = review_domains(
        "public domain u32::Bits requires
            (self & 1) <= 1; (self | 1) <= 1; (self ^ 1) <= 1;
            (self << 0) <= 1; (self >> 0x1u32) <= 1;",
    )
    .unwrap();
    let [bits] = domains.as_slice() else {
        panic!("expected Bits");
    };
    let mut operators = Vec::new();
    for fact in &bits.predicate_facts {
        let PackageReviewContractFact::Expression(Expression::Binary {
            meaning: Builtin,
            operator: LessOrEqual,
            left,
            right,
        }) = fact
        else {
            panic!("expected an upper bound");
        };
        assert_eq!(**right, Expression::Integer("1".into()));
        let Expression::Binary {
            meaning: Builtin,
            operator,
            left,
            right,
        } = left.as_ref()
        else {
            panic!("expected a fixed integer operation");
        };
        assert_eq!(**left, Expression::DomainSubject);
        operators.push((*operator, right.as_ref().clone()));
    }
    operators.sort();
    let mut expected = [
        (BitwiseAnd, Expression::Integer("1".into())),
        (BitwiseOr, Expression::Integer("1".into())),
        (BitwiseXor, Expression::Integer("1".into())),
        (ShiftLeft, Expression::Integer("0".into())),
        (
            ShiftRight,
            Expression::Cast {
                value: Box::new(Expression::Integer("1".into())),
                target: bits.target_type.clone(),
                arithmetic_domain: PackageReviewArithmeticDomain::Exact,
                semantic_domain: None,
                semantic_domain_arguments: Vec::new(),
                form: PackageReviewCastForm::Value,
            },
        ),
    ];
    expected.sort();
    assert_eq!(operators, expected);
}

#[test]
fn public_domain_review_keeps_complements_in_a_predicate() {
    use review_evidence::record::{
        PackageReviewContractBinaryOperator::{Equal, NotEqual},
        PackageReviewContractExpression as Expression, PackageReviewContractFact,
        PackageReviewContractOperatorMeaning::Builtin,
        PackageReviewContractUnaryOperator::{BitwiseNot, LogicalNot},
    };
    let domains = review_domains("public domain u8::Ones requires !(~self != 0) == true;").unwrap();
    let [domain] = domains.as_slice() else {
        panic!("expected Ones");
    };
    let complemented = Expression::Unary {
        operator: BitwiseNot,
        operand: Box::new(Expression::DomainSubject),
    };
    let nonzero = Expression::Binary {
        operator: NotEqual,
        meaning: Builtin,
        left: Box::new(complemented),
        right: Box::new(Expression::Integer("0".into())),
    };
    let is_zero = Expression::Unary {
        operator: LogicalNot,
        operand: Box::new(nonzero),
    };
    assert_eq!(
        domain.predicate_facts,
        [PackageReviewContractFact::Expression(Expression::Binary {
            operator: Equal,
            meaning: Builtin,
            left: Box::new(is_zero),
            right: Box::new(Expression::Boolean(true)),
        })]
    );
}

#[test]
fn public_domain_review_distinguishes_same_file_declarations_by_array_extent() {
    let domains =
        review_domains("public domain [u8; 8]::Ascii; public domain [u8; 16]::Ascii;").unwrap();
    let [first, second] = domains.as_slice() else {
        panic!("expected both Ascii declarations");
    };
    assert_ne!(first.identity, second.identity);
    assert_ne!(first.target_type, second.target_type);
}

#[test]
fn public_domain_review_keeps_the_element_and_placement_binders_in_order() {
    let domains = review_domains(
        "public domain<Value, Policy> Value::At<Policy>;
         public domain<Element, Location> Element::AlsoAt<Location>;",
    )
    .unwrap();
    assert_eq!(domains.len(), 2);
    for domain in &domains {
        assert_eq!(domain.type_parameters.len(), 2);
        let [placement] = domain.index_arguments.as_slice() else {
            panic!("expected one placement index in {}", domain.identity.path);
        };
        assert_ne!(placement, &domain.target_type);
    }
    assert_eq!(domains[0].target_type, domains[1].target_type);
    assert_eq!(domains[0].index_arguments, domains[1].index_arguments);
}

#[test]
fn placed_view_call_custody_publishes_checked_access_plan_layout_and_executes_accessors() {
    use psi_target_layouts::{LayoutTargetFacts, admit_target_layouts, terminal_target_context};
    use review_evidence::record::{
        PackagePolicyBaseline, PackageReviewDomainAccessExposure, PackageReviewDomainExternalRead,
        PackageReviewDomainFieldObservation, PackageReviewDomainObservationDemand,
    };
    use terminal_interpreter::{
        TerminalExecutionResult, TerminalExecutionStatus, TerminalInstantiation, TerminalProgram,
        TerminalRuntimeSupplyRequest,
    };
    use terminal_work::WorkMeter;

    let fixture_main = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../tests/fixtures/layouts/pass/placed_view_call_custody/main.omg");
    let source = std::fs::read_to_string(&fixture_main).expect("read placed_view_call_custody");
    let project = platform_custody::temporary_directory::TemporaryDirectory::create(
        "placed-view-call-custody-review",
        false,
    )
    .unwrap();
    let build = project.path().join("build.omg");
    let entry_source = format!(
        "{source}\n\nmachine entry() crashes? Trap {{\n    transition ram_original_backing() == 4109u64\n        && ram_borrow() == 41u32\n        && ram_indexed() == 4101u64\n        && ram_capture_only() == 41u32\n        && ram_capture_helper() == 4101u64\n        && ram_capture_return() == 4101u64\n    {{\n        true -> done(),\n        _ -> wrong()\n    }}\n    machine done() {{}}\n    machine wrong() crashes Trap {{ crash Trap; }}\n}}\n"
    );
    std::fs::write(project.path().join("main.omg"), entry_source).unwrap();
    std::fs::write(
        &build,
        r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "placed_view_call_custody" };
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::entry);
}"#,
    )
    .unwrap();

    let checked = try_reviewed_policy(&build, TargetProfile::LinuxX64).unwrap();
    let policy = &checked.policy;

    // 1. The published policy round-trips canonically.
    let bytes = policy.canonical_bytes().unwrap();
    let recovered = PackagePolicyBaseline::recover_canonical(&bytes, Default::default()).unwrap();
    assert_eq!(recovered, *policy);

    // 2. Registers::Placed publishes its evaluated access plan and field observations.
    let placed = policy
        .public_api
        .domains
        .iter()
        .find(|domain| domain.identity.path.contains("Registers::Placed"))
        .expect("Registers::Placed in public domains");
    assert_eq!(placed.issuance, None);
    let access_plan = placed
        .access_plan
        .as_ref()
        .expect("Registers::Placed retains its evaluated access plan");
    assert!(
        access_plan.policy.path.contains("RegisterAccess"),
        "unexpected policy identity: {:?}",
        access_plan.policy
    );
    assert!(access_plan.readers.is_empty());
    assert!(access_plan.writers.is_empty());
    assert_eq!(
        access_plan.observations,
        vec![
            PackageReviewDomainFieldObservation {
                case_name: None,
                field_name: "status".into(),
                demand: Some(PackageReviewDomainObservationDemand::External {
                    read: PackageReviewDomainExternalRead::Read,
                    write: false,
                    exposure: PackageReviewDomainAccessExposure::Exported,
                }),
            },
            PackageReviewDomainFieldObservation {
                case_name: None,
                field_name: "transmit".into(),
                demand: Some(PackageReviewDomainObservationDemand::External {
                    read: PackageReviewDomainExternalRead::None,
                    write: true,
                    exposure: PackageReviewDomainAccessExposure::Exported,
                }),
            },
        ]
    );

    // 3. The selected layout conformance and RegisterStorage type alias are published.
    let aliases = policy
        .public_api
        .type_aliases
        .as_ref()
        .expect("public type aliases");
    let storage_alias = aliases
        .iter()
        .find(|alias| alias.identity.path.contains("RegisterStorage"))
        .expect("RegisterStorage type alias");
    assert!(
        storage_alias.expansion.canonical.contains("RegisterLayout"),
        "expected selected layout in RegisterStorage alias: {}",
        storage_alias.expansion.canonical
    );
    assert!(
        policy
            .public_api
            .conformances
            .iter()
            .any(|conf| conf.identity.path.contains("RegisterLayout"))
    );
    assert!(
        policy
            .public_api
            .conformances
            .iter()
            .any(|conf| conf.identity.path.contains("RegisterAccess"))
    );

    // 4. Exercise the original placed_view_call_custody read and write accessors on Psi:
    // ram_original_backing writes transmit=9 and reads status=41, returning 41*100 + 9 = 4109.
    let target = TargetProfile::LinuxX64;
    let (stage, inputs) = run_project_build(&build, &[target]);
    let product = stage
        .settle_dependency(inputs.clone())
        .unwrap()
        .open_product(inputs)
        .unwrap();
    let stage = product.product_stage(&[target]).unwrap();
    let produced = source_compiler::compile_for_target(stage.source(), target.target_name(), None)
        .unwrap()
        .into_parts()
        .0;
    let received = CanonicalTerminalArtifact::from_bytes(&produced.to_bytes()).unwrap();
    let trust = HostProducerTrust::accept("placed view call custody test");
    let authorized = authorize_terminal_artifact(Arc::new(received), Some(&trust)).unwrap();
    let linux_machines = terminal_target_context(authorized.artifact().view(), "linux_x86_64");
    let linux_layouts = admit_target_layouts(
        authorized.artifact().view(),
        &linux_machines,
        &LayoutTargetFacts {
            profile: "linux_x86_64".into(),
            pointer_size: 8,
            pointer_alignment: 8,
            case_tag_size: 4,
            case_tag_alignment: 4,
            little_endian: true,
        },
    )
    .unwrap();
    let program = TerminalProgram::admit(&authorized);
    let installation = program
        .admit_runtime_supplies(TerminalRuntimeSupplyRequest {
            native_code_layouts: None,
            x86_flags: None,
            memory_ordering: None,
            entry: None,
            installation: None,
            host_imports: &[],
            external_completions: &[],
            target_machines: Some(&linux_machines),
            target_layouts: Some(&linux_layouts),
        })
        .unwrap();
    let mut instance = program
        .instantiate(TerminalInstantiation {
            installation: Some(&installation),
            ..Default::default()
        })
        .unwrap();
    let outcome = instance.invoke(&mut WorkMeter::unbounded()).unwrap();
    assert_eq!(
        outcome,
        TerminalExecutionStatus::Complete(TerminalExecutionResult::Unit)
    );
    instance.close().unwrap();
}

#[test]
fn public_domain_review_publishes_access_plan_aliases_and_rejects_denied_write() {
    use review_evidence::record::{
        PackageReviewDomainAccessExposure, PackageReviewDomainFieldObservation,
        PackageReviewDomainObservationDemand, PackageReviewDomainRequirements,
    };

    let review_placed = |write_allowed: bool| {
        let project = platform_custody::temporary_directory::TemporaryDirectory::create(
            "public-domain-access-plan-review",
            false,
        )
        .unwrap();
        let build = project.path().join("build.omg");
        std::fs::write(
            &build,
            r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "placed_alias_review" };
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
}"#,
        )
        .unwrap();
        std::fs::write(
            project.path().join("main.omg"),
            format!(
                r#"
                use {{omega}}/language/core/memory/access.omg;
                use {{omega}}/language/core/memory/layout.omg;
                use {{omega}}/language/core/types/reflect.omg;

                public data Value {{ number: u64; hidden: u64; }}
                public domain Value::Placed access ValueAccess;
                public domain Value::AliasedPlaced = Value::Placed;
                public data ValueStorage = |layout|::LayoutStorage<Value, ValueLayout>;

                public ValueLayout satisfies |layout|::FixedLayout<Value> {{
                    machine plan(schema: |layout|::Schema, target: |layout|::LayoutTarget) -> |layout|::LayoutPlan
                    reaches none {{
                        mutable entries: [|layout|::FieldEntry; 64];
                        entries[0] = |layout|::FieldEntry {{ key: schema.fields[0].key, representation: |layout|::FieldPlan::At {{ offset: 0 }} }};
                        entries[1] = |layout|::FieldEntry {{ key: schema.fields[1].key, representation: |layout|::FieldPlan::At {{ offset: 8 }} }};
                        |layout|::LayoutPlan {{ entries: entries, entry_count: 2, size_fixed: 16, size_is_dynamic: false, align: 8 }}
                    }}
                }}

                public ValueAccess satisfies |layout|::AccessPolicy {{
                    machine plan(schema: |reflect|::TypeSchema) -> |layout|::AccessPlan
                    reaches none {{
                        mutable plan: |layout|::AccessPlan = |access|::new_plan(@schema, |layout|::Issuance::Unrestricted);
                        |access|::observe(@mutable plan, |reflect|::field(Value::number),
                            |layout|::FieldAccess::Stable {{ read: true, take: false, write: {write_allowed}, swap: false, exposure: |layout|::Exposure::Exported }});
                        |access|::observe(@mutable plan, |reflect|::field(Value::hidden),
                            |layout|::FieldAccess::Inaccessible);
                        plan
                    }}
                }}

                machine update(first: @mutable ValueStorage in Value::Placed, second: @mutable ValueStorage in Value::Placed) -> u64 {{
                    let observed: u64 = |layout|::read::<|layout|::Accessor<u64>, u64>(@second.number);
                    |layout|::write::<|layout|::Accessor<u64>, u64>(@mutable first.number, 29u64);
                    observed
                }}

                machine reordered(left: @mutable ValueStorage in Value::Placed, right: @mutable ValueStorage in Value::Placed) -> u64 {{
                    update(right, left)
                }}

                machine main() crashes? Trap {{
                    mutable left: Value = Value {{ number: 10, hidden: 1 }};
                    mutable right: Value = Value {{ number: 20, hidden: 2 }};
                    let left_view: @mutable ValueStorage in Value::Placed = |access|::view_mut::<Value, ValueStorage in Value::Placed>(@mutable left);
                    let right_view: @mutable ValueStorage in Value::Placed = |access|::view_mut::<Value, ValueStorage in Value::Placed>(@mutable right);
                    let observed: u64 = reordered(left_view, right_view);
                    transition observed == 10u64 && left.number == 10u64 && right.number == 29u64 {{
                        true -> done(),
                        _ -> wrong()
                    }}
                    machine done() {{}}
                    machine wrong() crashes Trap {{ crash Trap; }}
                }}
                "#
            ),
        )
        .unwrap();
        try_reviewed_policy(&build, TargetProfile::LinuxX64)
            .map(|checked| checked.policy.public_api.domains)
    };

    // Positive twin: publishes field observations on Value::Placed and through Value::AliasedPlaced.
    let domains = review_placed(true).unwrap();
    let placed = domains
        .iter()
        .find(|domain| domain.identity.path.contains("Value::Placed"))
        .expect("Value::Placed");
    let expected_observations = vec![
        PackageReviewDomainFieldObservation {
            case_name: None,
            field_name: "hidden".into(),
            demand: None,
        },
        PackageReviewDomainFieldObservation {
            case_name: None,
            field_name: "number".into(),
            demand: Some(PackageReviewDomainObservationDemand::Stable {
                read: true,
                take: false,
                write: true,
                swap: false,
                exposure: PackageReviewDomainAccessExposure::Exported,
            }),
        },
    ];
    let plan = placed
        .access_plan
        .as_ref()
        .expect("Value::Placed access_plan");
    assert_eq!(plan.observations, expected_observations);

    let aliased = domains
        .iter()
        .find(|domain| domain.identity.path.contains("Value::AliasedPlaced"))
        .expect("Value::AliasedPlaced");
    assert_eq!(aliased.access_plan, None);
    let PackageReviewDomainRequirements::Alias(atoms) = &aliased.requirements else {
        panic!("expected Value::AliasedPlaced to be an alias");
    };
    assert_eq!(atoms.len(), 1);
    assert_eq!(atoms[0].declaration, placed.identity);
    assert_eq!(atoms[0].access_plan.as_ref(), Some(plan));

    // Negative twin: removing write permission refuses the write accessor.
    let failure = review_placed(false).unwrap_err();
    let messages = failure.into_diagnostics();
    assert!(
        messages.iter().any(|diagnostic| diagnostic
            .message
            .contains("is not writable under its access policy")),
        "{messages:?}"
    );
}

#[test]
fn boundary_requirement_retains_projected_byte_domain_on_elided_lifetime_sum() {
    let project = platform_custody::temporary_directory::TemporaryDirectory::create(
        "boundary-projected-byte-domain",
        false,
    )
    .unwrap();
    let build = project.path().join("build.omg");
    std::fs::write(
        &build,
        r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "boundary_projected_byte_domain" };
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
    Build::select_provider::<|app|::ValuePlan, |app|::PlanImpl>(builder, linux_x86_64);
}"#,
    )
    .unwrap();
    std::fs::write(
        project.path().join("main.omg"),
        r#"
public domain [u8]::Utf8
requires
    true;
public data Rejection<'reason> {
    reason: @'reason [u8] in Utf8;
}
public data PlanResult<'reason> {
    case Accepted(value: u64);
    case Rejected(reason: Rejection<'reason>);
}
boundary trait ValuePlan {
    machine plan() -> PlanResult reaches none;
}
PlanImpl satisfies ValuePlan {
    machine plan() -> PlanResult {
        PlanResult::Accepted { value: 42 }
    }
}
machine main() reaches ValuePlan {
    let _result: PlanResult = ValuePlan::plan();
}
"#,
    )
    .unwrap();
    let result = try_reviewed_policy(&build, TargetProfile::LinuxX64);
    if let Err(failure) = result {
        panic!(
            "expected package review to succeed: {:?}",
            failure.into_diagnostics()
        );
    }
}

#[test]
fn package_review_retains_ordinary_parent_trait_and_inherited_child_provider() {
    let project = platform_custody::temporary_directory::TemporaryDirectory::create(
        "ordinary-parent-and-inherited-child",
        false,
    )
    .unwrap();
    let build = project.path().join("build.omg");
    std::fs::write(
        &build,
        r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "ordinary_parent_and_inherited_child" };
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
    Build::select_provider::<|app|::LocalEntry, |app|::LocalMap>(builder, linux_x86_64);
    Build::select_provider::<|app|::ChildHelper, |app|::HelperMap>(builder, linux_x86_64);
}"#,
    )
    .unwrap();
    std::fs::write(
        project.path().join("main.omg"),
        r#"
public trait ParentEntry { machine value() -> u64 reaches none; }
public boundary trait LocalEntry: ParentEntry {}
LocalMap satisfies LocalEntry { machine value() -> u64 { 42 } }
boundary trait ParentHelper { machine help() -> u64 reaches none; }
boundary trait ChildHelper: ParentHelper {}
HelperMap satisfies ChildHelper { machine help() -> u64 { 42 } }
machine main() reaches LocalEntry, ParentHelper {
    let _a: u64 = LocalMap::value();
    let _b: u64 = ParentHelper::help();
}
"#,
    )
    .unwrap();
    let result = try_reviewed_policy(&build, TargetProfile::LinuxX64);
    if let Err(failure) = result {
        panic!(
            "expected package review to succeed: {:?}",
            failure.into_diagnostics()
        );
    }
}
