//! Public domain review uses the exact applications established by the source checker.
use super::*;
use review_evidence::record::{
    PackagePolicyDomainShape, PackageReviewContractFact, PackageReviewDomainEstablishmentRoute,
    PackageReviewDomainRequirements,
};

fn review_domains(
    source: &str,
) -> Result<Vec<PackagePolicyDomainShape>, build_evaluation_result::CompileFailure> {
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
        use {omega}/language/core/access/access.omg as access;
        use {omega}/language/core/layout.omg as layout;
        use {omega}/language/core/reflect/reflect.omg as reflect;
        public data Ticket [copy] { number: u64; }
        public domain<T> T::Marked;
        public domain u8::MarkedByte = u8::Marked;
        public domain Ticket::Issued established by issue;
        public data IssuedTicket = Ticket in Ticket::Issued;
        public domain IssuedTicket::Flag;
        public domain IssuedTicket::MarkedIssued = Ticket::Marked;
        public domain Ticket::Reexported = IssuedTicket::MarkedIssued;
        public domain Ticket::Issued::Copy;
        public domain Ticket::Issued::Active requires self.number > 0;
        public domain Ticket::Stamped access StampAccess;
        StampAccess satisfies |layout|::AccessPolicy {
            machine plan(schema: |reflect|::TypeSchema) -> |layout|::AccessPlan
            reaches none crashes none terminates {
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
        public data Ticket [copy] { number: u64; }
        public domain Ticket::Issued established by issue;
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
    let domains = review_domains(r#"
        public data Token [copy] { identity: u64; }
        public domain Token::Fair satisfies ProgressProfile established by Grants::grant;
        public domain Token::Available = Token::Fair;
        public boundary trait Grants {
            machine grant(value: u64) -> Token reaches none ensures result in Token::Fair crashes none;
        }
    "#).unwrap();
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
