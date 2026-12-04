//! Canonical numeric declarations keep the same contract before lowering and
//! after loading a Psi artifact. Arithmetic keeps its `FloatMeaning` equation,
//! while IEEE comparisons use a distinct predicate (NaN != NaN, -0 == +0) tied
//! to the Boolean result in both directions.

use numerics::intrinsics::NumericIntrinsic;
use numerics::intrinsics::PrimitiveFloatBinaryOperation;
use semantic_vocabulary::{IeeeFloatComparisonKind, Proposition, ScalarTerm, ScalarType, ValueId};

/// Shared comparison metadata used for both result contracts and predicates;
/// caller has already verified the declaration.
struct Comparison {
    kind: IeeeFloatComparisonKind,
    format: semantic_vocabulary::IeeeFloatFormat,
    reverse_operands: bool,
}

impl Comparison {
    fn from_meaning(meaning: NumericIntrinsic) -> Result<Self, &'static str> {
        use PrimitiveFloatBinaryOperation as Operation;
        let NumericIntrinsic::FloatBinary { operation, format } = meaning else {
            return Err("numeric primitive has no canonical result contract yet");
        };
        let format = match format {
            numeric_literals::FloatFormat::F32 => semantic_vocabulary::IeeeFloatFormat::Binary32,
            numeric_literals::FloatFormat::F64 => semantic_vocabulary::IeeeFloatFormat::Binary64,
        };
        let (kind, reverse_operands) = match operation {
            Operation::Equal => (IeeeFloatComparisonKind::Equal, false),
            Operation::NotEqual => (IeeeFloatComparisonKind::NotEqual, false),
            Operation::Less => (IeeeFloatComparisonKind::LessThan, false),
            Operation::LessOrEqual => (IeeeFloatComparisonKind::LessOrEqual, false),
            Operation::Greater => (IeeeFloatComparisonKind::LessThan, true),
            Operation::GreaterOrEqual => (IeeeFloatComparisonKind::LessOrEqual, true),
            _ => return Err("numeric primitive has no canonical result contract yet"),
        };
        Ok(Self {
            kind,
            format,
            reverse_operands,
        })
    }

    fn predicate(
        self,
        mut left: ScalarTerm,
        mut right: ScalarTerm,
    ) -> Result<Proposition, &'static str> {
        let operand = ScalarType::IeeeFloat(self.format);
        if left.scalar_type() != operand || right.scalar_type() != operand {
            return Err("numeric predicate changes its declared operand format");
        }
        if self.reverse_operands || (self.kind.is_symmetric() && left > right) {
            std::mem::swap(&mut left, &mut right);
        }
        Ok(Proposition::ScalarIeeeFloatComparison {
            kind: self.kind,
            format: self.format,
            left,
            right,
        })
    }
}

/// Builds the IEEE comparison proposition for a verified comparison call
/// (distinct from structural bit equality).
pub fn comparison_predicate(
    meaning: NumericIntrinsic,
    left: ScalarTerm,
    right: ScalarTerm,
) -> Result<Proposition, &'static str> {
    Comparison::from_meaning(meaning)?.predicate(left, right)
}

/// Returns the Core declaration path for a supported numeric intrinsic;
/// callers verify its source and signature separately.
pub fn declaration_path(meaning: NumericIntrinsic) -> Result<String, &'static str> {
    use numerics::arithmetic::ArithmeticDomain;
    let declaration = match meaning {
        NumericIntrinsic::FloatBinary { operation, .. } => {
            Ok(format!("Float::{}", operation.name()))
        }
        NumericIntrinsic::Builtin { format, .. } | NumericIntrinsic::Negation(format) => {
            let name = meaning
                .float_operation_name()
                .ok_or("unknown named float operation")?;
            Ok(format!("{}::{name}", format.name().to_ascii_uppercase()))
        }
        NumericIntrinsic::Conversion {
            source,
            target,
            domain,
        } if (domain == ArithmeticDomain::Exact && (source.is_float() || target.is_float()))
            || (matches!(
                domain,
                ArithmeticDomain::Saturating | ArithmeticDomain::Trapping
            ) && source.is_float()
                && matches!(target, numerics::intrinsics::NumericType::Integer(_))) =>
        {
            Ok(format!(
                "{}::from_{}",
                carrier_name(target).to_ascii_uppercase(),
                carrier_name(source)
            ))
        }
        _ => Err("numeric primitive is outside the supported catalog"),
    }?;
    if !language_core::float_operations::CANONICAL_FLOAT_OPERATIONS.contains(&declaration.as_str())
    {
        return Err("numeric primitive is outside the authored Core operation roster");
    }
    Ok(declaration)
}

/// Verifies and returns the unique checked Omega machine implementing a float
/// boundary on targets that use `CheckedMachine`.
pub fn checked_float_machine_candidate(
    module: &terminal_psi::TerminalModule,
    boundary: semantic_vocabulary::BoundaryMachineId,
    expected: language_core::float_operations::CheckedFloatMachine,
) -> Result<(usize, &terminal_psi::ProviderCandidateConformance), &'static str> {
    use application_identity::type_identity::encoding::{atom, byte_atom, compound};
    use application_identity::type_identity::vocabulary::{Label, NameForm, OwnerForm};

    let digest = expected
        .file
        .core_revision_digest()
        .ok_or("checked float machine file has no canonical core revision digest")?;
    let expected_declaration = compound(
        NameForm::Nominal,
        [
            byte_atom(OwnerForm::ToolchainSource, digest),
            atom(Label::Path, expected.machine),
        ],
    );
    let mut matching = module
        .interfaces
        .provider_candidates
        .iter()
        .enumerate()
        .filter(|(_, candidate)| {
            candidate.boundary == boundary
                && module.identities.text(candidate.provider_identity) == Some(expected.machine)
                && module
                    .identities
                    .text(candidate.provider_declaration.identity())
                    == Some(expected_declaration.as_str())
        });
    let (Some((position, candidate)), None) = (matching.next(), matching.next()) else {
        return Err("canonical float operation has no unique proved checked-machine conformance");
    };
    let body = module
        .machine(candidate.candidate)
        .filter(|body| !body.blocks.is_empty())
        .ok_or("checked float machine candidate has no executable body")?;
    let declared = body
        .declaration
        .as_ref()
        .ok_or("checked float machine candidate lost its checked declaration")?;
    if declared.callable != candidate.candidate_identity
        || module.identities.text(declared.machine.identity())
            != Some(expected_declaration.as_str())
    {
        return Err("checked float machine candidate disagrees with its declared machine identity");
    }
    Ok((position, candidate))
}

/// Returns whether Core declares this intrinsic as a machine (float results)
/// or an operator (integer converters).
pub fn declaration_kind(
    meaning: NumericIntrinsic,
) -> Result<semantic_vocabulary::BoundaryRequirementKind, &'static str> {
    use language_core::float_operations::FloatDeclarationForm;
    let declaration = declaration_path(meaning)?;
    match language_core::float_operations::declaration_form(&declaration) {
        Some(FloatDeclarationForm::Machine) => {
            Ok(semantic_vocabulary::BoundaryRequirementKind::Machine)
        }
        Some(FloatDeclarationForm::Operator) => {
            Ok(semantic_vocabulary::BoundaryRequirementKind::Operator)
        }
        None => Err("numeric primitive has no authored declaration form"),
    }
}

/// Builds the `ensures` clauses for a supported primitive, with inputs as
/// values `1..=N` and the result as `N + 1`.
pub fn ensures(meaning: NumericIntrinsic) -> Result<Vec<Proposition>, &'static str> {
    if let Some((target, policy)) = integer_conversion(meaning) {
        use numerics::float_semantics::{FloatSemanticOperation, FloatSemanticValueKind};
        declaration_path(meaning)?;
        let (formals, result) = scalar_formals(meaning)?;
        let [source] = formals.as_slice() else {
            return Err("integer conversion has a different argument roster");
        };
        let operation = FloatSemanticOperation::from_source_identity(
            "FloatSemantics",
            &match policy {
                numerics::arithmetic::ArithmeticDomain::Exact
                | numerics::arithmetic::ArithmeticDomain::Trapping => format!("to_{target}"),
                numerics::arithmetic::ArithmeticDomain::Saturating => {
                    format!("to_{target}_saturating")
                }
                _ => return Err("integer conversion has no supported result contract"),
            },
            &[FloatSemanticValueKind::Meaning],
            FloatSemanticValueKind::Integer(target),
        )
        .ok_or("integer conversion has no complete catalog row")?;
        let relation = semantic_vocabulary::FloatIntegerConversion::new(
            source.clone(),
            result,
            operation.contract_identity(),
        )
        .map_err(|error| error.description())?;
        return Ok(vec![Proposition::FloatIntegerConversion(Box::new(
            relation,
        ))]);
    }
    use numerics::float_semantics::{
        FloatSemanticOperation,
        FloatSemanticValueKind::{Format, Integer, Meaning},
    };
    use numerics::intrinsics::NumericType;
    let semantic = match meaning {
        NumericIntrinsic::Conversion {
            source,
            target,
            domain: numerics::arithmetic::ArithmeticDomain::Exact,
        } if target.is_float() => {
            let (name, operand) = match source {
                NumericType::Integer(carrier) => ("from_integer", Integer(carrier)),
                NumericType::F32 | NumericType::F64 => ("convert", Meaning),
            };
            FloatSemanticOperation::from_source_identity(
                "FloatSemantics",
                name,
                &[Format, operand],
                Meaning,
            )
        }
        _ => meaning.float_operation_name().and_then(|name| {
            FloatSemanticOperation::for_float_operands(
                name,
                meaning.signature()?.operand_count,
                Meaning,
            )
        }),
    };
    if let Some(operation) = semantic {
        let (formals, result) = scalar_formals(meaning)?;
        let format = result
            .scalar_type()
            .as_ieee_float()
            .ok_or("numeric primitive has no float result")?;
        let clause = semantic_vocabulary::ClauseIdentity::float_result_equation(
            result,
            operation.contract_identity(),
            format,
            formals,
        )?;
        return Ok(vec![Proposition::DeclarationIdentity(clause)]);
    }
    if let Some(clauses) = float_class_ensures(meaning)? {
        return Ok(clauses);
    }
    let comparison = Comparison::from_meaning(meaning)?;
    let input = |raw| {
        ScalarTerm::value(
            ValueId::new(raw).expect("fixed scalar formal"),
            ScalarType::IeeeFloat(comparison.format),
        )
    };
    let left = input(1);
    let right = input(2);
    let predicate = comparison.predicate(left, right)?;
    let result = Proposition::Equal(
        ScalarTerm::value(
            ValueId::new(3).expect("fixed scalar result"),
            ScalarType::Boolean,
        ),
        ScalarTerm::Boolean(true),
    );
    Ok(vec![
        Proposition::Implication {
            premise: Box::new(result.clone()),
            conclusion: Box::new(predicate.clone()),
        },
        Proposition::Implication {
            premise: Box::new(predicate),
            conclusion: Box::new(result),
        },
    ])
}

/// `is_nan`, `is_finite` and `is_infinite` decide a class of their operand.
/// The class is stated through IEEE comparisons, which decide it exactly:
/// only a NaN compares unequal to itself, and only an infinity compares
/// equal to the infinity of its sign. The result is tied to that predicate
/// in both directions, as for a comparison.
fn float_class_ensures(
    meaning: NumericIntrinsic,
) -> Result<Option<Vec<Proposition>>, &'static str> {
    use language_core::BuiltinFunction;
    use semantic_vocabulary::{IeeeFloatFormat, IeeeFloatValue};
    let NumericIntrinsic::Builtin { function, format } = meaning else {
        return Ok(None);
    };
    if !matches!(
        function,
        BuiltinFunction::FloatIsNan
            | BuiltinFunction::FloatIsFinite
            | BuiltinFunction::FloatIsInfinite
    ) {
        return Ok(None);
    }
    let (format, positive, negative) = match format {
        numeric_literals::FloatFormat::F32 => (
            IeeeFloatFormat::Binary32,
            IeeeFloatValue::Binary32(0x7f80_0000),
            IeeeFloatValue::Binary32(0xff80_0000),
        ),
        numeric_literals::FloatFormat::F64 => (
            IeeeFloatFormat::Binary64,
            IeeeFloatValue::Binary64(0x7ff0_0000_0000_0000),
            IeeeFloatValue::Binary64(0xfff0_0000_0000_0000),
        ),
    };
    let (formals, result) = scalar_formals(meaning)?;
    let [value] = formals.as_slice() else {
        return Err("float class predicate has a different argument roster");
    };
    if value.scalar_type() != ScalarType::IeeeFloat(format)
        || result.scalar_type() != ScalarType::Boolean
    {
        return Err("float class predicate changes its declared format");
    }
    let compare = |kind, right: ScalarTerm| {
        Comparison {
            kind,
            format,
            reverse_operands: false,
        }
        .predicate(value.clone(), right)
    };
    let positive = ScalarTerm::IeeeFloatLiteral(positive);
    let negative = ScalarTerm::IeeeFloatLiteral(negative);
    let predicate = match function {
        BuiltinFunction::FloatIsNan => compare(IeeeFloatComparisonKind::NotEqual, value.clone())?,
        BuiltinFunction::FloatIsInfinite => Proposition::Disjunction(vec![
            compare(IeeeFloatComparisonKind::Equal, positive)?,
            compare(IeeeFloatComparisonKind::Equal, negative)?,
        ]),
        _ => Proposition::Conjunction(vec![
            compare(IeeeFloatComparisonKind::Equal, value.clone())?,
            compare(IeeeFloatComparisonKind::NotEqual, positive)?,
            compare(IeeeFloatComparisonKind::NotEqual, negative)?,
        ]),
    };
    let holds = Proposition::Equal(result, ScalarTerm::Boolean(true));
    Ok(Some(vec![
        Proposition::Implication {
            premise: Box::new(holds.clone()),
            conclusion: Box::new(predicate.clone()),
        },
        Proposition::Implication {
            premise: Box::new(predicate),
            conclusion: Box::new(holds),
        },
    ]))
}

fn scalar_formals(
    meaning: NumericIntrinsic,
) -> Result<(Vec<ScalarTerm>, ScalarTerm), &'static str> {
    let signature = meaning
        .signature()
        .ok_or("numeric primitive has no scalar signature")?;
    let operand = ScalarType::from_numeric_type(signature.operand)
        .ok_or("numeric primitive has no scalar operand")?;
    let count = u64::try_from(signature.operand_count)
        .map_err(|_| "numeric primitive has too many scalar formals")?;
    let result = count
        .checked_add(1)
        .and_then(ValueId::new)
        .ok_or("numeric primitive has no normal result coordinate")?;
    Ok((
        (1..=count)
            .map(|raw| {
                ScalarTerm::value(
                    ValueId::new(raw).expect("nonzero formal coordinate"),
                    operand,
                )
            })
            .collect(),
        ScalarTerm::value(result, result_scalar_type(meaning)?),
    ))
}

fn integer_conversion(
    meaning: NumericIntrinsic,
) -> Option<(
    numerics::integer_carrier::FixedInteger,
    numerics::arithmetic::ArithmeticDomain,
)> {
    use numerics::arithmetic::ArithmeticDomain;
    use numerics::intrinsics::NumericType;
    match meaning {
        NumericIntrinsic::Conversion {
            source: NumericType::F32 | NumericType::F64,
            target: NumericType::Integer(target),
            domain:
                policy @ (ArithmeticDomain::Exact
                | ArithmeticDomain::Saturating
                | ArithmeticDomain::Trapping),
        } => Some((target, policy)),
        _ => None,
    }
}

/// Builds finite/range `requires` clauses for exact float-to-integer
/// conversions; exact casts prove a stronger predicate separately.
pub fn requires(meaning: NumericIntrinsic) -> Result<Vec<Proposition>, &'static str> {
    let Some((target, policy)) = integer_conversion(meaning) else {
        return Ok(Vec::new());
    };
    if policy != numerics::arithmetic::ArithmeticDomain::Exact {
        return Ok(Vec::new());
    }
    let (formals, _) = scalar_formals(meaning)?;
    let [source] = formals.as_slice() else {
        return Err("integer conversion needs exactly one argument");
    };
    semantic_vocabulary::float_integer_preconditions(source.clone(), target)
}

/// Builds the guarded `Trap` crash route for trapping float-to-integer
/// conversions (which have no entry precondition).
pub fn crash_routes(
    meaning: NumericIntrinsic,
) -> Result<Vec<terminal_psi::CrashRouteBucket>, &'static str> {
    let Some((target, numerics::arithmetic::ArithmeticDomain::Trapping)) =
        integer_conversion(meaning)
    else {
        return Ok(Vec::new());
    };
    declaration_path(meaning)?;
    let (formals, _) = scalar_formals(meaning)?;
    let [source] = formals.as_slice() else {
        return Err("integer conversion needs exactly one argument");
    };
    let guard = semantic_vocabulary::float_integer_failure_condition(source.clone(), target)?;
    Ok(vec![terminal_psi::CrashRouteBucket {
        cause: semantic_vocabulary::CrashCause::Trap,
        alternatives: vec![terminal_psi::CrashRouteGuard::Predicate(
            terminal_psi::CrashPredicateTerm::new(guard),
        )],
    }])
}

/// Returns the arithmetic policy (`Saturating` or `Trapping`) carried by a
/// float-to-integer conversion's result type, if any.
pub fn result_policy(
    meaning: NumericIntrinsic,
) -> Result<Option<numerics::arithmetic::ArithmeticDomain>, &'static str> {
    declaration_path(meaning)?;
    Ok(integer_conversion(meaning).and_then(|(_, policy)| {
        (policy != numerics::arithmetic::ArithmeticDomain::Exact).then_some(policy)
    }))
}

/// Checks that `result` matches `meaning`'s scalar type and arithmetic policy
/// domain (verifying the actual domain declaration, not just an ID).
pub fn result_matches(
    module: &terminal_psi::TerminalModule,
    meaning: NumericIntrinsic,
    result: semantic_vocabulary::QualifiedScalarType,
) -> bool {
    if result_scalar_type(meaning).ok() != Some(result.scalar_type) {
        return false;
    }
    match result_policy(meaning) {
        Ok(None) => result.qualifications == semantic_vocabulary::ScalarQualificationSetId::ZERO,
        Ok(Some(policy)) => {
            let Some([id]) =
                crate::scalar_qualifications::qualification_domains(module, result.qualifications)
            else {
                return false;
            };
            let Some(domain) = crate::scalar_qualifications::scalar_domain(module, *id) else {
                return false;
            };
            crate::scalar_qualifications::matches_arithmetic_policy(
                module,
                domain,
                result.scalar_type,
                policy,
            )
        }
        Err(_) => false,
    }
}

/// Returns the primitive's scalar result type; rejects intrinsics with
/// structural results.
pub fn result_scalar_type(meaning: NumericIntrinsic) -> Result<ScalarType, &'static str> {
    use numerics::intrinsics::NumericResult;
    let signature = meaning
        .signature()
        .ok_or("numeric primitive has no scalar signature")?;
    match signature.result {
        NumericResult::Boolean => Ok(ScalarType::Boolean),
        NumericResult::Primitive(carrier) => {
            ScalarType::from_numeric_type(carrier).ok_or("numeric primitive has no scalar result")
        }
        NumericResult::FloatClass => Err("numeric primitive has a structural result"),
    }
}

fn carrier_name(carrier: numerics::intrinsics::NumericType) -> String {
    use numerics::intrinsics::NumericType;
    match carrier {
        NumericType::F32 => "f32".to_owned(),
        NumericType::F64 => "f64".to_owned(),
        NumericType::Integer(carrier) => carrier.to_string(),
    }
}

/// Verifies that a numeric primitive boundary matches its Core declaration and
/// full contract; neither a name nor a tag alone allows execution.
pub fn validate_boundary(
    module: &terminal_psi::TerminalModule,
    boundary: &terminal_psi::BoundaryMachineDeclaration,
) -> Result<(), &'static str> {
    use terminal_psi::{BoundaryMachineResult, CheckedBoundaryExecution};
    let checked = boundary
        .declaration
        .as_ref()
        .ok_or("numeric primitive has no checked declaration")?;
    let meaning = boundary
        .numeric_intrinsic
        .ok_or("numeric primitive has no closed meaning")?;
    let expected_ensures = ensures(meaning)?;
    let expected_requires = requires(meaning)?;
    let expected_crashes = crash_routes(meaning)?;
    let declaration = declaration_path(meaning)?;
    let kind = declaration_kind(meaning)?;
    let signature = meaning
        .signature()
        .ok_or("numeric primitive has no scalar signature")?;
    let expected_operand = ScalarType::from_numeric_type(signature.operand)
        .ok_or("numeric primitive has no scalar operand")?;
    let parameter_name = carrier_name(signature.operand);
    let expected_result = result_scalar_type(meaning)?;
    let result_name = match expected_result {
        ScalarType::Callable(_) => return Err("numeric primitive has a callable result"),
        ScalarType::Boolean => "bool".to_owned(),
        ScalarType::IeeeFloat(semantic_vocabulary::IeeeFloatFormat::Binary32) => "f32".to_owned(),
        ScalarType::IeeeFloat(semantic_vocabulary::IeeeFloatFormat::Binary64) => "f64".to_owned(),
        ScalarType::Integer(integer) => {
            semantic_vocabulary::fixed_integer_type(integer)?.to_string()
        }
    };
    let [owner, state, semantic, callable, parameter, result] = coordinates(
        &declaration,
        kind,
        &parameter_name,
        signature.operand_count,
        &result_name,
        result_policy(meaning)?,
    )?;
    let text = |identity| module.identities.text(identity);
    let source = &checked.source;
    macro_rules! require {
        ($condition:expr, $field:literal) => {
            if !$condition {
                return Err(concat!(
                    "numeric primitive differs from its exact Core declaration and full contract: ",
                    $field
                ));
            }
        };
    }
    require!(
        checked.execution == CheckedBoundaryExecution::NumericPrimitive,
        "execution kind"
    );
    require!(boundary.kind == kind, "requirement kind");
    require!(
        boundary.role == terminal_psi::BoundaryDeclarationRole::Callable,
        "callable role"
    );
    require!(
        text(boundary.owner.identity()) == Some(owner.as_str()),
        "exact owner"
    );
    require!(
        text(source.machine.identity()) == Some(owner.as_str()),
        "source machine owner"
    );
    require!(
        text(source.state.identity()) == Some(state.as_str()),
        "source entry state"
    );
    require!(
        text(source.semantic_declaration) == Some(semantic.as_str()),
        "semantic declaration"
    );
    require!(
        text(source.callable) == Some(callable.as_str()),
        "callable identity"
    );
    require!(
        boundary.identity == source.callable,
        "boundary callable coordinate"
    );
    require!(
        source.parameter_types.len() == signature.operand_count
            && source
                .parameter_types
                .iter()
                .all(|&identity| text(identity) == Some(parameter.as_str())),
        "declared parameter types"
    );
    require!(
        text(source.result_type) == Some(result.as_str()),
        "declared result type"
    );
    require!(
        source.contract != [0; 32] && checked.service_declaration == source.contract,
        "complete contract commitment"
    );
    require!(
        !source.published_may_suspend && !source.published_may_block,
        "operational effects"
    );
    require!(
        source.specialization.is_none() && checked.method_arguments.is_empty(),
        "static application"
    );
    require!(
        boundary.scalar_parameters.len() == signature.operand_count
            && boundary
                .scalar_parameters
                .iter()
                .all(|&carrier| carrier == expected_operand),
        "scalar parameter formats"
    );
    require!(
        boundary.parameter_order.len() == signature.operand_count
            && boundary
                .parameter_order
                .iter()
                .all(|kind| *kind == terminal_psi::BoundaryParameterKind::Scalar)
            && boundary.structural_parameters.is_empty(),
        "parameter telescope"
    );
    require!(
        matches!(boundary.result, BoundaryMachineResult::Scalar(result) if result_matches(module, meaning, result)),
        "scalar result format"
    );
    require!(
        boundary.completion == semantic_vocabulary::BoundaryCompletion::NormalReturn
            && boundary.unconditional_termination,
        "completion and termination"
    );
    require!(
        boundary.attachment.is_none() && boundary.owning_service.is_none(),
        "attachment or service owner"
    );
    require!(
        boundary.result_reference_regions.is_empty()
            && boundary
                .result_lifetimes
                .as_ref()
                .is_some_and(|groups| groups.is_empty()),
        "result lifetime declaration"
    );
    require!(
        crash_routes_match(&boundary.crash_routes, &expected_crashes)
            && boundary.scalar_requires == expected_requires
            && boundary.membership_requires.is_empty(),
        "formation and crash clauses"
    );
    require!(
        boundary.scalar_ensures == expected_ensures && boundary.membership_ensures.is_empty(),
        "full canonical result contract"
    );
    require!(
        boundary.requires.is_empty()
            && boundary.normal_qualifications.is_empty()
            && boundary.scalar_domain_requirements.is_empty(),
        "domain obligations"
    );
    require!(
        boundary.reference_outputs.is_empty()
            && boundary.program_local_root_introductions.is_empty()
            && boundary.content_guarantees.is_empty(),
        "reference and content contracts"
    );
    require!(
        boundary.fixed_service_reach.is_empty()
            && boundary.published_service_ceiling.is_empty()
            && boundary.published_synchronous_entries.is_empty(),
        "service and entry ceilings"
    );
    Ok(())
}

/// Compares crash routes semantically (wire loading enforces canonical order),
/// matching causes, guard shapes, and commutative predicates.
fn crash_routes_match(
    actual: &[terminal_psi::CrashRouteBucket],
    expected: &[terminal_psi::CrashRouteBucket],
) -> bool {
    actual.len() == expected.len()
        && actual.iter().zip(expected).all(|(actual, expected)| {
            actual.cause == expected.cause
                && actual.alternatives.len() == expected.alternatives.len()
                && actual.alternatives.iter().zip(&expected.alternatives).all(
                    |(actual, expected)| match (actual, expected) {
                        (
                            terminal_psi::CrashRouteGuard::Truth,
                            terminal_psi::CrashRouteGuard::Truth,
                        ) => true,
                        (
                            terminal_psi::CrashRouteGuard::Predicate(actual),
                            terminal_psi::CrashRouteGuard::Predicate(expected),
                        ) => actual
                            .proposition()
                            .same_commutative_predicate(expected.proposition()),
                        _ => false,
                    },
                )
        })
}

fn coordinates(
    declaration: &str,
    kind: semantic_vocabulary::BoundaryRequirementKind,
    format: &str,
    arity: usize,
    result: &str,
    policy: Option<numerics::arithmetic::ArithmeticDomain>,
) -> Result<[String; 6], &'static str> {
    use application_identity::type_identity::encoding::CoordinateTag;
    use application_identity::type_identity::encoding::atom;
    use application_identity::type_identity::encoding::bare;
    use application_identity::type_identity::encoding::byte_atom;
    use application_identity::type_identity::encoding::compound;
    use application_identity::type_identity::vocabulary::ConstraintForm;
    use application_identity::type_identity::vocabulary::Label;
    use application_identity::type_identity::vocabulary::NameForm;
    use application_identity::type_identity::vocabulary::OwnerForm;
    use application_identity::type_identity::vocabulary::TypeForm;
    use language_core::bundled_files::{BundledFile, core_revision};
    use language_core::sealed_intrinsics::{SealedIntrinsic, SealedIntrinsicCatalog};
    if SealedIntrinsicCatalog::match_declaration(
        std::path::Path::new("float_operations.omg"),
        declaration,
        |file| file == BundledFile::CoreFloatOperations,
    ) != Some(SealedIntrinsic::FloatOperationRequirement)
    {
        return Err("numeric primitive has no exact admitted catalog declaration");
    }
    let digest = &core_revision::FLOAT_OPERATIONS;
    let exact = |path: &str| {
        compound(
            NameForm::Nominal,
            [
                byte_atom(OwnerForm::ToolchainSource, digest),
                atom(Label::Path, path),
            ],
        )
    };
    let ordinary = |name: &str| compound(TypeForm::Named, [atom(Label::Name, name)]);
    let declared =
        |name: &str| ordinary(&compound(NameForm::CompilerType, [atom(Label::Atom, name)]));
    let policy_nominal = |policy: numerics::arithmetic::ArithmeticDomain| {
        compound(
            NameForm::Nominal,
            [
                bare(OwnerForm::Toolchain),
                atom(Label::Path, &format!("numeric_policy::{}", policy.name())),
            ],
        )
    };
    let qualify = |carrier: String, carrier_arg: String| match policy {
        None => carrier,
        Some(policy) => {
            let inner = compound(
                ConstraintForm::DeclaredDomain,
                [atom(Label::Name, &policy_nominal(policy)), carrier_arg],
            );
            compound(
                TypeForm::Constrained,
                [
                    carrier,
                    compound(ConstraintForm::DeclaredDomain, [atom(Label::Name, &inner)]),
                ],
            )
        }
    };
    let dispatch = policy
        .map(|policy| {
            format!(
                "declared:{}",
                compound(
                    ConstraintForm::DeclaredDomain,
                    [atom(Label::Name, &policy_nominal(policy)), ordinary(result)],
                )
            )
        })
        .unwrap_or_default();
    let parameter = compound(
        CoordinateTag::Parameter,
        [
            atom(CoordinateTag::Mutable, "no"),
            atom(CoordinateTag::Const, "no"),
            ordinary(format),
        ],
    );
    let callable = if kind == semantic_vocabulary::BoundaryRequirementKind::Operator {
        format!(
            "operator::{declaration}({})->{}",
            vec![ordinary(format); arity].join(","),
            qualify(ordinary(result), ordinary(result))
        )
    } else {
        compound(
            CoordinateTag::NamedCallable,
            [
                atom(
                    CoordinateTag::Path,
                    &compound(
                        NameForm::Nominal,
                        [bare(OwnerForm::Toolchain), atom(Label::Path, declaration)],
                    ),
                ),
                atom(CoordinateTag::Parameters, &vec![parameter; arity].join(",")),
                atom(CoordinateTag::ResultDispatch, &dispatch),
            ],
        )
    };
    Ok([
        exact(declaration),
        if kind == semantic_vocabulary::BoundaryRequirementKind::Operator {
            exact(declaration)
        } else {
            exact(&format!(
                "{declaration}::{}",
                declaration
                    .rsplit("::")
                    .next()
                    .ok_or("numeric declaration has no entry member")?
            ))
        },
        if kind == semantic_vocabulary::BoundaryRequirementKind::Machine {
            format!(
                "toolchain::{}",
                application_identity::type_identity::encoding::callable_declaration_path(
                    declaration,
                    &callable
                )
            )
        } else {
            format!("toolchain::{declaration}")
        },
        callable,
        declared(format),
        qualify(declared(result), declared(result)),
    ])
}

#[cfg(test)]
mod tests {
    use super::*;
    use numerics::float_semantics::{
        FloatSemanticOperation,
        FloatSemanticValueKind::{Format, Meaning},
    };
    use numerics::intrinsics::{FloatBuiltin, FloatFormat};
    use semantic_vocabulary::{ClauseIdentity, IeeeFloatFormat};

    #[test]
    fn ternary_float_contracts_bind_each_argument_and_the_selected_rounding() {
        for (format, carrier) in [
            (FloatFormat::F32, IeeeFloatFormat::Binary32),
            (FloatFormat::F64, IeeeFloatFormat::Binary64),
        ] {
            let value =
                |id| ScalarTerm::value(ValueId::new(id).unwrap(), ScalarType::IeeeFloat(carrier));
            for name in ["multiply_then_add", "fused_multiply_add"] {
                let meaning = FloatBuiltin::from_name(name).unwrap().intrinsic(format);
                let operation = FloatSemanticOperation::from_source_identity(
                    "FloatSemantics",
                    name,
                    &[Format, Meaning, Meaning, Meaning],
                    Meaning,
                )
                .unwrap();
                let equation = ClauseIdentity::float_result_equation(
                    value(4),
                    operation.contract_identity(),
                    carrier,
                    [value(1), value(2), value(3)],
                )
                .unwrap();
                equation.validate().unwrap();
                assert_eq!(
                    ensures(meaning).unwrap(),
                    [Proposition::DeclarationIdentity(equation)]
                );
                assert_eq!(
                    declaration_path(meaning).unwrap(),
                    format!("{}::{name}", format.name().to_ascii_uppercase())
                );
            }
        }
    }

    #[test]
    fn float_class_contracts_tie_the_result_to_ieee_comparisons_both_ways() {
        use language_core::BuiltinFunction;
        use semantic_vocabulary::IeeeFloatValue;
        for (format, carrier, positive, negative) in [
            (
                FloatFormat::F32,
                IeeeFloatFormat::Binary32,
                IeeeFloatValue::Binary32(0x7f80_0000),
                IeeeFloatValue::Binary32(0xff80_0000),
            ),
            (
                FloatFormat::F64,
                IeeeFloatFormat::Binary64,
                IeeeFloatValue::Binary64(0x7ff0_0000_0000_0000),
                IeeeFloatValue::Binary64(0xfff0_0000_0000_0000),
            ),
        ] {
            let value = ScalarTerm::value(ValueId::new(1).unwrap(), ScalarType::IeeeFloat(carrier));
            let result = ScalarTerm::value(ValueId::new(2).unwrap(), ScalarType::Boolean);
            let compare = |kind, right| {
                Comparison {
                    kind,
                    format: carrier,
                    reverse_operands: false,
                }
                .predicate(value.clone(), right)
                .unwrap()
            };
            let infinity = ScalarTerm::IeeeFloatLiteral(positive);
            let negative_infinity = ScalarTerm::IeeeFloatLiteral(negative);
            for (function, predicate) in [
                (
                    BuiltinFunction::FloatIsNan,
                    compare(IeeeFloatComparisonKind::NotEqual, value.clone()),
                ),
                (
                    BuiltinFunction::FloatIsInfinite,
                    Proposition::Disjunction(vec![
                        compare(IeeeFloatComparisonKind::Equal, infinity.clone()),
                        compare(IeeeFloatComparisonKind::Equal, negative_infinity.clone()),
                    ]),
                ),
                (
                    BuiltinFunction::FloatIsFinite,
                    Proposition::Conjunction(vec![
                        compare(IeeeFloatComparisonKind::Equal, value.clone()),
                        compare(IeeeFloatComparisonKind::NotEqual, infinity.clone()),
                        compare(IeeeFloatComparisonKind::NotEqual, negative_infinity.clone()),
                    ]),
                ),
            ] {
                let holds = Proposition::Equal(result.clone(), ScalarTerm::Boolean(true));
                assert_eq!(
                    ensures(NumericIntrinsic::Builtin { function, format }).unwrap(),
                    [
                        Proposition::Implication {
                            premise: Box::new(holds.clone()),
                            conclusion: Box::new(predicate.clone()),
                        },
                        Proposition::Implication {
                            premise: Box::new(predicate),
                            conclusion: Box::new(holds),
                        },
                    ]
                );
            }
        }
    }

    #[test]
    fn checked_float_machine_candidate_rejects_missing_and_non_core_declarations() {
        use language_core::bundled_files::BundledFile;
        use language_core::float_operations::CheckedFloatMachine;

        let expected = CheckedFloatMachine {
            file: BundledFile::CoreFloatOperations,
            machine: "FloatSoftware::multiply_then_add_f32",
        };
        let boundary = semantic_vocabulary::BoundaryMachineId::new(1).unwrap();
        let mut module = terminal_psi::TerminalModule::declarations();
        assert!(checked_float_machine_candidate(&module, boundary, expected).is_err());

        // A user machine with the same display path must fail verification
        // because its nominal owner digest does not match Core.
        let mut ids = std::mem::take(&mut module.identities).into_builder();
        let fake_decl = terminal_psi::NominalDeclarationIdentity::new(ids.intern(
            "nominal(package-owner(0000000000000000000000000000000000000000000000000000000000000000),path(FloatSoftware::multiply_then_add_f32))",
        ));
        let provider_id = ids.intern(expected.machine);
        let callable_id = ids.intern("fake-callable");
        module.identities = ids.build();
        module
            .interfaces
            .provider_candidates
            .push(terminal_psi::ProviderCandidateConformance {
                boundary,
                requirement_identity: callable_id,
                source_requirement_identity: callable_id,
                declaration_application: terminal_psi::TerminalIdentityIndex::ABSENT,
                receiving_application: terminal_psi::TerminalIdentityIndex::ABSENT,
                receiving_region_arguments: Vec::new(),
                provider_identity: provider_id,
                provider_declaration: fake_decl,
                candidate_identity: callable_id,
                source_candidate_identity: callable_id,
                source_candidate_package_identity: None,
                candidate: semantic_vocabulary::MachineId::new(1).unwrap(),
                signature: terminal_psi::ProviderSignature {
                    parameters: Vec::new(),
                },
                refinement: terminal_psi::ProviderRefinement {
                    positional_parameters: Vec::new(),
                    required_domains: Vec::new(),
                    realized_service_ceiling: Vec::new(),
                },
            });
        assert!(checked_float_machine_candidate(&module, boundary, expected).is_err());
    }
}
