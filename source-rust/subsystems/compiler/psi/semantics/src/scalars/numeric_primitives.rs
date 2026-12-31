// Canonical Core declaration paths, `requires`/`ensures`/crash-route contracts, and full boundary validation for numeric (IEEE-754 float and float-integer conversion) primitives.

use numerics::intrinsics::NumericIntrinsic;
use numerics::intrinsics::PrimitiveFloatBinaryOperation;
use semantic_vocabulary::{IeeeFloatComparisonKind, Proposition, ScalarTerm, ScalarType, ValueId};
use std::borrow::Cow;

/// Shared comparison metadata used for both result contracts and predicates;
/// caller has already verified the declaration.
struct Comparison {
    kind: IeeeFloatComparisonKind,
    format: semantic_vocabulary::IeeeFloatFormat,
    reverse_operands: bool, // True for `>` / `>=`, which normalize to `<` / `<=` with swapped operands.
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
    Ok(float_declaration(meaning)?.name.to_owned())
}

/// Derive the catalog row from the admitted scalar operation. A terminal
/// callable identity is an output of this choice, never its input.
pub fn float_declaration(
    meaning: NumericIntrinsic,
) -> Result<language_core::float_operations::FloatDeclaration, &'static str> {
    use language_core::float_operations::{CANONICAL_FLOAT_DECLARATIONS, FloatCarrier};
    use numerics::arithmetic::ArithmeticDomain;
    use numerics::intrinsics::NumericType;
    let carrier = |numeric| match numeric {
        NumericType::F32 => Ok(FloatCarrier::F32),
        NumericType::F64 => Ok(FloatCarrier::F64),
        NumericType::Integer(integer) => match (integer.is_signed(), integer.width()) {
            (true, 8) => Ok(FloatCarrier::I8),
            (true, 16) => Ok(FloatCarrier::I16),
            (true, 32) => Ok(FloatCarrier::I32),
            (true, 64) => Ok(FloatCarrier::I64),
            (false, 8) => Ok(FloatCarrier::U8),
            (false, 16) => Ok(FloatCarrier::U16),
            (false, 32) => Ok(FloatCarrier::U32),
            (false, 64) => Ok(FloatCarrier::U64),
            _ => Err("unsupported float conversion carrier"),
        },
    };
    let (owner, member, conversion_source) = match meaning {
        NumericIntrinsic::FloatBinary { operation, .. } => {
            (FloatCarrier::Float, Some(operation.name()), None)
        }
        NumericIntrinsic::Builtin { format, .. } | NumericIntrinsic::Negation(format) => {
            let owner = match format {
                numeric_literals::FloatFormat::F32 => FloatCarrier::F32,
                numeric_literals::FloatFormat::F64 => FloatCarrier::F64,
            };
            (
                owner,
                Some(
                    meaning
                        .float_operation_name()
                        .ok_or("unknown named float operation")?,
                ),
                None,
            )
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
                && matches!(target, NumericType::Integer(_))) =>
        {
            (carrier(target)?, None, Some(carrier(source)?))
        }
        _ => return Err("numeric primitive is outside the supported catalog"),
    };
    CANONICAL_FLOAT_DECLARATIONS
        .iter()
        .copied()
        .find(|declaration| {
            declaration.owner == owner
                && declaration.conversion_source == conversion_source
                && !member.is_some_and(|name| !(name == declaration.member))
        })
        .ok_or("numeric primitive is outside the authored Core operation roster")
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
    if !module
        .interfaces
        .provider_candidates
        .iter()
        .any(|candidate| {
            candidate.boundary == boundary
                && module.identities.text(candidate.provider_identity) == Some(expected.machine)
        })
    {
        return Err("canonical float operation has no unique proved checked-machine conformance");
    }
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
        .machine_position(candidate.candidate)
        .filter(|&slot| module.machine_has_body(slot))
        .map(|slot| &module.machines[slot])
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
    let declaration = declaration_path(meaning)?;
    declaration_kind_for_path(&declaration)
}

fn declaration_kind_for_path(
    declaration: &str,
) -> Result<semantic_vocabulary::BoundaryRequirementKind, &'static str> {
    use language_core::float_operations::FloatDeclarationForm;
    match language_core::float_operations::declaration_form(declaration) {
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
    ensures_with_path_check(meaning, true)
}

fn ensures_with_path_check(
    meaning: NumericIntrinsic,
    verify_path: bool,
) -> Result<Vec<Proposition>, &'static str> {
    if let Some((target, policy)) = integer_conversion(meaning) {
        use numerics::float_semantics::{FloatSemanticOperation, FloatSemanticValueKind};
        if verify_path {
            declaration_path(meaning)?;
        }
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
    if let Some(predicate) = float_boolean_predicate(meaning) {
        let result = Proposition::Equal(
            ScalarTerm::value(
                ValueId::new(2).expect("fixed scalar result"),
                ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            ),
            ScalarTerm::Boolean(true),
        );
        return Ok(vec![
            Proposition::Implication {
                premise: Box::new(result.clone()),
                conclusion: Box::new(predicate.clone()),
            },
            Proposition::Implication {
                premise: Box::new(predicate),
                conclusion: Box::new(result),
            },
        ]);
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
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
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

fn float_boolean_predicate(meaning: NumericIntrinsic) -> Option<Proposition> {
    use language_core::BuiltinFunction;
    let NumericIntrinsic::Builtin { function, format } = meaning else {
        return None;
    };
    let ieee_format = match format {
        numeric_literals::FloatFormat::F32 => semantic_vocabulary::IeeeFloatFormat::Binary32,
        numeric_literals::FloatFormat::F64 => semantic_vocabulary::IeeeFloatFormat::Binary64,
    };
    let input = ScalarTerm::value(
        ValueId::new(1).expect("fixed scalar formal"),
        ScalarType::IeeeFloat(ieee_format),
    );
    let literal = |f32_val: f32, f64_val: f64| {
        ScalarTerm::IeeeFloatLiteral(match ieee_format {
            semantic_vocabulary::IeeeFloatFormat::Binary32 => {
                semantic_vocabulary::IeeeFloatValue::Binary32(f32_val.to_bits())
            }
            semantic_vocabulary::IeeeFloatFormat::Binary64 => {
                semantic_vocabulary::IeeeFloatValue::Binary64(f64_val.to_bits())
            }
        })
    };
    let cmp = |kind: IeeeFloatComparisonKind, mut left: ScalarTerm, mut right: ScalarTerm| {
        if kind.is_symmetric() && left > right {
            std::mem::swap(&mut left, &mut right);
        }
        Proposition::ScalarIeeeFloatComparison {
            kind,
            format: ieee_format,
            left,
            right,
        }
    };
    let neg_inf = literal(f32::NEG_INFINITY, f64::NEG_INFINITY);
    let pos_inf = literal(f32::INFINITY, f64::INFINITY);
    let neg_min_pos = literal(-f32::MIN_POSITIVE, -f64::MIN_POSITIVE);
    let pos_min_pos = literal(f32::MIN_POSITIVE, f64::MIN_POSITIVE);
    let zero = literal(0.0, 0.0);
    // Conjunction and disjunction members are ordered by `psi-declaration-encoding`'s
    // canonical proposition wire key: `LessThan` (3) < `LessOrEqual` (4),
    // `ScalarTerm::Value` (1) < `ScalarTerm::IeeeFloatLiteral` (37), and
    // little-endian float bits (`0.0` < `pos_min_pos`, `pos_inf` < `neg_inf`).
    match function {
        BuiltinFunction::FloatIsFinite => Some(Proposition::Conjunction(vec![
            cmp(IeeeFloatComparisonKind::LessThan, input.clone(), pos_inf),
            cmp(IeeeFloatComparisonKind::LessThan, neg_inf, input),
        ])),
        BuiltinFunction::FloatIsNan => {
            Some(cmp(IeeeFloatComparisonKind::NotEqual, input.clone(), input))
        }
        BuiltinFunction::FloatIsInfinite => Some(Proposition::Disjunction(vec![
            cmp(IeeeFloatComparisonKind::Equal, input.clone(), pos_inf),
            cmp(IeeeFloatComparisonKind::Equal, input, neg_inf),
        ])),
        BuiltinFunction::FloatIsNormal => Some(Proposition::Disjunction(vec![
            Proposition::Conjunction(vec![
                cmp(IeeeFloatComparisonKind::LessThan, input.clone(), pos_inf),
                cmp(
                    IeeeFloatComparisonKind::LessOrEqual,
                    pos_min_pos,
                    input.clone(),
                ),
            ]),
            Proposition::Conjunction(vec![
                cmp(IeeeFloatComparisonKind::LessThan, neg_inf, input.clone()),
                cmp(IeeeFloatComparisonKind::LessOrEqual, input, neg_min_pos),
            ]),
        ])),
        BuiltinFunction::FloatIsSubnormal => Some(Proposition::Disjunction(vec![
            Proposition::Conjunction(vec![
                cmp(
                    IeeeFloatComparisonKind::LessThan,
                    input.clone(),
                    zero.clone(),
                ),
                cmp(
                    IeeeFloatComparisonKind::LessThan,
                    neg_min_pos,
                    input.clone(),
                ),
            ]),
            Proposition::Conjunction(vec![
                cmp(
                    IeeeFloatComparisonKind::LessThan,
                    input.clone(),
                    pos_min_pos,
                ),
                cmp(IeeeFloatComparisonKind::LessThan, zero, input),
            ]),
        ])),
        _ => None,
    }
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
    crash_routes_with_path_check(meaning, true)
}

fn crash_routes_with_path_check(
    meaning: NumericIntrinsic,
    verify_path: bool,
) -> Result<Vec<terminal_psi::CrashRouteBucket>, &'static str> {
    let Some((target, numerics::arithmetic::ArithmeticDomain::Trapping)) =
        integer_conversion(meaning)
    else {
        return Ok(Vec::new());
    };
    if verify_path {
        declaration_path(meaning)?;
    }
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
    Ok(result_policy_unchecked(meaning))
}

fn result_policy_unchecked(
    meaning: NumericIntrinsic,
) -> Option<numerics::arithmetic::ArithmeticDomain> {
    integer_conversion(meaning).and_then(|(_, policy)| {
        (policy != numerics::arithmetic::ArithmeticDomain::Exact).then_some(policy)
    })
}

/// Checks that `result` matches `meaning`'s scalar type and arithmetic policy
/// domain (verifying the actual domain declaration, not just an ID).
pub fn result_matches(
    module: &terminal_psi::TerminalModule,
    meaning: NumericIntrinsic,
    result: semantic_vocabulary::QualifiedScalarType,
) -> bool {
    let Ok(expected_result) = result_scalar_type(meaning) else {
        return false;
    };
    let Ok(policy) = result_policy(meaning) else {
        return false;
    };
    result_matches_with(module, expected_result, policy, result)
}

fn result_matches_with(
    module: &terminal_psi::TerminalModule,
    expected_result: ScalarType,
    policy: Option<numerics::arithmetic::ArithmeticDomain>,
    result: semantic_vocabulary::QualifiedScalarType,
) -> bool {
    if expected_result != result.scalar_type {
        return false;
    }
    match policy {
        None => result.qualifications == semantic_vocabulary::ScalarQualificationSetId::ZERO,
        Some(policy) => {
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
        NumericResult::Boolean => Ok(ScalarType::BooleanBits(
            semantic_vocabulary::BooleanWidth::BYTE,
        )),
        NumericResult::Primitive(carrier) => {
            ScalarType::from_numeric_type(carrier).ok_or("numeric primitive has no scalar result")
        }
        NumericResult::FloatClass => Err("numeric primitive has a structural result"),
    }
}

fn carrier_name(carrier: numerics::intrinsics::NumericType) -> Cow<'static, str> {
    use numerics::intrinsics::NumericType;
    match carrier {
        NumericType::F32 => Cow::Borrowed("f32"),
        NumericType::F64 => Cow::Borrowed("f64"),
        NumericType::Integer(carrier) => Cow::Owned(carrier.to_string()),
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
    let declaration = if integer_conversion(meaning).is_some() {
        Some(declaration_path(meaning)?)
    } else {
        None
    };
    let expected_ensures = ensures_with_path_check(meaning, false)?;
    let expected_requires = requires(meaning)?;
    let declaration = match declaration {
        Some(declaration) => declaration,
        None => declaration_path(meaning)?,
    };
    let expected_crashes = crash_routes_with_path_check(meaning, false)?;
    let kind = declaration_kind_for_path(&declaration)?;
    let policy = result_policy_unchecked(meaning);
    let signature = meaning
        .signature()
        .ok_or("numeric primitive has no scalar signature")?;
    let expected_operand = ScalarType::from_numeric_type(signature.operand)
        .ok_or("numeric primitive has no scalar operand")?;
    let parameter_name = carrier_name(signature.operand);
    let expected_result = result_scalar_type(meaning)?;
    let result_name: Cow<'static, str> = match expected_result {
        ScalarType::Callable(_) => return Err("numeric primitive has a callable result"),
        ScalarType::UnsizedBoolean => Cow::Borrowed("bool"),
        ScalarType::BooleanBits(width) => Cow::Owned(format!("bool{}", width.bits())),
        ScalarType::IeeeFloat(semantic_vocabulary::IeeeFloatFormat::Binary32) => {
            Cow::Borrowed("f32")
        }
        ScalarType::IeeeFloat(semantic_vocabulary::IeeeFloatFormat::Binary64) => {
            Cow::Borrowed("f64")
        }
        ScalarType::Integer(integer) => {
            Cow::Owned(semantic_vocabulary::fixed_integer_type(integer)?.to_string())
        }
    };
    let [owner, state, semantic, callable, parameter, result] = coordinates(
        &declaration,
        kind,
        &parameter_name,
        signature.operand_count,
        &result_name,
        policy,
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
        matches!(boundary.result, BoundaryMachineResult::Scalar(result) if result_matches_with(module, expected_result, policy, result)),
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
        boundary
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

/// Populates a [`terminal_psi::BoundaryMachineDeclaration`] with the exact
/// canonical Core coordinates, contracts, and `CheckedBoundaryExecution::NumericPrimitive`
/// metadata required by [`validate_boundary`].
pub fn populate_canonical_boundary(
    meaning: NumericIntrinsic,
    boundary: &mut terminal_psi::BoundaryMachineDeclaration,
    identities: &mut terminal_psi::TerminalIdentityTableBuilder,
) -> Result<(), &'static str> {
    let expected_ensures = ensures_with_path_check(meaning, false)?;
    let expected_requires = requires(meaning)?;
    let declaration = declaration_path(meaning)?;
    let expected_crashes = crash_routes_with_path_check(meaning, false)?;
    let kind = declaration_kind_for_path(&declaration)?;
    let policy = result_policy_unchecked(meaning);
    let signature = meaning
        .signature()
        .ok_or("numeric primitive has no scalar signature")?;
    let expected_operand = ScalarType::from_numeric_type(signature.operand)
        .ok_or("numeric primitive has no scalar operand")?;
    let parameter_name = carrier_name(signature.operand);
    let expected_result = result_scalar_type(meaning)?;
    let result_name: Cow<'static, str> = match expected_result {
        ScalarType::Callable(_) => return Err("numeric primitive has a callable result"),
        ScalarType::UnsizedBoolean => Cow::Borrowed("bool"),
        ScalarType::BooleanBits(width) => Cow::Owned(format!("bool{}", width.bits())),
        ScalarType::IeeeFloat(semantic_vocabulary::IeeeFloatFormat::Binary32) => {
            Cow::Borrowed("f32")
        }
        ScalarType::IeeeFloat(semantic_vocabulary::IeeeFloatFormat::Binary64) => {
            Cow::Borrowed("f64")
        }
        ScalarType::Integer(integer) => {
            Cow::Owned(semantic_vocabulary::fixed_integer_type(integer)?.to_string())
        }
    };
    let [owner, state, semantic, callable, parameter, result] = coordinates(
        &declaration,
        kind,
        &parameter_name,
        signature.operand_count,
        &result_name,
        policy,
    )?;
    let owner_id = identities.intern(&owner);
    let state_id = identities.intern(&state);
    let semantic_id = identities.intern(&semantic);
    let callable_id = identities.intern(&callable);
    let parameter_id = identities.intern(&parameter);
    let result_id = identities.intern(&result);

    // Derive a deterministic 32-byte non-zero contract commitment from the callable identity
    // via FNV-1a (4 salted 64-bit chunks) so `validate_boundary` sees matching non-zero digests.
    let mut contract = [0u8; 32];
    let mut hash: u64 = 0xcbf2_9ce4_8422_2325;
    for byte in callable.as_bytes() {
        hash ^= u64::from(*byte);
        hash = hash.wrapping_mul(0x0000_0100_0000_01b3);
    }
    for chunk in 0..4 {
        hash ^= chunk as u64;
        hash = hash.wrapping_mul(0x0000_0100_0000_01b3);
        contract[chunk * 8..(chunk + 1) * 8].copy_from_slice(&hash.to_le_bytes());
    }
    if contract == [0; 32] {
        return Err("numeric primitive lost its callable contract");
    }

    boundary.numeric_intrinsic = Some(meaning);
    boundary.role = terminal_psi::BoundaryDeclarationRole::Callable;
    boundary.kind = kind;
    boundary.completion = semantic_vocabulary::BoundaryCompletion::NormalReturn;
    boundary.unconditional_termination = true;
    boundary.owner = terminal_psi::NominalDeclarationIdentity::new(owner_id);
    boundary.identity = callable_id;
    boundary.attachment = None;
    boundary.owning_service = None;
    boundary.scalar_parameters = vec![expected_operand; signature.operand_count];
    boundary.parameter_order =
        vec![terminal_psi::BoundaryParameterKind::Scalar; signature.operand_count];
    boundary.structural_parameters.clear();
    boundary.result =
        terminal_psi::BoundaryMachineResult::Scalar(semantic_vocabulary::QualifiedScalarType {
            scalar_type: expected_result,
            qualifications: semantic_vocabulary::ScalarQualificationSetId::default(),
            secrecy: semantic_vocabulary::ScalarSecrecy::Public,
        });
    boundary.result_lifetimes = Some(Vec::new());
    boundary.crash_routes = expected_crashes;
    boundary.scalar_requires = expected_requires;
    boundary.membership_requires.clear();
    boundary.scalar_ensures = expected_ensures;
    boundary.membership_ensures.clear();
    boundary.requires.clear();
    boundary.normal_qualifications.clear();
    boundary.scalar_domain_requirements.clear();
    boundary.reference_outputs.clear();
    boundary.program_local_root_introductions.clear();
    boundary.content_guarantees.clear();
    boundary.fixed_service_reach.clear();
    boundary.published_service_ceiling.clear();
    boundary.published_synchronous_entries.clear();
    boundary.declaration = Some(terminal_psi::CheckedBoundaryCallable {
        execution: terminal_psi::CheckedBoundaryExecution::NumericPrimitive,
        source: terminal_psi::CheckedMachineDeclaration {
            crypto_round: None,
            machine: terminal_psi::NominalDeclarationIdentity::new(owner_id),
            state: terminal_psi::NominalDeclarationIdentity::new(state_id),
            semantic_declaration: semantic_id,
            parameter_types: vec![parameter_id; signature.operand_count],
            callable: callable_id,
            result_type: result_id,
            contract,
            published_may_suspend: false,
            published_may_block: false,
            specialization: None,
        },
        service_declaration: contract,
        method_arguments: Vec::new(),
        operational_dependencies: None,
    });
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
        std::path::Path::new("float/float_operations.omg"),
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
            [bare(OwnerForm::Toolchain), atom(Label::Path, policy.name())],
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
    let repeat_joined = |item: &str, count: usize| {
        if count == 0 {
            return String::new();
        }
        let mut output_text = String::with_capacity(item.len() * count + count - 1);
        for index in 0..count {
            if index > 0 {
                output_text.push(',');
            }
            output_text.push_str(item);
        }
        output_text
    };
    let callable = if kind == semantic_vocabulary::BoundaryRequirementKind::Operator {
        let operand = ordinary(format);
        format!(
            "operator::{declaration}({})->{}",
            repeat_joined(&operand, arity),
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
                atom(CoordinateTag::Parameters, &repeat_joined(&parameter, arity)),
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
                language_core::float_operations::canonical_exact_entry(declaration)
                    .ok_or("numeric declaration has no entry member")?
                    .member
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
        let fake_declaration = terminal_psi::NominalDeclarationIdentity::new(ids.intern(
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
                provider_declaration: fake_declaration,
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

    #[test]
    fn unary_float_boolean_predicates_produce_bidirectional_ieee_contracts() {
        use numeric_literals::FloatFormat;
        use numerics::intrinsics::FloatBuiltin;
        for format in [FloatFormat::F32, FloatFormat::F64] {
            for name in [
                "is_finite",
                "is_nan",
                "is_infinite",
                "is_normal",
                "is_subnormal",
            ] {
                let meaning = FloatBuiltin::from_name(name).unwrap().intrinsic(format);
                let clauses = ensures(meaning).unwrap();
                assert_eq!(clauses.len(), 2, "{format:?}::{name}");
                for clause in &clauses {
                    clause.validate().unwrap();
                }
                assert!(matches!(clauses[0], Proposition::Implication { .. }));
                assert!(matches!(clauses[1], Proposition::Implication { .. }));
            }
        }
    }
}
