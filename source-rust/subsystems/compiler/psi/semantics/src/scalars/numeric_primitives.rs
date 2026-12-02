//! Canonical numeric declarations retain the same semantic contract before
//! realization and after artifact receiving. Arithmetic retains its complete
//! FloatMeaning equation. IEEE comparison is a different predicate,
//! distinct from structural value equality: NaNs never equal themselves and
//! signed zeros compare equal. Both directions tie the Boolean result to it.

use numerics::intrinsics::NumericIntrinsic;
use numerics::intrinsics::PrimitiveFloatBinaryOperation;
use semantic_vocabulary::{IeeeFloatComparisonKind, Proposition, ScalarTerm, ScalarType, ValueId};

/// One semantic relation serves a comparison's full result contract and its
/// use as a source predicate. Selection has already authenticated the exact
/// declaration; this description neither resolves a spelling nor grants execution.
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

/// The truth of an authenticated Boolean comparison call, with exact actuals.
/// IEEE comparison remains distinct from structural equality of stored bits.
pub fn comparison_predicate(
    meaning: NumericIntrinsic,
    left: ScalarTerm,
    right: ScalarTerm,
) -> Result<Proposition, &'static str> {
    Comparison::from_meaning(meaning)?.predicate(left, right)
}

/// The exact Core declaration for each supported semantic operation. Consumers
/// authenticate its sealed source and full signature separately from this name.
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

/// Authenticate the unique proved checked Omega machine candidate that realizes
/// a canonical float boundary on a target declaring `CheckedMachine`.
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

/// Core retains float-result requirements as machines and integer-result
/// converters as operators. The artifact checker reconstructs that source form.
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

/// The full normal-result contract of the supported closed primitive. Inputs
/// occupy consecutive values starting at 1; the normal result follows them,
/// just as an ordinary scalar callable does. Unsupported operations refuse.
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

/// Keep the converter's complete finite/toward-zero range requirement. Exact
/// carrier casts prove a separate, stronger predicate before this call.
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

/// Keep the selected converter's complete guarded failure route. Its result
/// graph describes normal completion; Trapping has no input precondition and
/// may instead leave through this exact entry guard.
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

/// The static result policy belongs to the selected declaration, separately
/// from the converter's executable saturation or trapping semantics.
pub fn result_policy(
    meaning: NumericIntrinsic,
) -> Result<Option<numerics::arithmetic::ArithmeticDomain>, &'static str> {
    declaration_path(meaning)?;
    Ok(integer_conversion(meaning).and_then(|(_, policy)| {
        (policy != numerics::arithmetic::ArithmeticDomain::Exact).then_some(policy)
    }))
}

/// Match the complete canonical scalar result. Qualification IDs alone carry
/// no policy authority: resolve the one actual domain and check its carrier,
/// built-in identity and unrestricted policy metadata.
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

/// The selected primitive's actual scalar result, including its permanent
/// float format. Catalog rows with structural results stay outside this path.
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

/// Rejoin a retained numeric primitive to its exact catalog declaration and
/// complete public contract. Neither a name nor a numeric tag grants execution.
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

/// Wire ingress owns canonical ordering. Compare the complete guarded
/// contract semantically here, preserving causes, route shape and every leaf.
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

        // A user-declared machine with the same display path must never pass
        // authentication because its nominal owner digest does not match core.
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
