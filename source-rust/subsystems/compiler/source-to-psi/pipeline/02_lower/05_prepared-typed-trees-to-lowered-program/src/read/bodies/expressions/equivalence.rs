//! Structural equivalence (`same_computation`) for read expressions under value captures.

use crate::body::{Expression, ExpressionKind, Selector};

/// Whether two read expressions compute the same thing: equal kinds over
/// equal slots, literal values, operators and callee identities, ignoring
/// only where each came from. Nothing here is text.
pub(in crate::read) fn same_computation(left: &Expression, right: &Expression) -> bool {
    same_under_captures(left, right, None)
}

pub(super) type Capture = arena::Handle<crate::source_state::expression::CompletedValueCapture>;

/// Two reads of a predicate allocate separate names for the value it saves.
/// Only the arms of the corresponding match can equate those bound names.
pub(super) struct CaptureScope<'a> {
    pub(super) pairs: Vec<(Capture, Capture)>,
    pub(super) outer: Option<&'a CaptureScope<'a>>,
}

pub(super) fn same_capture(
    left: Capture,
    right: Capture,
    mut scope: Option<&CaptureScope<'_>>,
) -> bool {
    while let Some(bindings) = scope {
        for &(a, b) in &bindings.pairs {
            if left == a || right == b {
                return left == a && right == b;
            }
        }
        scope = bindings.outer;
    }
    left == right
}

fn same_under_captures(
    left: &Expression,
    right: &Expression,
    scope: Option<&CaptureScope<'_>>,
) -> bool {
    let both = |a: &Expression, b: &Expression| same_under_captures(a, b, scope);
    left.result == right.result
        && match (&left.kind, &right.kind) {
            (ExpressionKind::TheoremApplication { .. } | ExpressionKind::Applied { .. }, _) => false,
            (ExpressionKind::Block { .. }, _) => false,
            (ExpressionKind::Integer(a), ExpressionKind::Integer(b)) => a == b,
            (ExpressionKind::WideInteger(a), ExpressionKind::WideInteger(b)) => a == b,
            (ExpressionKind::Float(a), ExpressionKind::Float(b)) => a == b,
            (
                ExpressionKind::ScalarApplication { application: a },
                ExpressionKind::ScalarApplication { application: b },
            ) => a == b,
            (ExpressionKind::Boolean(a), ExpressionKind::Boolean(b)) => a == b,
            (
                ExpressionKind::MachineValue { contract: a, descriptor: a_selected },
                ExpressionKind::MachineValue { contract: b, descriptor: b_selected },
            ) => a == b && a_selected == b_selected,
            (ExpressionKind::ByteLiteral(a), ExpressionKind::ByteLiteral(b)) => a == b,
            (ExpressionKind::CollectionMeasure { base: a, measure: am }, ExpressionKind::CollectionMeasure { base: b, measure: bm }) => am == bm && both(a, b),
            (ExpressionKind::ByteSequencePredicate { base: a, predicate: ap }, ExpressionKind::ByteSequencePredicate { base: b, predicate: bp }) => ap == bp && both(a, b),
            (ExpressionKind::Slot(a), ExpressionKind::Slot(b)) => a == b,
            (
                ExpressionKind::TestMembership { subject: a, domain: ad, predicate: ap },
                ExpressionKind::TestMembership { subject: b, domain: bd, predicate: bp },
            ) => ad == bd && both(a, b) && both(ap, bp),
            (ExpressionKind::SavedSubject(a), ExpressionKind::SavedSubject(b)) => same_capture(*a, *b, scope),
            (
                ExpressionKind::Strict {
                    operation: a,
                    policy: a_policy,
                    left: a_left,
                    right: a_right,
                },
                ExpressionKind::Strict {
                    operation: b,
                    policy: b_policy,
                    left: b_left,
                    right: b_right,
                },
            ) => a == b && a_policy == b_policy && both(a_left, b_left) && both(a_right, b_right),
            (ExpressionKind::Not(a), ExpressionKind::Not(b))
            | (ExpressionKind::BitwiseNot(a), ExpressionKind::BitwiseNot(b))
            | (ExpressionKind::Requalify(a), ExpressionKind::Requalify(b)) => both(a, b),
            (
                ExpressionKind::ByteWordLoad {
                    base: a,
                    index: ai,
                    bits: ab,
                },
                ExpressionKind::ByteWordLoad {
                    base: b,
                    index: bi,
                    bits: bb,
                },
            ) => ab == bb && both(a, b) && both(ai, bi),
            (
                ExpressionKind::IntegerBitOp {
                    operation: a_op,
                    operand: a,
                },
                ExpressionKind::IntegerBitOp {
                    operation: b_op,
                    operand: b,
                },
            ) => a_op == b_op && both(a, b),
            // The same operand converted to the same carrier.
            (ExpressionKind::Cast(a), ExpressionKind::Cast(b)) => both(a, b),
            (
                ExpressionKind::ShortCircuit {
                    conjunction: a,
                    left: a_left,
                    right: a_right,
                },
                ExpressionKind::ShortCircuit {
                    conjunction: b,
                    left: b_left,
                    right: b_right,
                },
            ) => a == b && both(a_left, b_left) && both(a_right, b_right),
            (
                ExpressionKind::Call {
                    callee: a,
                    required_contract: a_required,
                    arguments: a_arguments,
                    designated: a_designated,
                    ..
                },
                ExpressionKind::Call {
                    callee: b,
                    required_contract: b_required,
                    arguments: b_arguments,
                    designated: b_designated,
                    ..
                },
            ) => {
                // A boundary may observe supplied state or issue a fresh
                // host ticket. Equal syntax is not one observed result.
                matches!(a, crate::body::CallTarget::Machine(_))
                    && a == b
                    && a_required == b_required
                    && a_designated == b_designated
                    && a_arguments.len() == b_arguments.len()
                    && a_arguments.iter().zip(b_arguments).all(|(a, b)| both(a, b))
            }
            (ExpressionKind::Array { elements: a }, ExpressionKind::Array { elements: b }) => {
                a.len() == b.len() && a.iter().zip(b).all(|(a, b)| both(a, b))
            }
            (ExpressionKind::Index { base: a, index: ai, .. }, ExpressionKind::Index { base: b, index: bi, .. }) => both(a, b) && both(ai, bi),
            (ExpressionKind::ByteElement { base: a, index: ai, element: ae, .. }, ExpressionKind::ByteElement { base: b, index: bi, element: be, .. }) => ae == be && both(a, b) && both(ai, bi),
            (ExpressionKind::CollectionView { base: a, access: aa, element: ae, .. }, ExpressionKind::CollectionView { base: b, access: ba, element: be, .. }) => aa == ba && ae == be && both(a, b),
            (ExpressionKind::CollectionFixedArray { base: a, extent: ae }, ExpressionKind::CollectionFixedArray { base: b, extent: be }) => ae == be && both(a, b),
            (ExpressionKind::CollectionSubslice { base: a, start: ast, end: ae, .. }, ExpressionKind::CollectionSubslice { base: b, start: bst, end: be, .. }) => both(a,b) && match (ast,bst) { (Some(a),Some(b)) => both(a,b), (None,None) => true, _ => false } && match (ae,be) { (Some(a),Some(b)) => both(a,b), (None,None) => true, _ => false },
            (
                ExpressionKind::Record { fields: a, .. },
                ExpressionKind::Record { fields: b, .. },
            ) => {
                a.len() == b.len()
                    && a.iter()
                        .zip(b)
                        .all(|((a_field, a), (b_field, b))| a_field == b_field && both(a, b))
            }
            (
                ExpressionKind::Field {
                    base: a,
                    field: a_field,
                },
                ExpressionKind::Field {
                    base: b,
                    field: b_field,
                },
            ) => a_field == b_field && both(a, b),
            (
                ExpressionKind::Case {
                    case: a_case,
                    fields: a,
                    ..
                },
                ExpressionKind::Case {
                    case: b_case,
                    fields: b,
                    ..
                },
            ) => {
                a_case == b_case
                    && a.len() == b.len()
                    && a.iter()
                        .zip(b)
                        .all(|((a_field, a), (b_field, b))| a_field == b_field && both(a, b))
            }
            (
                ExpressionKind::Payload {
                    base: a,
                    case: a_case,
                    field: a_field,
                },
                ExpressionKind::Payload {
                    base: b,
                    case: b_case,
                    field: b_field,
                },
            ) => a_case == b_case && a_field == b_field && both(a, b),
            (
                ExpressionKind::IsCase {
                    subject: a,
                    case: a_case,
                },
                ExpressionKind::IsCase {
                    subject: b,
                    case: b_case,
                },
            ) => a_case == b_case && both(a, b),
            (
                ExpressionKind::Match {
                    subjects: a,
                    arms: a_arms,
                    default: a_default,
                },
                ExpressionKind::Match {
                    subjects: b,
                    arms: b_arms,
                    default: b_default,
                },
            ) => {
                if a.len() != b.len() || !a.iter().zip(b).all(|(a, b)| both(&a.value, &b.value)) {
                    return false;
                }
                let bindings = CaptureScope {
                    pairs: a.iter().zip(b).map(|(a, b)| (a.capture, b.capture)).collect(),
                    outer: scope,
                };
                let both = |a: &Expression, b: &Expression| same_under_captures(a, b, Some(&bindings));
                a_arms.len() == b_arms.len()
                    && a_arms
                        .iter()
                        .zip(b_arms)
                        .all(|((a_case, a), (b_case, b))| {
                            both(a, b)
                                && match (a_case, b_case) {
                                    (Selector::Case(a), Selector::Case(b)) => a.case == b.case
                                        && match (&a.condition, &b.condition) {
                                            (Some(a), Some(b)) => both(a,b),
                                            (None, None) => true,
                                            _ => false,
                                        },
                                    (Selector::Value(a), Selector::Value(b))
                                    | (Selector::Guard(a), Selector::Guard(b)) => both(a, b),
                                    (Selector::Case(_), _)
                                    | (Selector::Value(_), _)
                                    | (Selector::Guard(_), _) => false,
                                }
                        })
                    && match (a_default, b_default) {
                        (Some(a), Some(b)) => both(a, b),
                        (None, None) => true,
                        (Some(_), None) | (None, Some(_)) => false,
                    }
            }
            (
                ExpressionKind::Atomic(_)
                | ExpressionKind::RegisterAccess { .. }
                | ExpressionKind::DescriptorControl(_)
                | ExpressionKind::TestMembership { .. }
                | ExpressionKind::SavedSubject(_)
                | ExpressionKind::Integer(_)
                | ExpressionKind::WideInteger(_)
                | ExpressionKind::Float(_)
                | ExpressionKind::ErasedApplication(_)
                | ExpressionKind::ScalarApplication { .. }
            | ExpressionKind::ByteLiteral(_)
        | ExpressionKind::StorageLocation { .. }
            | ExpressionKind::CollectionMeasure { .. }
            | ExpressionKind::PackedInteger { .. }
            | ExpressionKind::CpuHint { .. }
            | ExpressionKind::ByteSequencePredicate { .. }
                | ExpressionKind::ByteElement { .. }
                | ExpressionKind::ByteWordLoad { .. }
                | ExpressionKind::ByteWordStore { .. }
            | ExpressionKind::CollectionView { .. }
            | ExpressionKind::CollectionFixedArray { .. }
            | ExpressionKind::CollectionSubslice { .. }
                | ExpressionKind::Zero
        | ExpressionKind::CpuSupports(_)
        | ExpressionKind::Boolean(_)
                | ExpressionKind::MachineValue { .. }
                | ExpressionKind::Slot(_)
                | ExpressionKind::Array { .. }
                | ExpressionKind::Index { .. }
                | ExpressionKind::Record { .. }
                | ExpressionKind::Case { .. }
                | ExpressionKind::Payload { .. }
                | ExpressionKind::IsCase { .. }
                | ExpressionKind::Match { .. }
                | ExpressionKind::Field { .. }
                | ExpressionKind::Strict { .. }
                | ExpressionKind::Not(_)
                | ExpressionKind::BitwiseNot(_)
                | ExpressionKind::IntegerBitOp { .. }
                | ExpressionKind::Cast(_)
                | ExpressionKind::Requalify(_)
                | ExpressionKind::Establish { .. }
                | ExpressionKind::RequireValueIndices { .. }
                | ExpressionKind::ShortCircuit { .. }
                | ExpressionKind::Call { .. }
                // Each evaluation forms its own loan and temporary home.
                | ExpressionKind::OwnedTemporary { .. }
                | ExpressionKind::Borrow { .. }
                | ExpressionKind::EstablishAccessReference { .. }
                | ExpressionKind::NativeBorrow { .. }
                | ExpressionKind::EstablishActivationClaim { .. }
                | ExpressionKind::ReleaseActivationClaim { .. }
                | ExpressionKind::NativeCodeLayout { .. }
                | ExpressionKind::MachineAddress { .. }
                | ExpressionKind::Referent(_),
                _,
            ) => false,
        }
}
