// Defines erased proof-only terms (`ProofTerm`, `ProofTermField`,
// `MathematicalArgument`, `ProofFormalScope`) and their stack-safe `Drop`,
// `Clone`, `Eq`, `Ord`, `Hash`, `validate`, and `visit_value_ids` methods.

use crate::proposition::{PropositionError, ScalarTerm};
use std::sync::Arc;

const INLINE_DEPTH: u8 = 32;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub enum ProofFormalScope {
    Invocation,
    Block,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub enum MathematicalArgument {
    Formal {
        position: u32,
    },
    Scalar {
        type_identity: Arc<str>,
        term: ScalarTerm,
    },
}

#[derive(Debug, record_storage::Record)]
pub enum ProofTerm {
    Mathematical {
        type_identity: Arc<str>,
        proof_evidence: Vec<u8>,
    },
    MathematicalApplication {
        type_identity: Arc<str>,
        proof_evidence: Vec<u8>,
        arguments: Vec<MathematicalArgument>,
        formal_scope: ProofFormalScope,
    },
    Array {
        type_identity: Arc<str>,
        elements: Vec<ProofTerm>,
    },
    Construction {
        type_identity: Arc<str>,
        case_identity: Option<Arc<str>>,
        fields: Vec<ProofTermField>,
    },
    Formal {
        position: u32,
    },
    InvocationFormal {
        position: u32,
    },
    Scalar(ScalarTerm),
    Projection {
        type_identity: Arc<str>,
        formal_position: u32,
        fields: Vec<Arc<str>>,
    },
}

impl ProofTerm {
    #[inline]
    const fn has_nested_terms(&self) -> bool {
        match self {
            Self::Array { elements, .. } => !elements.is_empty(),
            Self::Construction { fields, .. } => !fields.is_empty(),
            Self::Mathematical { .. }
            | Self::MathematicalApplication { .. }
            | Self::Formal { .. }
            | Self::InvocationFormal { .. }
            | Self::Scalar(_)
            | Self::Projection { .. } => false,
        }
    }

    #[cold]
    fn visit_value_ids_iterative(&self, visit: &mut impl FnMut(crate::ValueId) -> bool) -> bool {
        let mut pending = vec![self];
        while let Some(term) = pending.pop() {
            match term {
                Self::Scalar(term) => {
                    if !term.visit_value_ids(&mut *visit) {
                        return false;
                    }
                }
                Self::Construction { fields, .. } => {
                    pending.extend(fields.iter().rev().map(|field| &field.term))
                }
                Self::Array { elements, .. } => pending.extend(elements.iter().rev()),
                Self::MathematicalApplication { arguments, .. } => {
                    for argument in arguments {
                        if let MathematicalArgument::Scalar { term, .. } = argument
                            && !term.visit_value_ids(&mut *visit)
                        {
                            return false;
                        }
                    }
                }
                Self::Mathematical { .. }
                | Self::Formal { .. }
                | Self::InvocationFormal { .. }
                | Self::Projection { .. } => {}
            }
        }
        true
    }

    fn visit_value_ids_bounded(
        &self,
        depth: u8,
        visit: &mut impl FnMut(crate::ValueId) -> bool,
    ) -> bool {
        if depth == 0 {
            return self.visit_value_ids_iterative(visit);
        }
        let next_depth = depth - 1;
        match self {
            Self::Scalar(term) => term.visit_value_ids(visit),
            Self::MathematicalApplication { arguments, .. } => {
                for argument in arguments {
                    if let MathematicalArgument::Scalar { term, .. } = argument
                        && !term.visit_value_ids(&mut *visit)
                    {
                        return false;
                    }
                }
                true
            }
            Self::Array { elements, .. } => elements
                .iter()
                .all(|element| element.visit_value_ids_bounded(next_depth, visit)),
            Self::Construction { fields, .. } => fields
                .iter()
                .all(|field| field.term.visit_value_ids_bounded(next_depth, visit)),
            Self::Mathematical { .. }
            | Self::Formal { .. }
            | Self::InvocationFormal { .. }
            | Self::Projection { .. } => true,
        }
    }

    #[inline]
    pub fn visit_value_ids(&self, mut visit: impl FnMut(crate::ValueId) -> bool) -> bool {
        self.visit_value_ids_bounded(INLINE_DEPTH, &mut visit)
    }

    #[cold]
    fn validate_iterative(&self) -> Result<(), PropositionError> {
        let mut pending = vec![self];
        while let Some(term) = pending.pop() {
            term.validate_node()?;
            match term {
                ProofTerm::Construction { fields, .. } => {
                    pending.extend(fields.iter().rev().map(|field| &field.term));
                }
                ProofTerm::Array { elements, .. } => pending.extend(elements.iter().rev()),
                ProofTerm::Mathematical { .. }
                | ProofTerm::MathematicalApplication { .. }
                | ProofTerm::Formal { .. }
                | ProofTerm::InvocationFormal { .. }
                | ProofTerm::Scalar(_)
                | ProofTerm::Projection { .. } => {}
            }
        }
        Ok(())
    }

    fn validate_bounded(&self, depth: u8) -> Result<(), PropositionError> {
        if depth == 0 {
            return self.validate_iterative();
        }
        self.validate_node()?;
        let next_depth = depth - 1;
        match self {
            ProofTerm::Construction { fields, .. } => {
                for field in fields {
                    field.term.validate_bounded(next_depth)?;
                }
            }
            ProofTerm::Array { elements, .. } => {
                for element in elements {
                    element.validate_bounded(next_depth)?;
                }
            }
            ProofTerm::Mathematical { .. }
            | ProofTerm::MathematicalApplication { .. }
            | ProofTerm::Formal { .. }
            | ProofTerm::InvocationFormal { .. }
            | ProofTerm::Scalar(_)
            | ProofTerm::Projection { .. } => {}
        }
        Ok(())
    }

    #[inline]
    pub fn validate(&self) -> Result<(), PropositionError> {
        self.validate_bounded(INLINE_DEPTH)
    }

    /// Checks this term's own fields; nested proof terms are checked by
    /// their own `validate_node` call.
    pub fn validate_node(&self) -> Result<(), PropositionError> {
        match self {
            ProofTerm::Construction {
                type_identity,
                case_identity,
                fields,
            } => {
                if type_identity.is_empty() {
                    return Err(PropositionError::EmptyProofTermTypeIdentity);
                }
                if case_identity.as_deref().is_some_and(str::is_empty) {
                    return Err(PropositionError::EmptyProofTermCaseIdentity);
                }
                if fields.iter().any(|field| field.field_identity.is_empty()) {
                    return Err(PropositionError::EmptyProofTermFieldIdentity);
                }
            }
            ProofTerm::Array { type_identity, .. } => {
                if type_identity.is_empty() {
                    return Err(PropositionError::EmptyProofTermTypeIdentity);
                }
            }
            ProofTerm::Mathematical {
                type_identity,
                proof_evidence,
            } => {
                if type_identity.is_empty() || proof_evidence.is_empty() {
                    return Err(PropositionError::EmptyProofTermTypeIdentity);
                }
            }
            ProofTerm::MathematicalApplication {
                type_identity,
                proof_evidence,
                arguments,
                ..
            } => {
                if type_identity.is_empty() || proof_evidence.is_empty() || arguments.is_empty() {
                    return Err(PropositionError::EmptyProofTermTypeIdentity);
                }
                for argument in arguments {
                    if let MathematicalArgument::Scalar {
                        type_identity,
                        term,
                    } = argument
                    {
                        if type_identity.is_empty() {
                            return Err(PropositionError::EmptyProofTermTypeIdentity);
                        }
                        term.validate()?;
                    }
                }
            }
            ProofTerm::Formal { .. } | ProofTerm::InvocationFormal { .. } => {}
            ProofTerm::Projection {
                type_identity,
                fields,
                ..
            } => {
                if type_identity.is_empty()
                    || fields.is_empty()
                    || fields.iter().any(|field| field.is_empty())
                {
                    return Err(PropositionError::EmptyProofTermTypeIdentity);
                }
            }
            ProofTerm::Scalar(term) => term.validate()?,
        }
        Ok(())
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub struct ProofTermField {
    pub field_identity: Arc<str>, // Must be non-empty; checked by `validate`.
    pub term: ProofTerm,
}

impl ProofTermField {
    pub fn validate(&self) -> Result<(), PropositionError> {
        if self.field_identity.is_empty() {
            return Err(PropositionError::EmptyProofTermFieldIdentity);
        }
        self.term.validate()
    }
}

#[cold]
fn drop_proof_term_iterative(root: &mut ProofTerm) {
    let mut pending = Vec::new();
    let take_children = |node: &mut ProofTerm, pending: &mut Vec<ProofTerm>| match node {
        ProofTerm::Array { elements, .. } => pending.append(elements),
        ProofTerm::Construction { fields, .. } => {
            pending.extend(std::mem::take(fields).into_iter().map(|field| field.term));
        }
        ProofTerm::Mathematical { .. }
        | ProofTerm::MathematicalApplication { .. }
        | ProofTerm::Formal { .. }
        | ProofTerm::InvocationFormal { .. }
        | ProofTerm::Scalar(_)
        | ProofTerm::Projection { .. } => {}
    };
    take_children(root, &mut pending);
    while let Some(mut node) = pending.pop() {
        take_children(&mut node, &mut pending);
    }
}

impl Drop for ProofTerm {
    #[inline]
    fn drop(&mut self) {
        match self {
            Self::Array { elements, .. } => {
                if elements.iter().any(ProofTerm::has_nested_terms) {
                    drop_proof_term_iterative(self);
                }
            }
            Self::Construction { fields, .. } => {
                if fields.iter().any(|field| field.term.has_nested_terms()) {
                    drop_proof_term_iterative(self);
                }
            }
            Self::Mathematical { .. }
            | Self::MathematicalApplication { .. }
            | Self::Formal { .. }
            | Self::InvocationFormal { .. }
            | Self::Scalar(_)
            | Self::Projection { .. } => {}
        }
    }
}

const fn proof_term_rank(term: &ProofTerm) -> u8 {
    match term {
        ProofTerm::Mathematical { .. } => 0,
        ProofTerm::MathematicalApplication { .. } => 1,
        ProofTerm::Array { .. } => 2,
        ProofTerm::Construction { .. } => 3,
        ProofTerm::Formal { .. } => 4,
        ProofTerm::InvocationFormal { .. } => 5,
        ProofTerm::Scalar(_) => 6,
        ProofTerm::Projection { .. } => 7,
    }
}

#[cold]
fn clone_nested_proof_term(root: &ProofTerm) -> ProofTerm {
    use ProofTerm::*;
    let mut pending = Vec::new();
    let mut copies = Vec::new();
    let mut next = (root, false);
    loop {
        let (node, visited) = next;
        if !visited {
            match node {
                Array { elements, .. } => {
                    if !elements.is_empty() {
                        pending.push((node, true));
                        let (last, rest) = elements
                            .split_last()
                            .expect("nonempty array has last element");
                        pending.extend(rest.iter().map(|child| (child, false)));
                        next = (last, false);
                        continue;
                    }
                }
                Construction { fields, .. } => {
                    if !fields.is_empty() {
                        pending.push((node, true));
                        let (last, rest) =
                            fields.split_last().expect("nonempty record has last field");
                        pending.extend(rest.iter().map(|field| (&field.term, false)));
                        next = (&last.term, false);
                        continue;
                    }
                }
                Mathematical { .. }
                | MathematicalApplication { .. }
                | Formal { .. }
                | InvocationFormal { .. }
                | Scalar(_)
                | Projection { .. } => {}
            }
        }
        let copy = match node {
            Mathematical {
                type_identity,
                proof_evidence,
            } => Mathematical {
                type_identity: type_identity.clone(),
                proof_evidence: proof_evidence.clone(),
            },
            MathematicalApplication {
                type_identity,
                proof_evidence,
                arguments,
                formal_scope,
            } => MathematicalApplication {
                type_identity: type_identity.clone(),
                proof_evidence: proof_evidence.clone(),
                arguments: arguments.clone(),
                formal_scope: *formal_scope,
            },
            Array {
                type_identity,
                elements,
            } => Array {
                type_identity: type_identity.clone(),
                elements: elements
                    .iter()
                    .map(|_| copies.pop().expect("visited element before parent"))
                    .collect(),
            },
            Construction {
                type_identity,
                case_identity,
                fields,
            } => Construction {
                type_identity: type_identity.clone(),
                case_identity: case_identity.clone(),
                fields: fields
                    .iter()
                    .map(|field| ProofTermField {
                        field_identity: field.field_identity.clone(),
                        term: copies.pop().expect("visited field term before parent"),
                    })
                    .collect(),
            },
            Formal { position } => Formal {
                position: *position,
            },
            InvocationFormal { position } => InvocationFormal {
                position: *position,
            },
            Scalar(term) => Scalar(term.clone()),
            Projection {
                type_identity,
                formal_position,
                fields,
            } => Projection {
                type_identity: type_identity.clone(),
                formal_position: *formal_position,
                fields: fields.clone(),
            },
        };
        let Some(item) = pending.pop() else {
            return copy;
        };
        copies.push(copy);
        next = item;
    }
}

fn clone_proof_term_bounded(term: &ProofTerm, depth: u8) -> ProofTerm {
    use ProofTerm::*;
    if depth == 0 {
        return clone_nested_proof_term(term);
    }
    let next_depth = depth - 1;
    match term {
        Mathematical {
            type_identity,
            proof_evidence,
        } => Mathematical {
            type_identity: type_identity.clone(),
            proof_evidence: proof_evidence.clone(),
        },
        MathematicalApplication {
            type_identity,
            proof_evidence,
            arguments,
            formal_scope,
        } => MathematicalApplication {
            type_identity: type_identity.clone(),
            proof_evidence: proof_evidence.clone(),
            arguments: arguments.clone(),
            formal_scope: *formal_scope,
        },
        Array {
            type_identity,
            elements,
        } => Array {
            type_identity: type_identity.clone(),
            elements: elements
                .iter()
                .map(|element| clone_proof_term_bounded(element, next_depth))
                .collect(),
        },
        Construction {
            type_identity,
            case_identity,
            fields,
        } => Construction {
            type_identity: type_identity.clone(),
            case_identity: case_identity.clone(),
            fields: fields
                .iter()
                .map(|field| ProofTermField {
                    field_identity: field.field_identity.clone(),
                    term: clone_proof_term_bounded(&field.term, next_depth),
                })
                .collect(),
        },
        Formal { position } => Formal {
            position: *position,
        },
        InvocationFormal { position } => InvocationFormal {
            position: *position,
        },
        Scalar(term) => Scalar(term.clone()),
        Projection {
            type_identity,
            formal_position,
            fields,
        } => Projection {
            type_identity: type_identity.clone(),
            formal_position: *formal_position,
            fields: fields.clone(),
        },
    }
}

impl Clone for ProofTerm {
    #[inline]
    fn clone(&self) -> Self {
        clone_proof_term_bounded(self, INLINE_DEPTH)
    }
}

#[cold]
fn eq_proof_term_iterative(left: &ProofTerm, right: &ProofTerm) -> bool {
    use ProofTerm::*;
    let mut pending = Vec::new();
    let mut current = (left, right);
    loop {
        let (left, right) = current;
        if std::ptr::eq(left, right) {
            let Some(pair) = pending.pop() else {
                return true;
            };
            current = pair;
            continue;
        }
        if proof_term_rank(left) != proof_term_rank(right) {
            return false;
        }
        let equal = match (left, right) {
            (
                Mathematical {
                    type_identity: t1,
                    proof_evidence: c1,
                },
                Mathematical {
                    type_identity: t2,
                    proof_evidence: c2,
                },
            ) => t1 == t2 && c1 == c2,
            (
                MathematicalApplication {
                    type_identity: t1,
                    proof_evidence: c1,
                    arguments: a1,
                    formal_scope: s1,
                },
                MathematicalApplication {
                    type_identity: t2,
                    proof_evidence: c2,
                    arguments: a2,
                    formal_scope: s2,
                },
            ) => t1 == t2 && c1 == c2 && a1 == a2 && s1 == s2,
            (
                Array {
                    type_identity: t1,
                    elements: e1,
                },
                Array {
                    type_identity: t2,
                    elements: e2,
                },
            ) => {
                if t1 != t2 || e1.len() != e2.len() {
                    false
                } else {
                    pending.extend(e1.iter().zip(e2).rev());
                    true
                }
            }
            (
                Construction {
                    type_identity: t1,
                    case_identity: c1,
                    fields: f1,
                },
                Construction {
                    type_identity: t2,
                    case_identity: c2,
                    fields: f2,
                },
            ) => {
                if t1 != t2 || c1 != c2 || f1.len() != f2.len() {
                    false
                } else {
                    let mut names_match = true;
                    for (left_field, right_field) in f1.iter().zip(f2).rev() {
                        if left_field.field_identity != right_field.field_identity {
                            names_match = false;
                            break;
                        }
                        pending.push((&left_field.term, &right_field.term));
                    }
                    names_match
                }
            }
            (Formal { position: p1 }, Formal { position: p2 })
            | (InvocationFormal { position: p1 }, InvocationFormal { position: p2 }) => p1 == p2,
            (Scalar(left_scalar), Scalar(right_scalar)) => left_scalar == right_scalar,
            (
                Projection {
                    type_identity: t1,
                    formal_position: p1,
                    fields: f1,
                },
                Projection {
                    type_identity: t2,
                    formal_position: p2,
                    fields: f2,
                },
            ) => t1 == t2 && p1 == p2 && f1 == f2,
            _ => unreachable!("matching ranks have identical variants"),
        };
        if !equal {
            return false;
        }
        let Some(pair) = pending.pop() else {
            return true;
        };
        current = pair;
    }
}

fn eq_proof_term_bounded(left: &ProofTerm, right: &ProofTerm, depth: u8) -> bool {
    use ProofTerm::*;
    if std::ptr::eq(left, right) {
        return true;
    }
    if depth == 0 {
        return eq_proof_term_iterative(left, right);
    }
    if proof_term_rank(left) != proof_term_rank(right) {
        return false;
    }
    let next_depth = depth - 1;
    match (left, right) {
        (
            Mathematical {
                type_identity: t1,
                proof_evidence: c1,
            },
            Mathematical {
                type_identity: t2,
                proof_evidence: c2,
            },
        ) => t1 == t2 && c1 == c2,
        (
            MathematicalApplication {
                type_identity: t1,
                proof_evidence: c1,
                arguments: a1,
                formal_scope: s1,
            },
            MathematicalApplication {
                type_identity: t2,
                proof_evidence: c2,
                arguments: a2,
                formal_scope: s2,
            },
        ) => t1 == t2 && c1 == c2 && a1 == a2 && s1 == s2,
        (
            Array {
                type_identity: t1,
                elements: e1,
            },
            Array {
                type_identity: t2,
                elements: e2,
            },
        ) => {
            t1 == t2
                && e1.len() == e2.len()
                && e1.iter().zip(e2).all(|(left_element, right_element)| {
                    eq_proof_term_bounded(left_element, right_element, next_depth)
                })
        }
        (
            Construction {
                type_identity: t1,
                case_identity: c1,
                fields: f1,
            },
            Construction {
                type_identity: t2,
                case_identity: c2,
                fields: f2,
            },
        ) => {
            t1 == t2
                && c1 == c2
                && f1.len() == f2.len()
                && f1.iter().zip(f2).all(|(left_field, right_field)| {
                    left_field.field_identity == right_field.field_identity
                        && eq_proof_term_bounded(&left_field.term, &right_field.term, next_depth)
                })
        }
        (Formal { position: p1 }, Formal { position: p2 })
        | (InvocationFormal { position: p1 }, InvocationFormal { position: p2 }) => p1 == p2,
        (Scalar(left_scalar), Scalar(right_scalar)) => left_scalar == right_scalar,
        (
            Projection {
                type_identity: t1,
                formal_position: p1,
                fields: f1,
            },
            Projection {
                type_identity: t2,
                formal_position: p2,
                fields: f2,
            },
        ) => t1 == t2 && p1 == p2 && f1 == f2,
        _ => unreachable!("matching ranks have identical variants"),
    }
}

impl PartialEq for ProofTerm {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        eq_proof_term_bounded(self, other, INLINE_DEPTH)
    }
}

impl Eq for ProofTerm {}

enum ProofCmpStep<'a> {
    Term(&'a ProofTerm, &'a ProofTerm),
    Order(std::cmp::Ordering),
}

impl PartialOrd for ProofTerm {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

#[cold]
fn cmp_proof_term_iterative(left: &ProofTerm, right: &ProofTerm) -> std::cmp::Ordering {
    use ProofTerm::*;
    use std::cmp::Ordering;
    let mut pending = Vec::new();
    let mut current = ProofCmpStep::Term(left, right);
    loop {
        let (left, right) = match current {
            ProofCmpStep::Order(Ordering::Equal) => match pending.pop() {
                Some(next) => {
                    current = next;
                    continue;
                }
                None => return Ordering::Equal,
            },
            ProofCmpStep::Order(order) => return order,
            ProofCmpStep::Term(left, right) => {
                if std::ptr::eq(left, right) {
                    match pending.pop() {
                        Some(next) => {
                            current = next;
                            continue;
                        }
                        None => return Ordering::Equal,
                    }
                }
                (left, right)
            }
        };
        let rank = proof_term_rank(left).cmp(&proof_term_rank(right));
        if rank != Ordering::Equal {
            return rank;
        }
        let order = match (left, right) {
            (
                Mathematical {
                    type_identity: t1,
                    proof_evidence: c1,
                },
                Mathematical {
                    type_identity: t2,
                    proof_evidence: c2,
                },
            ) => t1.cmp(t2).then_with(|| c1.cmp(c2)),
            (
                MathematicalApplication {
                    type_identity: t1,
                    proof_evidence: c1,
                    arguments: a1,
                    formal_scope: s1,
                },
                MathematicalApplication {
                    type_identity: t2,
                    proof_evidence: c2,
                    arguments: a2,
                    formal_scope: s2,
                },
            ) => t1
                .cmp(t2)
                .then_with(|| c1.cmp(c2))
                .then_with(|| a1.cmp(a2))
                .then_with(|| s1.cmp(s2)),
            (
                Array {
                    type_identity: t1,
                    elements: e1,
                },
                Array {
                    type_identity: t2,
                    elements: e2,
                },
            ) => {
                let head = t1.cmp(t2);
                if head != Ordering::Equal {
                    head
                } else {
                    pending.push(ProofCmpStep::Order(e1.len().cmp(&e2.len())));
                    pending.extend(
                        e1.iter()
                            .zip(e2)
                            .rev()
                            .map(|(left_element, right_element)| {
                                ProofCmpStep::Term(left_element, right_element)
                            }),
                    );
                    Ordering::Equal
                }
            }
            (
                Construction {
                    type_identity: t1,
                    case_identity: c1,
                    fields: f1,
                },
                Construction {
                    type_identity: t2,
                    case_identity: c2,
                    fields: f2,
                },
            ) => {
                let head = t1.cmp(t2).then_with(|| c1.cmp(c2));
                if head != Ordering::Equal {
                    head
                } else {
                    pending.push(ProofCmpStep::Order(f1.len().cmp(&f2.len())));
                    for (left_field, right_field) in f1.iter().zip(f2).rev() {
                        pending.push(ProofCmpStep::Term(&left_field.term, &right_field.term));
                        pending.push(ProofCmpStep::Order(
                            left_field.field_identity.cmp(&right_field.field_identity),
                        ));
                    }
                    Ordering::Equal
                }
            }
            (Formal { position: p1 }, Formal { position: p2 })
            | (InvocationFormal { position: p1 }, InvocationFormal { position: p2 }) => p1.cmp(p2),
            (Scalar(left_scalar), Scalar(right_scalar)) => left_scalar.cmp(right_scalar),
            (
                Projection {
                    type_identity: t1,
                    formal_position: p1,
                    fields: f1,
                },
                Projection {
                    type_identity: t2,
                    formal_position: p2,
                    fields: f2,
                },
            ) => t1.cmp(t2).then_with(|| p1.cmp(p2)).then_with(|| f1.cmp(f2)),
            _ => unreachable!("matching ranks have identical variants"),
        };
        if order != Ordering::Equal {
            return order;
        }
        match pending.pop() {
            Some(next) => current = next,
            None => return Ordering::Equal,
        }
    }
}

fn cmp_proof_term_bounded(left: &ProofTerm, right: &ProofTerm, depth: u8) -> std::cmp::Ordering {
    use ProofTerm::*;
    use std::cmp::Ordering;
    if std::ptr::eq(left, right) {
        return Ordering::Equal;
    }
    if depth == 0 {
        return cmp_proof_term_iterative(left, right);
    }
    let rank = proof_term_rank(left).cmp(&proof_term_rank(right));
    if rank != Ordering::Equal {
        return rank;
    }
    let next_depth = depth - 1;
    match (left, right) {
        (
            Mathematical {
                type_identity: t1,
                proof_evidence: c1,
            },
            Mathematical {
                type_identity: t2,
                proof_evidence: c2,
            },
        ) => t1.cmp(t2).then_with(|| c1.cmp(c2)),
        (
            MathematicalApplication {
                type_identity: t1,
                proof_evidence: c1,
                arguments: a1,
                formal_scope: s1,
            },
            MathematicalApplication {
                type_identity: t2,
                proof_evidence: c2,
                arguments: a2,
                formal_scope: s2,
            },
        ) => t1
            .cmp(t2)
            .then_with(|| c1.cmp(c2))
            .then_with(|| a1.cmp(a2))
            .then_with(|| s1.cmp(s2)),
        (
            Array {
                type_identity: t1,
                elements: e1,
            },
            Array {
                type_identity: t2,
                elements: e2,
            },
        ) => {
            let head = t1.cmp(t2);
            if head != Ordering::Equal {
                return head;
            }
            for (left_element, right_element) in e1.iter().zip(e2) {
                let order = cmp_proof_term_bounded(left_element, right_element, next_depth);
                if order != Ordering::Equal {
                    return order;
                }
            }
            e1.len().cmp(&e2.len())
        }
        (
            Construction {
                type_identity: t1,
                case_identity: c1,
                fields: f1,
            },
            Construction {
                type_identity: t2,
                case_identity: c2,
                fields: f2,
            },
        ) => {
            let head = t1.cmp(t2).then_with(|| c1.cmp(c2));
            if head != Ordering::Equal {
                return head;
            }
            for (left_field, right_field) in f1.iter().zip(f2) {
                let name_order = left_field.field_identity.cmp(&right_field.field_identity);
                if name_order != Ordering::Equal {
                    return name_order;
                }
                let term_order =
                    cmp_proof_term_bounded(&left_field.term, &right_field.term, next_depth);
                if term_order != Ordering::Equal {
                    return term_order;
                }
            }
            f1.len().cmp(&f2.len())
        }
        (Formal { position: p1 }, Formal { position: p2 })
        | (InvocationFormal { position: p1 }, InvocationFormal { position: p2 }) => p1.cmp(p2),
        (Scalar(left_scalar), Scalar(right_scalar)) => left_scalar.cmp(right_scalar),
        (
            Projection {
                type_identity: t1,
                formal_position: p1,
                fields: f1,
            },
            Projection {
                type_identity: t2,
                formal_position: p2,
                fields: f2,
            },
        ) => t1.cmp(t2).then_with(|| p1.cmp(p2)).then_with(|| f1.cmp(f2)),
        _ => unreachable!("matching ranks have identical variants"),
    }
}

impl Ord for ProofTerm {
    #[inline]
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        cmp_proof_term_bounded(self, other, INLINE_DEPTH)
    }
}

#[cold]
fn hash_proof_term_iterative<H: std::hash::Hasher>(root: &ProofTerm, state: &mut H) {
    use ProofTerm::*;
    use std::hash::Hash;
    let mut pending = Vec::new();
    let mut current = root;
    loop {
        std::mem::discriminant(current).hash(state);
        match current {
            Mathematical {
                type_identity,
                proof_evidence,
            } => {
                type_identity.hash(state);
                proof_evidence.hash(state);
            }
            MathematicalApplication {
                type_identity,
                proof_evidence,
                arguments,
                formal_scope,
            } => {
                type_identity.hash(state);
                proof_evidence.hash(state);
                arguments.hash(state);
                formal_scope.hash(state);
            }
            Array {
                type_identity,
                elements,
            } => {
                type_identity.hash(state);
                elements.len().hash(state);
                pending.extend(elements.iter().rev());
            }
            Construction {
                type_identity,
                case_identity,
                fields,
            } => {
                type_identity.hash(state);
                case_identity.hash(state);
                fields.len().hash(state);
                // :ProofTermHashParity — both iterative and bounded `Hash` feed
                // all `field_identity` names before any nested `field.term`.
                for field in fields {
                    field.field_identity.hash(state);
                }
                pending.extend(fields.iter().rev().map(|field| &field.term));
            }
            Formal { position } | InvocationFormal { position } => position.hash(state),
            Scalar(term) => term.hash(state),
            Projection {
                type_identity,
                formal_position,
                fields,
            } => {
                type_identity.hash(state);
                formal_position.hash(state);
                fields.hash(state);
            }
        }
        match pending.pop() {
            Some(next) => current = next,
            None => return,
        }
    }
}

fn hash_proof_term_bounded<H: std::hash::Hasher>(term: &ProofTerm, state: &mut H, depth: u8) {
    use ProofTerm::*;
    use std::hash::Hash;
    if depth == 0 {
        hash_proof_term_iterative(term, state);
        return;
    }
    std::mem::discriminant(term).hash(state);
    let next_depth = depth - 1;
    match term {
        Mathematical {
            type_identity,
            proof_evidence,
        } => {
            type_identity.hash(state);
            proof_evidence.hash(state);
        }
        MathematicalApplication {
            type_identity,
            proof_evidence,
            arguments,
            formal_scope,
        } => {
            type_identity.hash(state);
            proof_evidence.hash(state);
            arguments.hash(state);
            formal_scope.hash(state);
        }
        Array {
            type_identity,
            elements,
        } => {
            type_identity.hash(state);
            elements.len().hash(state);
            for element in elements {
                hash_proof_term_bounded(element, state, next_depth);
            }
        }
        Construction {
            type_identity,
            case_identity,
            fields,
        } => {
            type_identity.hash(state);
            case_identity.hash(state);
            fields.len().hash(state);
            // :ProofTermHashParity
            for field in fields {
                field.field_identity.hash(state);
            }
            for field in fields {
                hash_proof_term_bounded(&field.term, state, next_depth);
            }
        }
        Formal { position } | InvocationFormal { position } => position.hash(state),
        Scalar(term) => term.hash(state),
        Projection {
            type_identity,
            formal_position,
            fields,
        } => {
            type_identity.hash(state);
            formal_position.hash(state);
            fields.hash(state);
        }
    }
}

impl std::hash::Hash for ProofTerm {
    #[inline]
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        hash_proof_term_bounded(self, state, INLINE_DEPTH);
    }
}
