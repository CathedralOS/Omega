//! Chunk-local abstraction of first-order proof spines. The fingerprint includes
//! the conclusion and every premise type, including repeated endpoint positions.
//! Only opaque integer subjects vary. Defined constants keep their identity so
//! conversion used by a proof cannot be lost by generalizing a definition.
//! The ordinary signature delta checker checks each closed definition before
//! any of its applications can contribute to a receipt.
use super::denotation::FlatIndexMap;
use super::*;

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Node {
    Fixed(TermHandle),
    Subject(u32),
    Premise(u32),
    Apply(usize, usize),
    Identity(usize, usize, usize),
    Reflexive(usize, usize),
}

#[derive(Default, PartialEq, Eq, Hash)]
struct Skeleton {
    nodes: Vec<Node>,
    proof: usize,
    goal: usize,
    domains: Vec<usize>,
}

#[derive(Default)]
struct Site {
    subjects: Vec<TermHandle>,
    premises: Vec<TermHandle>,
}

impl Skeleton {
    fn fingerprint(
        state: &Denotation,
        integer: TermHandle,
        context: &[TermHandle],
        proof: TermHandle,
        goal: TermHandle,
    ) -> Option<(Self, Site)> {
        let mut shape = Self::default();
        let mut site = Site::default();
        let mut slots = FlatIndexMap::default();
        let mut stack = Vec::new();
        let mut encode = |root, mut premises: Option<&mut Vec<TermHandle>>| {
            stack.push(root);
            while let Some(&term) = stack.last() {
                if slots.get(&term).is_some() {
                    stack.pop();
                    continue;
                }
                let node = state.arena.get(term);
                let mut missing = |children: &[TermHandle]| {
                    if let Some(child) = children.iter().find(|child| slots.get(child).is_none()) {
                        stack.push(*child);
                        return true;
                    }
                    false
                };
                let step = if let Term::Constant { declaration, .. } = node {
                    let entry = state.declarations.get(declaration as usize)?;
                    if entry.is_assumption() && entry.ty == integer {
                        site.subjects.push(term);
                        Node::Subject(u32::try_from(site.subjects.len()).ok()?)
                    } else if !entry.is_assumption() {
                        Node::Fixed(term)
                    } else {
                        return None;
                    }
                } else if let Term::Variable(index) = node {
                    if index as usize >= context.len() {
                        return None;
                    }
                    let bindings = premises.as_deref_mut()?;
                    bindings.push(term);
                    Node::Premise(u32::try_from(bindings.len()).ok()?)
                } else if let Term::Apply { function, argument } = node {
                    if missing(&[function, argument]) {
                        continue;
                    }
                    Node::Apply(*slots.get(&function)?, *slots.get(&argument)?)
                } else if let Term::Id { ty, left, right } = node {
                    if missing(&[ty, left, right]) {
                        continue;
                    }
                    Node::Identity(*slots.get(&ty)?, *slots.get(&left)?, *slots.get(&right)?)
                } else if let Term::Refl { ty, value } = node {
                    if missing(&[ty, value]) {
                        continue;
                    }
                    Node::Reflexive(*slots.get(&ty)?, *slots.get(&value)?)
                } else {
                    return None;
                };
                slots.insert(term, shape.nodes.len());
                shape.nodes.push(step);
                stack.pop();
            }
            slots.get(&root).copied()
        };
        shape.proof = encode(proof, Some(&mut site.premises))?;
        shape.goal = encode(goal, None)?;
        for &term in &site.premises {
            let Term::Variable(index) = state.arena.get(term) else {
                return None;
            };
            shape
                .domains
                .push(encode(context[context.len() - 1 - index as usize], None)?);
        }
        if site.subjects.is_empty() || site.premises.is_empty() {
            return None;
        }
        Some((shape, site))
    }

    fn define(
        &self,
        state: &mut Denotation,
        integer: TermHandle,
        subjects: usize,
    ) -> Result<u32, BoundedDenotationError> {
        let count = u32::try_from(subjects + self.domains.len())
            .map_err(|_| BoundedDenotationError::DepthLimitExceeded)?;
        let mut terms = Vec::with_capacity(self.nodes.len());
        for &node in &self.nodes {
            let term = match node {
                Node::Fixed(term) => term,
                Node::Subject(slot) => state.var(count - slot),
                Node::Premise(slot) => state.var(self.domains.len() as u32 - slot),
                Node::Apply(function, argument) => state.app(terms[function], terms[argument]),
                Node::Identity(ty, left, right) => state.id(terms[ty], terms[left], terms[right]),
                Node::Reflexive(ty, value) => state.refl(terms[ty], terms[value]),
            };
            terms.push(term);
        }
        let mut body = terms[self.proof];
        let mut ty = terms[self.goal];
        for (index, &slot) in self.domains.iter().enumerate().rev() {
            // Domain types use only subject binders. Drop the unused inner
            // premise slots before placing this domain on its Pi and lambda.
            let mut domain = terms[slot];
            for _ in index..self.domains.len() {
                domain = substitute(&mut state.arena, domain, integer);
            }
            body = state.lam(domain, body);
            ty = state.pi(domain, ty);
        }
        for _ in 0..subjects {
            body = state.lam(integer, body);
            ty = state.pi(integer, ty);
        }
        let position = state.position()?;
        state
            .declarations
            .push(Declaration::definition(0, ty, body));
        Ok(position)
    }
}

pub(super) fn instantiate_repeated<'a, 'p: 'a>(
    elaboration: &mut Elaboration<'_>,
    children: impl Iterator<Item = &'a mut (&'p ProofNode, TermHandle)>,
) -> Result<(), BoundedDenotationError> {
    let state = &mut elaboration.denotation;
    let Some(core) = state.tables.integer_theory.core() else {
        return Ok(());
    };
    let integer = state.constant(core.int);
    let mut groups = FlatIndexMap::<Skeleton, usize>::default();
    let mut entries: Vec<(Vec<TermHandle>, bool, Option<u32>)> = Vec::new();
    let mut sites = Vec::new();
    for (child, term) in children {
        if !matches!(
            state.arena.node(*term),
            mathematical_kernel::KernelTerm::Apply { .. }
        ) {
            continue;
        }
        let goal = state.denote(&child.conclusion)?;
        let Some((shape, site)) =
            Skeleton::fingerprint(state, integer, &elaboration.context_bindings, *term, goal)
        else {
            continue;
        };
        let group = if let Some(&group) = groups.get(&shape) {
            group
        } else {
            let group = entries.len();
            groups.insert(shape, group);
            entries.push((site.subjects.clone(), false, None));
            group
        };
        if entries[group].0 != site.subjects {
            entries[group].1 = true;
        }
        sites.push((group, site, term));
    }
    for (shape, &group) in groups.iter() {
        let (arguments, distinct, position) = &mut entries[group];
        if *distinct {
            *position = Some(shape.define(state, integer, arguments.len())?);
        }
    }
    for (group, mut site, term) in sites {
        if let Some(position) = entries[group].2 {
            site.subjects.extend(site.premises);
            *term = state.app_const(position, &site.subjects);
        }
    }
    Ok(())
}
