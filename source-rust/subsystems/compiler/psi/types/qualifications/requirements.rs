// Transitive domain requirement-closure walks, cycle/ambiguity rejection, and reverse-topological propagation shared by structural and scalar domains.

//! Requirements selected by structural and scalar domains.

use super::{ScalarDomainDeclaration, StructuralDomainDeclaration};
use semantic_vocabulary::{DomainSemanticId, ScalarDomainId, StructuralDomainId};

trait RequirementNode {
    type Carrier: Copy + Eq + Ord;

    fn semantic_domain(&self) -> DomainSemanticId;
    fn carrier(&self) -> Self::Carrier;
    fn required(&self) -> Option<&[DomainSemanticId]>;
}

impl RequirementNode for StructuralDomainDeclaration {
    type Carrier = semantic_vocabulary::StructuralTypeId;

    fn semantic_domain(&self) -> DomainSemanticId {
        self.semantic_domain
    }
    fn carrier(&self) -> Self::Carrier {
        self.carrier
    }
    fn required(&self) -> Option<&[DomainSemanticId]> {
        self.required_memberships.as_deref()
    }
}

impl RequirementNode for ScalarDomainDeclaration {
    type Carrier = semantic_vocabulary::ScalarType;

    fn semantic_domain(&self) -> DomainSemanticId {
        self.semantic_domain
    }
    fn carrier(&self) -> Self::Carrier {
        self.carrier
    }
    fn required(&self) -> Option<&[DomainSemanticId]> {
        self.required_memberships.as_deref()
    }
}

fn resolve<Node: RequirementNode>(
    rows: &[Node],
    domain: DomainSemanticId,
    carrier: Node::Carrier,
) -> Option<&Node> {
    let mut matches = rows
        .iter()
        .filter(|row| row.semantic_domain() == domain && row.carrier() == carrier);
    let row = matches.next()?;
    matches.next().is_none().then_some(row)
}

struct Closure<'a, Node> {
    nodes: Vec<&'a Node>,
    complete: bool,
}

fn walk<'a, Node: RequirementNode>(
    root: &Node,
    rows: &'a [Node],
    mut prune: impl FnMut(DomainSemanticId) -> bool,
) -> Option<Vec<&'a Node>> {
    let carrier = root.carrier();
    let mut pending = vec![(root.semantic_domain(), false)];
    let mut active = Vec::new();
    let mut visited = Vec::new();
    let mut nodes = Vec::new();
    while let Some((domain, completed)) = pending.pop() {
        if completed {
            if active.pop() != Some(domain) {
                return None;
            }
            visited.push(domain);
            continue;
        }
        if prune(domain) {
            continue;
        }
        if active.contains(&domain) {
            return None;
        }
        if visited.contains(&domain) {
            continue;
        }
        let row = resolve(rows, domain, carrier)?;
        nodes.push(row);
        active.push(domain);
        pending.push((domain, true));
        if let Some(required) = row.required() {
            if !required.windows(2).all(|pair| pair[0] < pair[1]) {
                return None;
            }
            pending.extend(required.iter().rev().map(|domain| (*domain, false)));
        }
    }
    Some(nodes)
}

fn closure<'a, Node: RequirementNode>(root: &Node, rows: &'a [Node]) -> Option<Closure<'a, Node>> {
    let nodes = walk(root, rows, |_| false)?;
    let complete = nodes.iter().all(|node| node.required().is_some());
    Some(Closure { nodes, complete })
}

fn supplied_closures<'a, Node: RequirementNode, Id: Copy + Eq>(
    root: &Node,
    rows: &'a [Node],
    supplied: &[Id],
    local_id: impl Fn(&Node) -> Id,
) -> Option<Vec<Closure<'a, Node>>> {
    supplied
        .iter()
        .map(|id| {
            let mut matches = rows
                .iter()
                .filter(|row| local_id(row) == *id && row.carrier() == root.carrier());
            let row = matches.next()?;
            matches.next().is_none().then_some(())?;
            closure(resolve(rows, row.semantic_domain(), root.carrier())?, rows)
        })
        .collect()
}

// Prepare one answer per declaration. Resolve each required identity
// once; missing/ambiguous edges and cycles cannot satisfy the query.
fn requirements_satisfy<Node: RequirementNode>(
    rows: &[Node],
    local: impl Fn(&Node) -> bool,
) -> Vec<bool> {
    if rows.is_empty() {
        return Vec::new();
    }
    if rows.len() >= u32::MAX as usize {
        return vec![false; rows.len()];
    }
    // Build a sorted `(carrier, semantic_domain) -> row_index` lookup once, then wire a reverse
    // adjacency list (`dep_head` / `dep_nodes`) so Kahn's algorithm propagates `answers` from
    // leaves to dependents; any cycle keeps `remaining > 0` and flips its answer to `false` at the end.
    let mut index: Vec<((Node::Carrier, DomainSemanticId), u32)> = rows
        .iter()
        .enumerate()
        .map(|(position, row)| ((row.carrier(), row.semantic_domain()), position as u32))
        .collect();
    if index.len() > 1 && !index.is_sorted_by_key(|row| row.0) {
        index.sort_unstable_by_key(|row| row.0);
    }
    let mut answers: Vec<_> = rows.iter().map(&local).collect();
    for pair in index.windows(2) {
        if pair[0].0 == pair[1].0 {
            answers[pair[0].1 as usize] = false;
            answers[pair[1].1 as usize] = false;
        }
    }
    let mut remaining = vec![0u32; rows.len()];
    let mut dep_head = vec![u32::MAX; rows.len()];
    let mut dep_nodes: Vec<(u32, u32)> = Vec::new();
    let last_index = index.len() - 1;
    for (position, row) in rows.iter().enumerate() {
        let Some(required) = row
            .required()
            .filter(|required| required.windows(2).all(|pair| pair[0] < pair[1]))
        else {
            answers[position] = false;
            continue;
        };
        if required.is_empty() {
            continue;
        }
        let carrier = row.carrier();
        let mut dep_cursor = 0usize;
        for &req in required {
            let key = (carrier, req);
            let found = if dep_cursor > last_index || key > index[last_index].0 {
                answers[position] = false;
                break;
            } else if key <= index[dep_cursor].0 {
                if key == index[dep_cursor].0 {
                    Some(dep_cursor)
                } else {
                    None
                }
            } else if key == index[last_index].0 {
                Some(last_index)
            } else if dep_cursor + 1 >= last_index {
                None
            } else {
                index[dep_cursor + 1..last_index]
                    .binary_search_by_key(&key, |entry| entry.0)
                    .ok()
                    .map(|offset| dep_cursor + 1 + offset)
            };
            let Some(found) = found else {
                answers[position] = false;
                continue;
            };
            dep_cursor = found + 1;
            if (found > 0 && index[found - 1].0 == key)
                || index.get(found + 1).is_some_and(|next| next.0 == key)
            {
                answers[position] = false;
                continue;
            }
            let dependency = index[found].1 as usize;
            let Ok(edge_node) = u32::try_from(dep_nodes.len()) else {
                answers[position] = false;
                continue;
            };
            remaining[position] += 1;
            dep_nodes.push((position as u32, dep_head[dependency]));
            dep_head[dependency] = edge_node;
        }
    }
    let mut pending: Vec<u32> = Vec::with_capacity(rows.len());
    for (position, &count) in remaining.iter().enumerate() {
        if count == 0 {
            pending.push(position as u32);
        }
    }
    while let Some(position) = pending.pop() {
        let pos_answer = answers[position as usize];
        let mut edge = dep_head[position as usize];
        while edge != u32::MAX {
            let (dependent, next) = dep_nodes[edge as usize];
            let dep_index = dependent as usize;
            answers[dep_index] &= pos_answer;
            remaining[dep_index] -= 1;
            if remaining[dep_index] == 0 {
                pending.push(dependent);
            }
            edge = next;
        }
    }
    for (answer, remaining) in answers.iter_mut().zip(remaining) {
        *answer &= remaining == 0;
    }
    answers
}

impl StructuralDomainDeclaration {
    /// Prepare which already held memberships have no content facts
    /// to invalidate. This is not authority to establish a membership.
    pub fn content_independent_memberships(domains: &[Self]) -> Vec<StructuralDomainId> {
        if domains.is_empty() {
            return Vec::new();
        }
        if domains.len() > 1 && !domains.windows(2).all(|pair| pair[0].id < pair[1].id) {
            let mut identities: Vec<_> = domains.iter().map(|row| row.id).collect();
            if !identities.is_sorted() {
                identities.sort_unstable();
            }
            if identities.windows(2).any(|pair| pair[0] == pair[1]) {
                return Vec::new();
            }
        }
        let answers = requirements_satisfy(domains, |row| {
            row.complete_predicate_theory
                && row.predicate.as_ref().is_some_and(|predicate| {
                    matches!(
                        predicate.proposition,
                        semantic_vocabulary::Proposition::Truth
                    )
                })
                && row.byte_predicate.is_none()
                && row.content_projection.is_none()
        });
        let mut held: Vec<_> = domains
            .iter()
            .zip(answers)
            .filter_map(|(row, holds)| holds.then_some(row.id))
            .collect();
        if held.len() > 1 && !held.is_sorted() {
            held.sort_unstable();
        }
        held
    }
}

macro_rules! requirement_queries {
    ($declaration:ty, $id:ty) => {
        impl $declaration {
    pub fn authorizes_boundary_requirement(
        &self,
        requirement: crate::TerminalIdentityIndex,
        declaration: Option<&crate::NominalDeclarationIdentity>,
    ) -> bool {
        self.establishment_routes
            .as_deref()
            .unwrap_or_default()
            .iter()
            .any(|route| {
                matches!(route, crate::StructuralEstablishmentRoute::BoundaryRequirement {
                requirement_identity: authorized,
                declaration: owner,
            } if *authorized == requirement && Some(owner) == declaration)
            })
    }

            pub fn has_no_required_memberships(&self) -> bool {
                self.required().is_some_and(<[DomainSemanticId]>::is_empty)
            }

            pub fn required_memberships_are_well_formed(&self, domains: &[Self]) -> bool {
                closure(self, domains).is_some()
            }

            pub fn required_domain_closure<'a>(
                &self,
                domains: &'a [Self],
            ) -> Option<Vec<&'a Self>> {
                let closure = closure(self, domains)?;
                closure.complete.then_some(closure.nodes)
            }

            pub fn missing_membership_requirements<'a>(
                &self,
                domains: &'a [Self],
                supplied: &[$id],
            ) -> Option<Vec<&'a Self>> {
                let supplied = supplied_closures(self, domains, supplied, |row| row.id)?;
                let nodes = walk(self, domains, |domain| {
                    supplied.iter().any(|closure| {
                        closure
                            .nodes
                            .iter()
                            .any(|row| row.semantic_domain() == domain)
                    })
                })?;
                nodes
                    .iter()
                    .all(|node| node.required().is_some())
                    .then_some(nodes)
            }
        }
    };
}

requirement_queries!(StructuralDomainDeclaration, StructuralDomainId);
requirement_queries!(ScalarDomainDeclaration, ScalarDomainId);

#[cfg(test)]
mod tests {
    use super::*;

    struct TestNode {
        carrier: u64,
        domain: DomainSemanticId,
        required: Option<Vec<DomainSemanticId>>,
        ok: bool,
    }

    impl RequirementNode for TestNode {
        type Carrier = u64;

        fn semantic_domain(&self) -> DomainSemanticId {
            self.domain
        }

        fn carrier(&self) -> Self::Carrier {
            self.carrier
        }

        fn required(&self) -> Option<&[DomainSemanticId]> {
            self.required.as_deref()
        }
    }

    fn did(id: u64) -> DomainSemanticId {
        DomainSemanticId::new(id).expect("nonzero domain semantic id")
    }

    #[test]
    fn requirements_satisfy_chain_diamond_poison_cycle_and_duplicates() {
        // 64-node chain on carrier 1: node 0 -> ... -> node 63, all locally ok.
        let mut rows: Vec<TestNode> = (0..64u64)
            .map(|i| TestNode {
                carrier: 1,
                domain: did(i + 1),
                required: Some(if i == 0 { vec![] } else { vec![did(i)] }),
                ok: true,
            })
            .collect();
        // Poison node 64 (requires node 10, locally false) and dependent node 65 (requires 64, locally true).
        rows.push(TestNode {
            carrier: 1,
            domain: did(65),
            required: Some(vec![did(10)]),
            ok: false,
        });
        rows.push(TestNode {
            carrier: 1,
            domain: did(66),
            required: Some(vec![did(65)]),
            ok: true,
        });
        // 2-node cycle on carrier 2: 100 <-> 101.
        rows.push(TestNode {
            carrier: 2,
            domain: did(100),
            required: Some(vec![did(101)]),
            ok: true,
        });
        rows.push(TestNode {
            carrier: 2,
            domain: did(101),
            required: Some(vec![did(100)]),
            ok: true,
        });
        // Duplicate (carrier 3, domain 200) and a node requiring it.
        rows.push(TestNode {
            carrier: 3,
            domain: did(200),
            required: Some(vec![]),
            ok: true,
        });
        rows.push(TestNode {
            carrier: 3,
            domain: did(200),
            required: Some(vec![]),
            ok: true,
        });
        rows.push(TestNode {
            carrier: 3,
            domain: did(201),
            required: Some(vec![did(200)]),
            ok: true,
        });
        // Unsorted required list on carrier 1.
        rows.push(TestNode {
            carrier: 1,
            domain: did(300),
            required: Some(vec![did(5), did(2)]),
            ok: true,
        });

        let answers = requirements_satisfy(&rows, |node| node.ok);
        assert!(answers[0..64].iter().all(|&a| a));
        assert!(!answers[64]);
        assert!(!answers[65]);
        assert!(!answers[66]);
        assert!(!answers[67]);
        assert!(!answers[68]);
        assert!(!answers[69]);
        assert!(!answers[70]);
        assert!(!answers[71]);
    }
}
