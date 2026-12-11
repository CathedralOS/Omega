use super::denotation::FlatIndexMap;
use super::*;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct SyntaxKey(usize);

#[derive(PartialEq, Eq, PartialOrd, Ord, Hash)]
enum LogicalSyntax {
    Conjunction(Vec<SyntaxKey>),
    Disjunction(Vec<SyntaxKey>),
    Implication(SyntaxKey, SyntaxKey),
}

#[derive(Default)]
pub(super) struct LogicalTable {
    atoms: FlatIndexMap<Proposition, SyntaxKey>,
    logical: FlatIndexMap<LogicalSyntax, SyntaxKey>,
    terms: Vec<Option<TermHandle>>,
}

impl LogicalTable {
    pub(super) fn interned_atom(&self, p: &Proposition) -> Option<TermHandle> {
        self.atoms.get(p).and_then(|k| self.terms[k.0])
    }
    fn alloc(&mut self) -> SyntaxKey {
        let k = SyntaxKey(self.terms.len());
        self.terms.push(None);
        k
    }
    fn intern_atom(&mut self, p: &Proposition) -> SyntaxKey {
        if let Some(&k) = self.atoms.get(p) {
            return k;
        }
        let k = self.alloc();
        self.atoms.insert(p.clone(), k);
        k
    }
    fn intern_logical(&mut self, s: LogicalSyntax) -> SyntaxKey {
        if let Some(&k) = self.logical.get(&s) {
            return k;
        }
        let k = self.alloc();
        self.logical.insert(s, k);
        k
    }
    fn get(&self, k: Option<SyntaxKey>) -> Option<TermHandle> {
        k.and_then(|k| self.terms[k.0])
    }
    fn publish(&mut self, k: Option<SyntaxKey>, term: TermHandle) {
        let slot = &mut self.terms[k.expect("valid arity").0];
        debug_assert!(slot.is_none() || *slot == Some(term));
        *slot = Some(term);
    }
}

struct Node<'a> {
    prop: &'a Proposition,
    key: Option<SyntaxKey>,
    children: Vec<usize>,
}

fn prepare<'a>(t: &mut LogicalTable, root: &'a Proposition) -> (Vec<Node<'a>>, usize) {
    enum Work<'a> {
        Enter(&'a Proposition),
        Close(&'a Proposition, usize),
    }
    let (mut nodes, mut done, mut stack) = (
        Vec::<Node<'a>>::new(),
        Vec::<usize>::new(),
        vec![Work::Enter(root)],
    );
    while let Some(w) = stack.pop() {
        let node = match w {
            Work::Enter(p) => match p {
                Proposition::Conjunction(cs) | Proposition::Disjunction(cs) if cs.len() >= 2 => {
                    stack.push(Work::Close(p, cs.len()));
                    stack.extend(cs.iter().rev().map(Work::Enter));
                    continue;
                }
                Proposition::Conjunction(_) | Proposition::Disjunction(_) => Node {
                    prop: p,
                    key: None,
                    children: Vec::new(),
                },
                Proposition::Implication {
                    premise,
                    conclusion,
                } => {
                    stack.push(Work::Close(p, 2));
                    stack.push(Work::Enter(conclusion));
                    stack.push(Work::Enter(premise));
                    continue;
                }
                _ => Node {
                    prop: p,
                    key: Some(t.intern_atom(p)),
                    children: Vec::new(),
                },
            },
            Work::Close(p, count) => {
                let children = done.split_off(done.len() - count);
                let key = children
                    .iter()
                    .map(|&c| nodes[c].key)
                    .collect::<Option<Vec<_>>>()
                    .map(|ks| {
                        let s = match p {
                            Proposition::Conjunction(_) => LogicalSyntax::Conjunction(ks),
                            Proposition::Disjunction(_) => LogicalSyntax::Disjunction(ks),
                            Proposition::Implication { .. } => {
                                LogicalSyntax::Implication(ks[0], ks[1])
                            }
                            _ => unreachable!(),
                        };
                        t.intern_logical(s)
                    });
                Node {
                    prop: p,
                    key,
                    children,
                }
            }
        };
        done.push(nodes.len());
        nodes.push(node);
    }
    assert_eq!(done.len(), 1);
    (nodes, done[0])
}

pub(super) fn denote(
    d: &mut Denotation,
    prop: &Proposition,
) -> Result<TermHandle, BoundedDenotationError> {
    if !matches!(
        prop,
        Proposition::Conjunction(_) | Proposition::Disjunction(_) | Proposition::Implication { .. }
    ) {
        if let Some(term) = d.denotations.interned_atom(prop) {
            return Ok(term);
        }
        let key = d.denotations.intern_atom(prop);
        let term = d.denote_leaf(prop)?;
        d.denotations.publish(Some(key), term);
        return Ok(term);
    }
    let (nodes, root) = prepare(&mut d.denotations, prop);
    let mut pending: Vec<(usize, usize, Vec<TermHandle>)> = Vec::new();
    let mut cur = root;
    'enter: loop {
        let node = &nodes[cur];
        let mut val = if let Some(term) = d.denotations.get(node.key) {
            term
        } else {
            match node.prop {
                Proposition::Conjunction(cs) if cs.len() < 2 => {
                    return Err(BoundedDenotationError::ProofEvidence(
                        ProofError::RuleConclusionMismatch("conjunction arity"),
                    ));
                }
                Proposition::Disjunction(cs) if cs.len() < 2 => {
                    return Err(BoundedDenotationError::ProofEvidence(
                        ProofError::RuleConclusionMismatch("disjunction arity"),
                    ));
                }
                Proposition::Conjunction(_)
                | Proposition::Disjunction(_)
                | Proposition::Implication { .. } => {
                    pending.push((cur, 1, Vec::with_capacity(node.children.len())));
                    cur = node.children[0];
                    continue 'enter;
                }
                _ => {
                    let term = d.denote_leaf(node.prop)?;
                    d.denotations.publish(node.key, term);
                    term
                }
            }
        };
        loop {
            let Some((idx, mut next, mut terms)) = pending.pop() else {
                return Ok(val);
            };
            terms.push(val);
            let node = &nodes[idx];
            if next < node.children.len() {
                cur = node.children[next];
                next += 1;
                pending.push((idx, next, terms));
                continue 'enter;
            }
            val = match node.prop {
                Proposition::Conjunction(_) => d.conjunction_terms(terms),
                Proposition::Disjunction(_) => d.disjunction_terms(terms),
                Proposition::Implication { .. } => d.pi(terms[0], terms[1]),
                _ => unreachable!(),
            };
            d.denotations.publish(node.key, val);
        }
    }
}
