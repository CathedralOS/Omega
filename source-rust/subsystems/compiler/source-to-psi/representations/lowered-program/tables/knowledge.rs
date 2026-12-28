// Support module for `tables`: stores per-machine `KnowledgeRow`s in a
// two-tier split — an immutable `Arc`-shared body prefix plus a per-phase
// mutable tail — so repeated inference phases keep stable dense `KnowledgeId`s
// without cloning static body facts.
use super::{KnowledgeId, NumericId, values::KnowledgeRow};
use std::sync::{Arc, OnceLock};

fn empty_knowledge_body() -> Arc<Vec<KnowledgeRow>> {
    static EMPTY: OnceLock<Arc<Vec<KnowledgeRow>>> = OnceLock::new();
    Arc::clone(EMPTY.get_or_init(|| Arc::new(Vec::new())))
}

#[derive(Debug, Clone, Default)]
pub struct MachineKnowledge {
    body: Option<Arc<Vec<KnowledgeRow>>>, // Frozen body facts once `share_body` runs; empty bodies share `empty_knowledge_body()`.
    phase: Vec<KnowledgeRow>, // Mutable facts before `share_body`, or contract/join facts appended afterward.
}

impl std::hash::Hash for MachineKnowledge {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.len().hash(state);
        for row in self.values() {
            row.hash(state);
        }
    }
}

impl MachineKnowledge {
    fn body(&self) -> &[KnowledgeRow] {
        self.body.as_deref().map(Vec::as_slice).unwrap_or_default()
    }

    pub fn share_body(&mut self) {
        assert!(self.body.is_none(), "machine body facts already published");
        let mut body = std::mem::take(&mut self.phase);
        if body.is_empty() {
            self.body = Some(empty_knowledge_body());
        } else {
            let body_row_count = body.len();
            let cap = body.capacity();
            if cap >= 16 && cap > body_row_count + body_row_count / 8 {
                body.shrink_to_fit();
            }
            self.body = Some(Arc::new(body));
        }
    }

    pub(super) fn rehome_compact(&mut self) {
        if self.phase.is_empty() {
            if self.phase.capacity() != 0 {
                self.phase = Vec::new();
            }
        } else {
            let mut moved = Vec::with_capacity(self.phase.len());
            moved.append(&mut self.phase);
            self.phase = moved;
        }
        if let Some(body) = &mut self.body {
            if body.is_empty() {
                *body = empty_knowledge_body();
            } else if Arc::strong_count(body) == 1 {
                let taken = std::mem::replace(body, empty_knowledge_body());
                let mut owned = match Arc::try_unwrap(taken) {
                    Ok(owned) => owned,
                    Err(still_shared) => (*still_shared).clone(),
                };
                let mut moved = Vec::with_capacity(owned.len());
                moved.append(&mut owned);
                *body = Arc::new(moved);
            }
        }
    }

    /// Facts added since this machine's immutable body facts were shared.
    pub fn contract_and_join_rows(&self) -> Option<&[KnowledgeRow]> {
        self.body.as_ref().map(|_| self.phase.as_slice())
    }

    pub fn len(&self) -> usize {
        self.body().len() + self.phase.len()
    }
    pub fn is_empty(&self) -> bool {
        self.body().is_empty() && self.phase.is_empty()
    }

    pub fn push(&mut self, row: KnowledgeRow) -> KnowledgeId {
        self.phase.push(row);
        KnowledgeId::new(self.len() as u64).expect("issued row identities are nonzero")
    }

    pub fn truncate(&mut self, len: usize) {
        let prefix = self.body().len();
        if len >= prefix {
            self.phase.truncate(len - prefix);
        }
    }

    pub fn values(&self) -> impl DoubleEndedIterator<Item = &KnowledgeRow> {
        self.body().iter().chain(&self.phase)
    }

    pub fn iter(&self) -> impl Iterator<Item = (KnowledgeId, &KnowledgeRow)> {
        self.values().enumerate().map(|(row_index, row)| {
            (
                KnowledgeId::new(row_index as u64 + 1).expect("dense row"),
                row,
            )
        })
    }

    pub fn get(&self, id: KnowledgeId) -> Option<&KnowledgeRow> {
        let position = usize::try_from(id.get() - 1).ok()?;
        let base = self.body();
        if position < base.len() {
            base.get(position)
        } else {
            self.phase.get(position - base.len())
        }
    }

    pub fn get_mut(&mut self, id: KnowledgeId) -> Option<&mut KnowledgeRow> {
        let position = usize::try_from(id.get() - 1).ok()?;
        let prefix = self.body().len();
        if position < prefix {
            Arc::make_mut(self.body.as_mut()?).get_mut(position)
        } else {
            self.phase.get_mut(position - prefix)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::values::{Justification, KnowledgeRow};
    use crate::{MachinePropositions, ProgramPoint};
    use semantic_vocabulary::{BlockId, Proposition};

    fn sample_row() -> KnowledgeRow {
        let proposition = MachinePropositions::default().intern(Proposition::Truth);
        KnowledgeRow {
            proposition,
            available_from: ProgramPoint::BlockEntry(BlockId::new(1).unwrap()),
            justification: Justification::EntryRequirement { clause: 0 },
            premises: Vec::new(),
        }
    }

    #[test]
    fn empty_shared_bodies_reuse_singleton_and_phase_appends_keep_dense_ids() {
        let mut a = MachineKnowledge::default();
        let mut b = MachineKnowledge::default();
        a.share_body();
        b.share_body();
        assert!(Arc::ptr_eq(
            a.body.as_ref().unwrap(),
            b.body.as_ref().unwrap()
        ));
        let row = sample_row();
        let id = a.push(row.clone());
        assert_eq!(id.get(), 1);
        assert_eq!(a.contract_and_join_rows().map(<[_]>::len), Some(1));
        assert_eq!(a.get(id), Some(&row));
    }
}
