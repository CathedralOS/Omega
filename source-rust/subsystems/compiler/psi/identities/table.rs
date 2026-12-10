use super::private_inputs::InvocationPrivateInputs;
use semantic_vocabulary::{InvocationSite, MachineId, ObligationId, Proposition};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub struct TerminalIdentityIndex(pub u32);

impl Default for TerminalIdentityIndex {
    fn default() -> Self {
        Self::ABSENT
    }
}

impl TerminalIdentityIndex {
    pub const ABSENT: Self = Self(0);

    pub const fn is_absent(self) -> bool {
        self.0 == Self::ABSENT.0
    }
}

#[derive(Debug, Clone, Eq)]
pub struct TerminalIdentityTable {
    entries: Vec<String>,
    invocation: Option<InvocationCodeScope>,
    invocation_local: Vec<TerminalIdentityIndex>,
    private_inputs: Option<std::sync::Arc<InvocationPrivateInputs>>,
    private_results: Option<std::sync::Arc<[super::InvocationPrivateResult]>>,
    positions: std::collections::HashMap<String, u32>,
}

impl PartialEq for TerminalIdentityTable {
    fn eq(&self, other: &Self) -> bool {
        self.entries == other.entries
            && self.invocation == other.invocation
            && self.invocation_local == other.invocation_local
            && self.private_inputs == other.private_inputs
            && self.private_results == other.private_results
    }
}

#[derive(Debug, Clone)]
pub struct InvocationCodeScope(std::sync::Arc<()>);

impl PartialEq for InvocationCodeScope {
    fn eq(&self, other: &Self) -> bool {
        std::sync::Arc::ptr_eq(&self.0, &other.0)
    }
}
impl Eq for InvocationCodeScope {}

impl Default for TerminalIdentityTable {
    fn default() -> Self {
        Self {
            entries: vec![String::new()],
            invocation: None,
            invocation_local: Vec::new(),
            private_inputs: None,
            private_results: None,
            positions: [(String::new(), 0)].into_iter().collect(),
        }
    }
}

impl TerminalIdentityTable {
    pub fn same_invocation_declaration(
        &self,
        identity: TerminalIdentityIndex,
        other: &Self,
        other_identity: TerminalIdentityIndex,
    ) -> bool {
        self.is_invocation_local(identity)
            && other.is_invocation_local(other_identity)
            && self.text(identity) == other.text(other_identity)
            && self
                .invocation
                .as_ref()
                .zip(other.invocation.as_ref())
                .is_some_and(|(left, right)| left == right)
    }

    /// The checker inferred this input from arrivals in this accepted invocation.
    pub fn inferred_input_clause(&self, callee: MachineId, clause: usize) -> bool {
        self.private_inputs
            .as_ref()
            .is_some_and(|inputs| inputs.clause(callee, clause).is_some())
    }

    pub fn matches_inferred_input_clause(
        &self,
        callee: MachineId,
        clause: usize,
        predicate: &Proposition,
    ) -> bool {
        self.private_inputs
            .as_ref()
            .and_then(|inputs| inputs.clause(callee, clause))
            == Some(predicate)
    }

    /// This exact call proved the inferred input when the checker discharged the invocation.
    pub fn proved_inferred_input(
        &self,
        caller: MachineId,
        site: InvocationSite,
        callee: MachineId,
        clause: usize,
        obligation: ObligationId,
    ) -> bool {
        self.private_inputs
            .as_ref()
            .is_some_and(|inputs| inputs.proved(caller, site, callee, clause, obligation))
    }

    /// The invocation checker established this inferred guarantee at the actual
    /// normal exits of this machine. Portable programs replay their own evidence.
    pub fn proved_private_result(&self, machine: &crate::TerminalMachine, ordinal: usize) -> bool {
        let Ok(index) = u32::try_from(ordinal) else {
            return false;
        };
        let Some(results) = &self.private_results else {
            return false;
        };
        results
            .binary_search_by_key(&(machine.id, index), |row| (row.machine, row.ordinal))
            .is_ok_and(|index| results[index].matches(machine, ordinal))
    }

    #[doc(hidden)]
    pub fn retain_checked_private_results(
        &mut self,
        mut rows: Vec<super::InvocationPrivateResult>,
    ) -> Result<(), &'static str> {
        if self.invocation.is_none() || self.private_results.is_some() {
            return Err("private result receipts require fresh invocation identities");
        }
        rows.sort_unstable_by_key(|row| (row.machine, row.ordinal));
        if rows
            .windows(2)
            .any(|pair| (pair[0].machine, pair[0].ordinal) == (pair[1].machine, pair[1].ordinal))
        {
            return Err("an inferred result has competing checked origins");
        }
        if !rows.is_empty() {
            self.private_results = Some(rows.into());
        }
        Ok(())
    }

    #[doc(hidden)]
    pub fn retain_checked_private_inputs(
        &mut self,
        inputs: InvocationPrivateInputs,
    ) -> Result<(), &'static str> {
        if self.invocation.is_none() || self.private_inputs.is_some() {
            return Err("private input receipts require their fresh invocation identities");
        }
        if !inputs.is_empty() {
            self.private_inputs = Some(std::sync::Arc::new(inputs));
        }
        Ok(())
    }

    pub fn is_invocation_local(&self, identity: TerminalIdentityIndex) -> bool {
        self.invocation_local.contains(&identity)
    }

    pub fn invocation_scope(&self) -> Option<&InvocationCodeScope> {
        self.invocation.as_ref()
    }

    pub fn invocation_local_entries(&self) -> &[TerminalIdentityIndex] {
        &self.invocation_local
    }

    pub fn entries(&self) -> &[String] {
        &self.entries
    }

    pub fn index_of(&self, text: &str) -> Option<TerminalIdentityIndex> {
        self.positions.get(text).copied().map(TerminalIdentityIndex)
    }

    pub fn text(&self, index: TerminalIdentityIndex) -> Option<&str> {
        self.entries.get(index.0 as usize).map(String::as_str)
    }

    pub fn into_builder(self) -> TerminalIdentityTableBuilder {
        TerminalIdentityTableBuilder { table: self }
    }
}

#[derive(Debug, Default)]
pub struct TerminalIdentityTableBuilder {
    table: TerminalIdentityTable,
}

impl TerminalIdentityTableBuilder {
    pub fn for_invocation() -> Self {
        Self {
            table: TerminalIdentityTable {
                invocation: Some(InvocationCodeScope(std::sync::Arc::new(()))),
                ..TerminalIdentityTable::default()
            },
        }
    }

    pub fn is_invocation_scoped(&self) -> bool {
        self.table.invocation.is_some()
    }

    pub fn intern_invocation_local(
        &mut self,
        coordinate: &str,
    ) -> Result<TerminalIdentityIndex, &'static str> {
        if self.table.invocation.is_none() {
            return Err(
                "portable Terminal identities cannot contain invocation-local declarations",
            );
        }
        if let Some(identity) = self.index_of(coordinate) {
            if !self.table.invocation_local.contains(&identity) {
                return Err("invocation-local coordinate collides with a portable identity");
            }
            return Ok(identity);
        }
        let identity = self.intern(coordinate);
        self.table.invocation_local.push(identity);
        Ok(identity)
    }

    pub fn intern(&mut self, text: &str) -> TerminalIdentityIndex {
        if let Some(&position) = self.table.positions.get(text) {
            return TerminalIdentityIndex(position);
        }
        let position = u32::try_from(self.table.entries.len())
            .expect("terminal identity table overflowed u32 entries");
        self.table.positions.insert(text.to_owned(), position);
        self.table.entries.push(text.to_owned());
        TerminalIdentityIndex(position)
    }

    pub fn index_of(&self, text: &str) -> Option<TerminalIdentityIndex> {
        self.table.index_of(text)
    }

    pub fn text(&self, index: TerminalIdentityIndex) -> Option<&str> {
        self.table.text(index)
    }

    pub fn as_table(&self) -> &TerminalIdentityTable {
        &self.table
    }

    pub fn snapshot(&self) -> TerminalIdentityTable {
        self.table.clone()
    }

    pub fn build(self) -> TerminalIdentityTable {
        self.table
    }
}

impl From<Vec<String>> for TerminalIdentityTable {
    fn from(entries: Vec<String>) -> Self {
        let positions = entries
            .iter()
            .enumerate()
            .map(|(position, entry)| (entry.clone(), position as u32))
            .collect();
        Self {
            entries,
            invocation: None,
            invocation_local: Vec::new(),
            private_inputs: None,
            private_results: None,
            positions,
        }
    }
}

impl record_storage::Record for TerminalIdentityTable {
    fn write(
        &self,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        if self.invocation.is_some() || !self.invocation_local.is_empty() {
            return Err(output.error("invocation-local identity cannot leave its retained owner"));
        }
        self.entries.write(output)
    }
    fn read<Context>(
        input: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        let entries = Vec::<String>::read(input)?;
        if entries.first().is_none_or(|entry| !entry.is_empty()) {
            return Err(input.error("identity table has no absent entry"));
        }
        let mut positions = std::collections::HashMap::with_capacity(entries.len());
        positions.insert(String::new(), 0);
        for (ordinal, entry) in entries.iter().enumerate().skip(1) {
            let Ok(position) = u32::try_from(ordinal) else {
                return Err(input.error("terminal identity table overflowed u32 entries"));
            };
            if positions.insert(entry.clone(), position).is_some() {
                return Err(input.error("identity table repeats an entry or has an empty identity"));
            }
        }
        Ok(Self {
            entries,
            invocation: None,
            invocation_local: Vec::new(),
            private_inputs: None,
            private_results: None,
            positions,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn positions_stay_consistent_across_builder_roundtrips_and_from_vec() {
        let mut builder = TerminalIdentityTableBuilder::default();
        assert_eq!(
            builder.as_table().index_of(""),
            Some(TerminalIdentityIndex::ABSENT)
        );
        let alpha = builder.intern("pkg::alpha");
        let beta = builder.intern("pkg::beta");
        assert_eq!(builder.intern("pkg::alpha"), alpha);
        assert_eq!(builder.as_table().index_of("pkg::alpha"), Some(alpha));
        assert_eq!(builder.as_table().index_of("pkg::beta"), Some(beta));
        assert_eq!(builder.as_table().index_of("pkg::missing"), None);

        let snapshot = builder.snapshot();
        assert_eq!(snapshot.index_of("pkg::beta"), Some(beta));

        let table = builder.build();
        assert_eq!(table, snapshot);

        let mut resumed = table.into_builder();
        let gamma = resumed.intern("pkg::gamma");
        assert_eq!(resumed.index_of("pkg::alpha"), Some(alpha));
        assert_eq!(resumed.index_of("pkg::gamma"), Some(gamma));

        let from_vec = TerminalIdentityTable::from(vec![
            String::new(),
            "pkg::alpha".to_owned(),
            "pkg::beta".to_owned(),
        ]);
        assert_eq!(from_vec, snapshot);
        assert_eq!(from_vec.index_of("pkg::alpha"), Some(alpha));
        assert_eq!(from_vec.index_of("pkg::beta"), Some(beta));
    }
}
