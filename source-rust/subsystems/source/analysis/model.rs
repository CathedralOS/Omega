#[derive(Debug, Clone, Copy, PartialEq, Eq)]
/// Absolute sizes are bytes. Percentages are integers in 0..=100.
pub struct Config {
    pub padding: bool,
    pub sparse: bool,
    pub allocations: bool,
    pub min_padding: u32,
    pub min_padding_percent: u32,
    pub min_element_size: u32,
    pub max_access_percent: u32,
    pub min_allocation: u64,
}

impl Default for Config {
    fn default() -> Self {
        Self {
            padding: true,
            sparse: true,
            allocations: true,
            min_padding: 16,
            min_padding_percent: 20,
            min_element_size: 64,
            max_access_percent: 25,
            min_allocation: 0,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
/// Findings in display order. Counts cover the selected product, including dependencies.
pub struct Report {
    pub target: String,
    pub config: Config,
    pub types: u64,
    pub machines: u64,
    /// Cyclic components inspected. Zero when both loop rules are disabled.
    pub cycles: u64,
    pub source_lines: Option<u64>,
    pub duplicates: u64,
    pub findings: Vec<Finding>,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
/// Logical filename with one-based line and Unicode scalar column.
pub struct Location {
    pub path: String,
    pub line: u32,
    pub column: u32,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Finding {
    /// Structural type ID for padding, machine ID for the two cycle rules.
    pub subject_id: u64,
    pub subject: String,
    pub location: Option<Location>,
    pub observation: Confidence,
    pub advice: Confidence,
    pub evidence: Evidence,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Confidence {
    Established,
    Opportunity,
    Heuristic,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum Evidence {
    Padding(Padding),
    Sparse(Sparse),
    Allocation(Allocation),
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Padding {
    pub size: u32,
    pub alignment: u32,
    pub storage: u32,
    pub interior: u32,
    pub trailing: u32,
    pub alternative: u32,
    pub fields: Vec<Field>,
    /// Candidate permutation of zero-based indices into the live fields.
    pub order: Vec<u32>,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Field {
    pub name: String,
    pub offset: u32,
    pub size: u32,
    pub alignment: u32,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Sparse {
    pub element: u64,
    pub name: String,
    /// Smallest block ID in this cyclic component, not necessarily its entry.
    pub cycle: u64,
    pub element_size: u32,
    pub accessed_bytes: u32,
    pub fields: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Allocation {
    /// Upper bound on visits to the caller site per containing machine invocation.
    pub max_visits: Option<u64>,
    pub block: u64,
    pub operation: u64,
    /// Smallest block ID in this cyclic component, not necessarily its entry.
    pub cycle: u64,
    pub kind: AllocationKind,
    pub requested: Option<u64>,
    pub bound: Option<u64>,
    pub via: Option<String>,
    pub lifetime: Lifetime,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum AllocationKind {
    Activation,
    Bump,
    CollectionGrowth,
    VirtualMemory,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Lifetime {
    Iteration,
    Carried,
    Call,
    Activation,
    Unknown,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Rule {
    Padding,
    Sparse,
    Allocation,
}

impl Rule {
    pub const ALL: [Self; 3] = [Self::Padding, Self::Sparse, Self::Allocation];

    pub const fn id(self) -> &'static str {
        match self {
            Self::Padding => "layout.padding",
            Self::Sparse => "access.sparse_fields",
            Self::Allocation => "allocation.in_loop",
        }
    }
    pub fn selected(self, config: &Config) -> bool {
        match self {
            Self::Padding => config.padding,
            Self::Sparse => config.sparse,
            Self::Allocation => config.allocations,
        }
    }
}

impl Finding {
    pub fn rule(&self) -> Rule {
        match self.evidence {
            Evidence::Padding(_) => Rule::Padding,
            Evidence::Sparse(_) => Rule::Sparse,
            Evidence::Allocation(_) => Rule::Allocation,
        }
    }

    // Only compare like quantities within a rule. Allocation sites with unknown
    // frequency stay in source order instead of guessing their total cost.
    pub(crate) fn order(&self) -> (Rule, std::cmp::Reverse<u32>, &Option<Location>) {
        let bytes = match &self.evidence {
            Evidence::Padding(row) => row.size.saturating_sub(row.alternative),
            Evidence::Sparse(row) => row.element_size.saturating_sub(row.accessed_bytes),
            Evidence::Allocation(_) => 0,
        };
        (self.rule(), std::cmp::Reverse(bytes), &self.location)
    }
}
