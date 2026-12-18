// Data model and display-ordering rules for analysis configuration, reports, and per-rule evidence.

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
/// Absolute sizes are bytes. Percentages are integers in 0..=100.
pub struct Config {
    // Rule toggles — at least one must be enabled (checked by Config::validate).
    pub padding: bool,
    pub sparse: bool,
    pub allocations: bool,
    // Per-rule thresholds.
    pub min_padding: u32, // Minimum byte savings to report a padding finding.
    pub min_padding_percent: u32, // 0..=100; savings must be at least this % of record size.
    pub min_element_size: u32, // Records smaller than this (bytes) are skipped by sparse-access.
    pub max_access_percent: u32, // 0..=100; sparse-access fires only at or below this % touched.
    pub min_allocation: u64, // 0 allows unknown-size requests; > 0 requires a literal size.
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
    pub duplicates: u64, // Findings dropped during cross-entry deduplication.
    pub findings: Vec<Finding>,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
/// Logical filename with one-based line and Unicode scalar column.
pub struct Location {
    pub path: String,
    pub line: u32,   // One-based; 0 is rejected on the wire.
    pub column: u32, // One-based Unicode scalar offset; 0 is rejected on the wire.
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Finding {
    /// Structural type ID for padding, machine ID for the two cycle rules.
    pub subject_id: u64, // Non-zero semantic ID; kind is determined by `self.rule()`.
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
    pub size: u32, // Current native record size in bytes (storage + interior + trailing).
    pub alignment: u32, // Non-zero native record alignment in bytes.
    pub storage: u32, // Sum of live field sizes in bytes.
    pub interior: u32, // Padding bytes inserted between fields.
    pub trailing: u32, // Padding bytes after the last field to meet `alignment`.
    pub alternative: u32, // Size achieved by `order`; strictly in `storage..size`.
    pub fields: Vec<Field>,
    /// Candidate permutation of zero-based indices into the live fields.
    pub order: Vec<u32>, // Permutation of `0..fields.len()`.
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Field {
    pub name: String,
    pub offset: u32,
    pub size: u32,
    pub alignment: u32, // Non-zero native field alignment in bytes.
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Sparse {
    pub element: u64, // Non-zero StructuralTypeId of the record element.
    pub name: String,
    // :CycleKey — `control_cycle_members` returns each cyclic component sorted
    // by `BlockId`, so `cycle[0]` is a stable key for the component even though
    // it is not necessarily the loop entry block.
    /// Smallest block ID in this cyclic component, not necessarily its entry.
    pub cycle: u64,
    pub element_size: u32,
    pub accessed_bytes: u32, // Strictly in `1..element_size`.
    pub fields: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Allocation {
    /// Upper bound on visits to the caller site per containing machine invocation.
    pub max_visits: Option<u64>, // Never `Some(0)`; `None` when rankings are unchecked or unbounded.
    pub block: u64,     // Non-zero BlockId of the requesting operation.
    pub operation: u64, // Non-zero OperationId of the requesting operation.
    /// Smallest block ID in this cyclic component, not necessarily its entry.
    pub cycle: u64, // :CycleKey
    pub kind: AllocationKind,
    pub requested: Option<u64>, // Literal byte request when known; never `Some(0)`.
    pub bound: Option<u64>,     // Present and non-zero iff `kind == AllocationKind::Activation`.
    pub via: Option<String>,    // Callee or library path; required for `Call` and non-`Activation`.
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
