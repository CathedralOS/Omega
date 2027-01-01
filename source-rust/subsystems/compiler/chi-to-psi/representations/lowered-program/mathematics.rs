// Defines `MathematicalSignature`, operand law classification, and proof-script records for one compilation's kernel signature in the `lowered_program` crate.

use mathematical_kernel::{
    Declaration, Level, PlainData, QuotientFamily, Term, TermArena, TermHandle,
};
use semantic_vocabulary::PackageKeyIdentity;
use source_text::SourceSpan;
use symbols::SymbolHandle;

/// Input identity for a Build-selected named mathematical export root
/// (`Build::export_mathematics::<definition>(builder)`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MathematicalExportSelection {
    pub symbol: SymbolHandle,
    pub package_identity: Option<PackageKeyIdentity>,
    pub module_path: Box<str>,
    pub canonical_name: Box<str>,
    pub source_content_digest: [u8; 32],
}

/// Stage 05 lowered record binding one Build-selected named mathematical export
/// root to its declaration slot in [`MathematicalSignature::declarations`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SelectedMathematicalExport {
    pub symbol: SymbolHandle,
    pub declaration_index: usize,
    pub package_identity: Option<PackageKeyIdentity>,
    pub module_path: Box<str>,
    pub canonical_name: Box<str>,
    pub source_content_digest: [u8; 32],
}

/// Identifies one of the 7 primitive set-quotient scheme assumptions in
/// `mathematical_kernel::QuotientScheme`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum QuotientSchemeAssumption {
    Quotient,
    Project,
    Set,
    Sound,
    Effective,
    Elim,
    Beta,
}

impl QuotientSchemeAssumption {
    pub const fn canonical_name(self) -> &'static str {
        match self {
            Self::Quotient => "quotient_scheme::quotient",
            Self::Project => "quotient_scheme::project",
            Self::Set => "quotient_scheme::set",
            Self::Sound => "quotient_scheme::sound",
            Self::Effective => "quotient_scheme::effective",
            Self::Elim => "quotient_scheme::elim",
            Self::Beta => "quotient_scheme::beta",
        }
    }
}

/// Exact trust identity for an explicit mathematical assumption in a checked
/// export's assumption closure (`wiki/spec/proofs/mathematical_bindings.md`,
/// `wiki/spec/terminal-psi/product.md#named-mathematical-exports`).
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum AssumptionIdentity {
    /// Source `boundary let` assumption bound to its package, module,
    /// canonical declaration name, and checked source content digest.
    Declared {
        package_identity: Option<PackageKeyIdentity>,
        module_path: Box<str>,
        canonical_name: Box<str>,
        source_content_digest: [u8; 32],
    },
    /// Primitive assumption of the built-in set-quotient scheme.
    QuotientScheme(QuotientSchemeAssumption),
}

/// One explicit kernel assumption in a compacted exported signature paired with
/// its compacted declaration index and exact trust identity.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExportedAssumptionRow {
    pub declaration_index: u32,
    pub identity: AssumptionIdentity,
}

/// One checked, Build-selected named mathematical export root bound to its
/// declaration slot in [`CheckedNamedMathematicalExports::declarations`] and
/// its exact conversion-independent assumption closure.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExportedMathematicalRoot {
    pub package_identity: Option<PackageKeyIdentity>,
    pub module_path: Box<str>,
    pub canonical_name: Box<str>,
    pub source_content_digest: [u8; 32],
    pub declaration_index: u32,
    pub assumption_closure: Box<[ExportedAssumptionRow]>,
}

/// Stage 06 checked payload for named mathematical exports, holding ONE
/// compacted, dependency-ordered shared `PSICORE\0` signature (`arena` +
/// `declarations`), every reachable assumption's exact trust identity, and the
/// canonically sorted exported roots ready for Wave 19C `PSIART\0\0` wire
/// encoding (`wiki/spec/terminal-psi/product.md#named-mathematical-exports`).
#[derive(Debug, Clone)]
pub struct CheckedNamedMathematicalExports {
    pub arena: TermArena,
    pub declarations: Box<[Declaration]>,
    pub assumptions: Box<[ExportedAssumptionRow]>,
    pub roots: Box<[ExportedMathematicalRoot]>,
}

#[derive(Debug, Clone, Default)]
pub struct MathematicalSignature {
    pub arena: TermArena,
    /// In dependency order: a declaration refers only to earlier ones.
    pub declarations: Vec<Declaration>,
    /// What each declaration is, by the same index.
    pub entries: Vec<SignatureEntry>,
    /// Written applications in named definitions. Never encoded in evidence.
    pub argument_sources: ArgumentSources,
    pub laws: Vec<Law>,
    /// Commutativity, associativity, and distributivity laws in declaration order.
    /// A proof may use only laws declared before its own.
    pub licenses: Vec<OperandLicense>,
    /// Positions of the integer vocabulary declarations for integer-indexed data.
    pub integers: Option<IntegerPositions>,
    /// Positions of the set-quotient scheme declarations, when declared.
    pub quotients: Option<mathematical_kernel::QuotientScheme>,
    /// Value-indexed data declarations built for the kernel, indexed by laws.
    pub families: Vec<mathematical_kernel::DeclaredIndexedData>,
    /// Shared `Identity` tables for generic check forms with const record
    /// parameters: trait operation types, operations, and laws. Stage 06 checks
    /// each table once and starts every `Identity` proof check from it.
    pub identities: Vec<IdentityTable>,
    /// Build-selected named mathematical export roots bound to their
    /// declaration slots in `declarations`. Empty when the Build selected no
    /// mathematical exports (zero-overhead fast path in Stage 06).
    pub selected_exports: Box<[SelectedMathematicalExport]>,
    /// Exact trust identities for `SignatureEntryKind::Assumption` declarations,
    /// sorted by ascending declaration index in `declarations`.
    pub assumption_identities: Box<[(u32, AssumptionIdentity)]>,
}

impl MathematicalSignature {
    /// Ensures the 20-declaration set-quotient scheme is declared in this
    /// signature at its allocated position, regardless of what prior theories
    /// or definitions already occupy earlier slots.
    pub fn ensure_quotient_scheme(&mut self) -> Option<mathematical_kernel::QuotientScheme> {
        if let Some(scheme) = self.quotients {
            return Some(scheme);
        }
        let scheme =
            mathematical_kernel::QuotientScheme::declare(&mut self.arena, &mut self.declarations)?;
        self.entries
            .reserve(mathematical_kernel::QuotientScheme::COUNT as usize);
        for _ in 0..mathematical_kernel::QuotientScheme::COUNT {
            self.entries.push(SignatureEntry {
                kind: SignatureEntryKind::Scheme,
                name: Box::from("quotient"),
            });
        }
        self.quotients = Some(scheme);
        Some(scheme)
    }

    /// Reconstructs the exact `QuotientFamily` stored on a
    /// `SignatureEntryKind::Quotient` entry without re-deriving levels or
    /// relation terms.
    pub fn quotient_family_for(&mut self, entry_index: u32) -> Option<QuotientFamily> {
        let scheme = self.quotients?;
        let SignatureEntryKind::Quotient {
            carrier,
            relation_term,
            ref levels,
            ..
        } = self.entries.get(entry_index as usize)?.kind
        else {
            return None;
        };
        let levels = levels.clone();
        let carrier_ty = self.arena.insert(Term::Constant {
            declaration: carrier,
            levels: Vec::new(),
        });
        Some(QuotientFamily {
            scheme,
            levels,
            carrier: carrier_ty,
            relation: relation_term,
        })
    }
}

/// A scope is a link to its innermost binder. Sharing prefixes avoids
/// copying an entire telescope per application. Anonymous arrows count too.
#[derive(Debug, Clone, Default)]
pub struct ArgumentSources {
    pub binders: Vec<ArgumentBinder>,
    pub sites: Vec<ArgumentSite>,
}

#[derive(Debug, Clone)]
pub struct ArgumentBinder {
    pub domain: TermHandle,
    pub parent: Option<usize>,
    pub name: Option<Box<str>>,
}

#[derive(Debug, Clone)]
pub struct ArgumentSite {
    pub declaration: usize,
    pub application: TermHandle,
    pub scope: Option<usize>,
    pub position: usize,
    pub span: SourceSpan,
}

/// Shared `Identity` table for one generic check form.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct IdentityTable {
    /// `(declaration_index, form_index)` inside `PreparedCompilation::forms`.
    pub form: (u32, u32),
    /// Const record parameters supplying trait operations for this form.
    pub suppliers: Vec<symbols::SymbolHandle>,
    /// Types named by this form's operations and laws.
    pub carriers: Vec<semantic_vocabulary::ClauseCarrier>,
    pub operations: Vec<IdentityOperation>,
    pub laws: Vec<IdentityLaw>,
}

/// A trait operation, as a function from its domains to its result.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct IdentityOperation {
    pub declaration: semantic_vocabulary::ClauseDeclaration,
    pub domains: Vec<semantic_vocabulary::ClauseCarrier>,
    pub result: semantic_vocabulary::ClauseCarrier,
}

/// One `ensures` equality on a law requirement of a const record parameter.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct IdentityLaw {
    /// Requirement machine ID in this form's module.
    pub instance: semantic_vocabulary::MachineId,
    /// Index of this `ensures` clause on that machine.
    pub clause: u32,
    /// Const record parameter (supplier) whose trait declares this law.
    pub supplier: Option<symbols::SymbolHandle>,
    /// Formal types, structural formals first then scalar, in citation order.
    pub formals: Vec<semantic_vocabulary::ClauseCarrier>,
    /// Equality statement with formal `k` as `ClauseOperand::Formal(k)`.
    pub statement: semantic_vocabulary::ClauseIdentity,
}

/// The declarations of the integer vocabulary, by position.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct IntegerPositions {
    pub carrier: u32,
    pub less_than: u32,
    pub less_or_equal: u32,
    pub add: u32,
    pub subtract: u32,
    pub multiply: u32,
    pub numeral_zero: u32,
    pub numeral_double: u32,
    pub numeral_odd: u32,
    pub numeral_negate: u32,
}

/// What a law says about the operands of one binary operation.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum OperandLaw {
    /// `op(x, y) = op(y, x)`.
    Commutes,
    /// `op(op(x, y), z) = op(x, op(y, z))`, or the same equality with its
    /// sides exchanged when `left_nested_first` is false.
    Associates { left_nested_first: bool },
    /// `op` distributes over the operation at entry `over`: from the left,
    /// `op(x, over(y, z)) = over(op(x, y), op(x, z))`; from the right,
    /// `op(over(x, y), z) = over(op(x, z), op(y, z))`. When `product_first`
    /// is false the statement has its sides exchanged.
    Distributes {
        over: u32,
        from_left: bool,
        product_first: bool,
    },
}

/// Trait-licensed rearrangement law for an operation in the same trait
/// application (for distributivity, both operations must satisfy requirements
/// of that application). Merely matching the equation shape is not enough.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct OperandLicense {
    /// The entry of the operation.
    pub operation: u32,
    /// The entry of the law's statement.
    pub statement: u32,
    pub law: OperandLaw,
}

/// Classifies a closed statement as commutativity, associativity, or
/// distributivity over formals of one type. Stage 05 uses this to order
/// requirement reads and record operand licenses.
pub fn operand_law(arena: &TermArena, statement: TermHandle) -> Option<(u32, OperandLaw)> {
    let mut body = statement;
    let mut formals = [statement; 3];
    let mut formal_count = 0usize;
    while let Term::Pi { domain, codomain } = arena.get(body) {
        if formal_count == formals.len() {
            return None;
        }
        formals[formal_count] = domain;
        formal_count += 1;
        body = codomain;
    }
    if formal_count < 2 {
        return None;
    }
    let Term::Id { ty, left, right } = arena.get(body) else {
        return None;
    };
    if formals[..formal_count]
        .iter()
        .any(|&formal| formal != ty && !arena.structurally_equal(formal, ty))
    {
        return None;
    }
    let applied = |term| {
        let Term::Apply {
            function,
            argument: second,
        } = arena.get(term)
        else {
            return None;
        };
        let Term::Apply {
            function: head,
            argument: first,
        } = arena.get(function)
        else {
            return None;
        };
        match arena.get(head) {
            Term::Constant { declaration, .. } => Some((declaration, first, second)),
            Term::Dummy
            | Term::Variable(_)
            | Term::Sort(_)
            | Term::Pi { .. }
            | Term::Lambda { .. }
            | Term::Apply { .. }
            | Term::Sigma { .. }
            | Term::Pair { .. }
            | Term::Fst { .. }
            | Term::Snd { .. }
            | Term::Two
            | Term::TwoZero
            | Term::TwoOne
            | Term::CaseTwo { .. }
            | Term::Id { .. }
            | Term::Refl { .. }
            | Term::IdEliminate { .. }
            | Term::Empty
            | Term::EmptyEliminate { .. }
            | Term::Squash { .. }
            | Term::SquashIntro { .. }
            | Term::SquashEliminate { .. }
            | Term::Box { .. }
            | Term::BoxIntro { .. }
            | Term::BoxEliminate { .. } => None,
        }
    };
    let is = |term, index| arena.get(term) == Term::Variable(index);
    // `op(first, second)` over two formals, for a given operation.
    let over_formals = |term, operation, first, second| {
        applied(term).is_some_and(|(head, first_arg, second_arg)| {
            head == operation && is(first_arg, first) && is(second_arg, second)
        })
    };
    // A product of a formal and a sum of two formals, and the sum of the two
    // products it expands to, under two different operations. De Bruijn indices
    // count distance from the `Id` body: for 3 formals `(x, y, z)`, `x` is 2,
    // `y` is 1, `z` is 0; `inner == outer` is rejected so self-distributivity
    // is not misclassified as distribution over a second operation.
    let distribution = |product, sum| -> Option<(u32, u32, bool)> {
        let (outer, first, second) = applied(product)?;
        let (inner, first_term, second_term) = applied(sum)?;
        if inner == outer {
            return None;
        }
        if is(first, 2)
            && over_formals(second, inner, 1, 0)
            && over_formals(first_term, outer, 2, 1)
            && over_formals(second_term, outer, 2, 0)
        {
            return Some((outer, inner, true));
        }
        if over_formals(first, inner, 2, 1)
            && is(second, 0)
            && over_formals(first_term, outer, 2, 0)
            && over_formals(second_term, outer, 1, 0)
        {
            return Some((outer, inner, false));
        }
        None
    };
    if formal_count == 3 {
        for (product, sum, product_first) in [(left, right, true), (right, left, false)] {
            if let Some((outer, over, from_left)) = distribution(product, sum) {
                return Some((
                    outer,
                    OperandLaw::Distributes {
                        over,
                        from_left,
                        product_first,
                    },
                ));
            }
        }
    }
    let (operation, ..) = applied(left)?;
    // `op(first, second)` over two formals, by their distance from the body.
    let pair = |term, first, second| {
        applied(term).is_some_and(|(head, first_arg, second_arg)| {
            head == operation && is(first_arg, first) && is(second_arg, second)
        })
    };
    let law = match formal_count {
        2 if pair(left, 1, 0) && pair(right, 0, 1) => OperandLaw::Commutes,
        3 => {
            let left_nested = |term| {
                applied(term).is_some_and(|(head, inner, last)| {
                    head == operation && is(last, 0) && pair(inner, 2, 1)
                })
            };
            let right_nested = |term| {
                applied(term).is_some_and(|(head, first, inner)| {
                    head == operation && is(first, 2) && pair(inner, 1, 0)
                })
            };
            if left_nested(left) && right_nested(right) {
                OperandLaw::Associates {
                    left_nested_first: true,
                }
            } else if right_nested(left) && left_nested(right) {
                OperandLaw::Associates {
                    left_nested_first: false,
                }
            } else {
                return None;
            }
        }
        _ => return None,
    };
    Some((operation, law))
}

impl MathematicalSignature {
    pub fn is_empty(&self) -> bool {
        self.declarations.is_empty() && self.laws.is_empty() && self.selected_exports.is_empty()
    }
}

#[derive(Debug, Clone)]
pub struct SignatureEntry {
    pub kind: SignatureEntryKind,
    /// The source spelling, for diagnostics only.
    pub name: Box<str>,
}

#[derive(Debug, Clone)]
pub enum SignatureEntryKind {
    /// Plain or instantiated data type described by `shape`; constructors and
    /// induction principle follow.
    Data {
        declaration: SymbolHandle,
        shape: PlainData,
        /// Source type identity text published by stage 06 (not compared during checks).
        type_identity: Box<str>,
    },
    /// Record fields as a right-nested tuple in source order, paired with boxed
    /// strict conditions over that tuple.
    Record {
        declaration: SymbolHandle,
        /// Each field's domain under the binders of its preceding fields.
        fields: Vec<TermHandle>,
        /// Boxed strict conditions stored beside the field tuple.
        strict_conditions: usize,
        type_identity: Box<str>,
    },
    /// `bool` defined as the kernel's `Two` (`false` = 0, `true` = 1;
    /// kernel_metatheory.md), declared once on first use.
    Boolean,
    /// A theorem's arbitrary element type. Its declaration has a type and
    /// no definition, constructors, equations or inhabitants.
    TypeParameter { declaration: SymbolHandle },
    /// Closed function type for a total unary callable stored in a record field.
    FunctionType,
    /// Generic data type former (`Seq<T>`), followed by its `Encoding` entries;
    /// concrete instantiations follow as `Data` entries.
    GenericData { declaration: SymbolHandle },
    /// A case of the data declared at index `data`, as a function of its fields.
    Constructor { data: u32, case: u32 },
    /// A declaration of the data at index `data` besides the data and its
    /// constructors: its induction principle, or a constructor or the
    /// recursor of a generic block.
    Encoding { data: u32 },
    /// A machine with a result. `cases` says how it computes when its body
    /// dispatches on one parameter.
    Function {
        machine: SymbolHandle,
        cases: Option<FunctionCases>,
    },
    /// Closed statement of `laws[law]` (bodyless assumption; proved separately).
    Statement { law: u32 },
    /// A law stating the source body's own guarantee under its declared premises.
    /// Its checked proof can discharge the matching executable guarantee.
    BodyGuarantee { law: u32 },
    /// Proof cited by `machine`'s definition (for example, quotient lifting
    /// respects the relation). Checked once and kept folded by name.
    Proof { machine: SymbolHandle },
    /// Declared mathematical assumption (`boundary let`) carrying its exact
    /// source declaration identity (`wiki/spec/proofs/mathematical_bindings.md`).
    Assumption { declaration: SymbolHandle },
    /// Declaration from `mathematical_kernel::quotient_scheme` (placed first, from 0).
    Scheme,
    /// Kernel quotient of `carrier` by `relation`; uses scheme assumptions
    /// reported in any citing proof's closure.
    Quotient {
        declaration: SymbolHandle,
        carrier: u32,
        relation: u32,
        /// Exact applied relation term (`R : carrier -> carrier -> Type<levels[1]>`),
        /// preserving explicit level/type arguments and transparent aliases.
        relation_term: TermHandle,
        /// Checked universe levels `[carrier_level, relation_level]`.
        levels: [Level; 2],
        /// Statement entries for the four selected `MereEquivalence` laws:
        /// `[propositional, reflexive, symmetric, transitive]`.
        laws: [u32; 4],
        type_identity: Box<str>,
    },
}

/// Function defined by induction on `subject` over `data` (`PlainData::induct`).
#[derive(Debug, Clone)]
pub struct FunctionCases {
    pub data: u32,
    pub subject: u32,
    /// How many formals the function has.
    pub arity: u32,
    pub motive: TermHandle,
    pub branches: Vec<TermHandle>,
}

/// One `ensures` equality of a resultless machine and its proof script.
#[derive(Debug, Clone)]
pub struct Law {
    pub machine: SymbolHandle,
    /// Which `ensures` clause of the machine this is.
    pub clause: u32,
    /// The index of this law's statement entry.
    pub statement: u32,
    /// The type of each formal under the formals before it, in declaration order.
    pub formals: Vec<TermHandle>,
    /// Machine `requires` equalities under one binder per formal, usable as
    /// hypotheses and required from every caller.
    pub premises: Vec<TermHandle>,
    /// The proposition, under one binder per formal.
    pub goal: TermHandle,
    /// The statement this law must be, when something other than its own
    /// machine decides it.
    pub declared: Option<DeclaredLaw>,
    pub proof: LawProof,
    /// For diagnostics only.
    pub formal_names: Vec<Box<str>>,
    pub machine_name: Box<str>,
    pub text: Box<str>,
    pub source: Option<SourceSpan>,
}

/// Expected statement when a trait requirement or quotient declaration
/// constrains a law.
#[derive(Debug, Clone)]
pub struct DeclaredLaw {
    /// Required premises under one binder per formal (order-independent, since
    /// `requires` clauses are stored canonically).
    pub premises: Vec<TermHandle>,
    /// The equality, under one binder per formal.
    pub goal: TermHandle,
    /// What to tell the author when the law is another statement: who
    /// needs this one. For diagnostics only.
    pub refusal: Box<str>,
}

#[derive(Debug, Clone)]
pub enum LawProof {
    /// The body cites its evidence without a case split.
    Direct(LawCase),
    /// The conclusion names a proof binder, for example as the argument to
    /// a constructor. Its body is in the full value and premise telescope.
    UnderPremises { body: TermHandle, script: LawCase },
    /// A finite sum applied to the theorem's own type parameters. The
    /// eliminator already takes those parameters and the theorem's motive.
    AppliedCases {
        eliminator: TermHandle,
        subject: TermHandle,
        cases: Vec<AppliedLawCase>,
    },
    /// The body dispatches on one formal: an induction over the data
    /// declared at entry `data`, with one script per case in declared order.
    Cases {
        formal: u32,
        data: u32,
        cases: Vec<LawCase>,
        /// For mutual data blocks, the machine proving each member's law in block
        /// order; empty for standalone data.
        mutual: Vec<Option<SymbolHandle>>,
    },
    /// Proof by induction on fuel over `data` from `formal`, using truncated
    /// subtraction at `order` to guard each fuel step.
    Fuel {
        data: u32,
        formal: u32,
        order: u32,
        goal: TermHandle,
        script: LawCase,
    },
    /// Integer goal proved by the integer prover from the law's premises.
    Integers,
    /// Induction over value-indexed data (`families[family]`) with `invariant`
    /// over the index formals and one case per data variant.
    Family {
        family: u32,
        invariant: TermHandle,
        cases: Vec<FamilyLawCase>,
    },
    /// An admission claim (contracts.md, "Axioms and receiving policy"): a
    /// bodyless boundary machine's `ensures`, accepted without a proof. Its
    /// statement stays a kernel assumption, so the closure of every proof
    /// that cites it records it.
    Assumed,
    /// Pointwise theorem application (`wiki/spec/proofs/mathematical_bindings.md`):
    /// introduces binders and applies `row` with each premise met by a hypothesis.
    Pointwise { row: u32, binders: u32 },
    /// Quotient induction (`wiki/spec/proofs/quotients.md#induction-in-proof-machines`):
    /// peels each distinct `(formal_slot, quotient_entry)` position in order via
    /// `QUOTIENT_IND_PROP` (`Strict` goals) or `QUOTIENT_ELIM` with checked
    /// mere-proposition evidence (`Type` goals, without UIP or function
    /// extensionality), introducing carrier representatives and delegating the
    /// specialized goal to `script`.
    QuotientInduction {
        positions: Vec<(u32, u32)>,
        script: LawCase,
    },
}

/// A branch of an applied sum's eliminator. Its goal and source operands
/// are expressed under the theorem parameters, payload fields and hypotheses.
#[derive(Debug, Clone)]
pub struct AppliedLawCase {
    pub name: Box<str>,
    pub domains: Vec<TermHandle>,
    pub goal: TermHandle,
    pub operands: Vec<TermHandle>,
    /// The induction hypothesis at each recursive payload, available when cited.
    pub hypotheses: Vec<Option<TermHandle>>,
    pub script: LawCase,
}

/// One case of an induction over data indexed by values. Its terms are
/// stated under one binder per index, then one per payload value.
#[derive(Debug, Clone, Default)]
pub struct FamilyLawCase {
    /// How many payload values the case holds.
    pub payload: u32,
    /// Payload types in declared order (integer type or data).
    pub payload_domains: Vec<TermHandle>,
    /// Constraints required by the data declaration in this case.
    pub constraints: Vec<TermHandle>,
    /// Index terms for each recursive child.
    pub children: Vec<Vec<TermHandle>>,
    /// True if the body cites the theorem at that child (enabling its hypothesis).
    pub cited: Vec<bool>,
    /// Preconditions required by the called step, proved from `constraints`.
    pub owed: Vec<TermHandle>,
    /// Non-negativity facts for unsigned indices/payloads, used only by `descent`.
    pub natural: Vec<TermHandle>,
    /// Termination descent facts for cited children, proved from `constraints` and `natural`.
    pub descent: Vec<TermHandle>,
    /// The case as the source names it. For diagnostics only.
    pub name: Box<str>,
    pub source: Option<SourceSpan>,
}

#[derive(Debug, Clone, Default)]
pub struct LawCase {
    pub citations: Vec<Citation>,
    /// The fields the case binds, for diagnostics only.
    pub field_names: Vec<Box<str>>,
    pub source: Option<SourceSpan>,
    /// The case's own cases, when its argument goes on by splitting another
    /// value after the citations above.
    pub split: Option<LawSplit>,
}

/// Case analysis inside a law case (no induction hypothesis; induction comes
/// only from [`LawProof::Cases`]).
#[derive(Debug, Clone)]
pub struct LawSplit {
    pub subject: SplitSubject,
    pub data: u32,
    pub cases: Vec<LawCase>,
}

/// What a case of a law splits on.
#[derive(Debug, Clone, Copy)]
pub enum SplitSubject {
    /// A formal of the law by position or, past the formals, a field of an
    /// enclosing case, in the order the cases bind them.
    Name(u32),
    /// A computed value, as a term under those names. Each case then also
    /// holds the equality of the value and the case.
    Value(TermHandle),
}

/// A call the body makes for its conclusion. Each argument is a term under
/// the law's formals followed by the fields of every enclosing case,
/// outermost first.
#[derive(Debug, Clone)]
pub struct Citation {
    pub evidence: Evidence,
    pub arguments: Vec<TermHandle>,
    /// Span of a recursive call whose descent premise this citation checks
    /// (`wiki/spec/language/termination.md`).
    pub descent: Option<SourceSpan>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Evidence {
    /// Earlier law statement (acyclic by stage 05 ordering).
    Statement(u32),
    /// Induction hypothesis at `field` (with remaining arguments in `arguments`;
    /// for function fields, `at` gives the child argument).
    Hypothesis { field: u32, at: Option<TermHandle> },
    /// Induction hypothesis at one less unit of fuel (empty at zero fuel).
    Fuel,
}
