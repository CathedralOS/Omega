// Support module for `lowered-program`: holds diagnostic-only display names
// and authored clause templates for each lowered machine, keyed by the source
// spans the lowered form already records (`MachineSources`).
//
// We capture these names while reading typed trees so checker rejections can
// quote authored binder and clause spellings without ever re-reading source
// text (`tools/ratchets/source_text_reads.txt`). Nothing here participates in
// identity, verdict, or proof obligations.

use source_text::SourceSpan;
use std::sync::Arc;

/// Byte slice inside a machine's diagnostic text buffer.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct NameSpan {
    start: u32, // Byte offset into diagnostic text buffer.
    len: u32,   // Byte length; `0` always yields `""` without indexing into text.
}

/// Compact 12-byte authored source span (`source_id`, `start`, `end`) used in
/// diagnostic lookup tables instead of 24-byte `SourceSpan`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct CompactSpan {
    source_id: u32,
    start: u32,
    end: u32,
}

impl CompactSpan {
    #[inline]
    fn from_source_span(span: SourceSpan) -> Self {
        Self {
            source_id: u32::try_from(span.source_id.0).expect("diagnostic source id fits in u32"),
            start: u32::try_from(span.span.start).expect("diagnostic span start fits in u32"),
            end: u32::try_from(span.span.end).expect("diagnostic span end fits in u32"),
        }
    }

    #[inline]
    fn matches(self, span: SourceSpan) -> bool {
        self.source_id as usize == span.source_id.0
            && self.start as usize == span.span.start
            && self.end as usize == span.span.end
    }
}

/// Compact handle stored per binding span inside `MachineNames`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BinderRef {
    Local(NameSpan),
    ReturnValue,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
struct BuildingNameLookups {
    text: String,
    bindings: Vec<(CompactSpan, BinderRef)>,
    call_args: Vec<NameSpan>,
    calls: Vec<(CompactSpan, u32, u32)>,
    callees: Vec<(CompactSpan, NameSpan)>,
    loans: Vec<(CompactSpan, u32, NameSpan)>,
    arms: Vec<(CompactSpan, NameSpan)>,
}

impl BuildingNameLookups {
    fn is_empty(&self) -> bool {
        self.text.is_empty()
            && self.bindings.is_empty()
            && self.call_args.is_empty()
            && self.calls.is_empty()
            && self.callees.is_empty()
            && self.loans.is_empty()
            && self.arms.is_empty()
    }
}

#[derive(Debug)]
struct PackedMachineNamesSlab {
    text: Box<str>,
    bindings: Box<[(CompactSpan, BinderRef)]>,
    call_args: Box<[NameSpan]>,
    calls: Box<[(CompactSpan, u32, u32)]>,
    callees: Box<[(CompactSpan, NameSpan)]>,
    loans: Box<[(CompactSpan, u32, NameSpan)]>,
    arms: Box<[(CompactSpan, NameSpan)]>,
}

#[derive(Debug, Clone)]
struct PackedNameSlice {
    slab: Arc<PackedMachineNamesSlab>,
    text_start: u32,
    text_len: u32,
    bindings_start: u32,
    bindings_len: u32,
    call_args_start: u32,
    call_args_len: u32,
    calls_start: u32,
    calls_len: u32,
    callees_start: u32,
    callees_len: u32,
    loans_start: u32,
    loans_len: u32,
    arms_start: u32,
    arms_len: u32,
}

impl PackedNameSlice {
    #[inline]
    fn text(&self) -> &str {
        let start = self.text_start as usize;
        &self.slab.text[start..start + self.text_len as usize]
    }

    #[inline]
    fn bindings(&self) -> &[(CompactSpan, BinderRef)] {
        let start = self.bindings_start as usize;
        &self.slab.bindings[start..start + self.bindings_len as usize]
    }

    #[inline]
    fn call_args(&self) -> &[NameSpan] {
        let start = self.call_args_start as usize;
        &self.slab.call_args[start..start + self.call_args_len as usize]
    }

    #[inline]
    fn calls(&self) -> &[(CompactSpan, u32, u32)] {
        let start = self.calls_start as usize;
        &self.slab.calls[start..start + self.calls_len as usize]
    }

    #[inline]
    fn callees(&self) -> &[(CompactSpan, NameSpan)] {
        let start = self.callees_start as usize;
        &self.slab.callees[start..start + self.callees_len as usize]
    }

    #[inline]
    fn loans(&self) -> &[(CompactSpan, u32, NameSpan)] {
        let start = self.loans_start as usize;
        &self.slab.loans[start..start + self.loans_len as usize]
    }

    #[inline]
    fn arms(&self) -> &[(CompactSpan, NameSpan)] {
        let start = self.arms_start as usize;
        &self.slab.arms[start..start + self.arms_len as usize]
    }

    fn to_building(&self) -> BuildingNameLookups {
        BuildingNameLookups {
            text: self.text().to_owned(),
            bindings: self.bindings().to_vec(),
            call_args: self.call_args().to_vec(),
            calls: self.calls().to_vec(),
            callees: self.callees().to_vec(),
            loans: self.loans().to_vec(),
            arms: self.arms().to_vec(),
        }
    }
}

#[derive(Debug, Clone)]
enum NameLookupStorageInner {
    Building(BuildingNameLookups),
    Packed(PackedNameSlice),
}

/// Opaque storage for per-site diagnostic name lookups (`Building` while
/// lowering, consolidated into wave-shared `Packed` slabs before checking).
#[derive(Debug, Clone)]
pub struct NameLookupStorage(NameLookupStorageInner);

impl Default for NameLookupStorage {
    fn default() -> Self {
        Self(NameLookupStorageInner::Building(
            BuildingNameLookups::default(),
        ))
    }
}

impl NameLookupStorage {
    fn text(&self) -> &str {
        match &self.0 {
            NameLookupStorageInner::Building(building) => &building.text,
            NameLookupStorageInner::Packed(packed) => packed.text(),
        }
    }

    fn bindings(&self) -> &[(CompactSpan, BinderRef)] {
        match &self.0 {
            NameLookupStorageInner::Building(building) => &building.bindings,
            NameLookupStorageInner::Packed(packed) => packed.bindings(),
        }
    }

    fn call_args(&self) -> &[NameSpan] {
        match &self.0 {
            NameLookupStorageInner::Building(building) => &building.call_args,
            NameLookupStorageInner::Packed(packed) => packed.call_args(),
        }
    }

    fn calls(&self) -> &[(CompactSpan, u32, u32)] {
        match &self.0 {
            NameLookupStorageInner::Building(building) => &building.calls,
            NameLookupStorageInner::Packed(packed) => packed.calls(),
        }
    }

    fn callees(&self) -> &[(CompactSpan, NameSpan)] {
        match &self.0 {
            NameLookupStorageInner::Building(building) => &building.callees,
            NameLookupStorageInner::Packed(packed) => packed.callees(),
        }
    }

    fn loans(&self) -> &[(CompactSpan, u32, NameSpan)] {
        match &self.0 {
            NameLookupStorageInner::Building(building) => &building.loans,
            NameLookupStorageInner::Packed(packed) => packed.loans(),
        }
    }

    fn arms(&self) -> &[(CompactSpan, NameSpan)] {
        match &self.0 {
            NameLookupStorageInner::Building(building) => &building.arms,
            NameLookupStorageInner::Packed(packed) => packed.arms(),
        }
    }

    fn is_empty(&self) -> bool {
        match &self.0 {
            NameLookupStorageInner::Building(building) => building.is_empty(),
            NameLookupStorageInner::Packed(packed) => {
                packed.text_len == 0
                    && packed.bindings_len == 0
                    && packed.call_args_len == 0
                    && packed.calls_len == 0
                    && packed.callees_len == 0
                    && packed.loans_len == 0
                    && packed.arms_len == 0
            }
        }
    }

    fn edit(&mut self) -> &mut BuildingNameLookups {
        if let NameLookupStorageInner::Packed(packed) = &self.0 {
            self.0 = NameLookupStorageInner::Building(packed.to_building());
        }
        let NameLookupStorageInner::Building(building) = &mut self.0 else {
            unreachable!("detached above")
        };
        building
    }
}

impl PartialEq for NameLookupStorage {
    fn eq(&self, other: &Self) -> bool {
        self.text() == other.text()
            && self.bindings() == other.bindings()
            && self.call_args() == other.call_args()
            && self.calls() == other.calls()
            && self.callees() == other.callees()
            && self.loans() == other.loans()
            && self.arms() == other.arms()
    }
}

impl Eq for NameLookupStorage {}

/// One machine's names, for diagnostics only.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct MachineNames {
    /// The declaration's name as authored; for a machine stage 04 generated
    /// to close a static application, its template's.
    pub machine: Box<str>,
    /// Where that declaration is written, so a refusal of a construct with
    /// no position of its own still names the file, line and column of the
    /// machine it is in (a machine of a dependency such as `system` included).
    pub declared: Option<SourceSpan>,
    /// The name of the machine's one state.
    pub state: Box<str>,
    /// The formals' names in position order.
    pub formals: Vec<Box<str>>,
    /// Checked-to-authored parameter positions when a reference contributes
    /// several erased scalar formals. Empty for the one-to-one layout.
    pub formal_sources: Vec<usize>,
    /// The authored text of each `requires` clause, in the canonical order
    /// `Signature::requires` holds them: a `CallRequirement`'s `clause`
    /// indexes this.
    pub requires: Vec<ClauseText>,
    /// The authored text of each `ensures` clause, in authored order, as
    /// `Signature::ensures`.
    pub ensures: Vec<ClauseText>,
    /// The span of each call to a boundary requirement and that
    /// requirement's formals and `requires` texts, in the canonical order of
    /// its signature, so a refused requirement can be stated over the call's
    /// actuals like an ordinary callee's.
    pub callee_requires: Vec<(
        SourceSpan,
        std::sync::Arc<[Box<str>]>,
        std::sync::Arc<[ClauseText]>,
    )>,
    /// The span of each exit, an arm's transition or the final value
    /// expression, and the position of its statement in the state's body,
    /// counted from 0 as the deleted checker counted "at statement N".
    pub exits: Vec<(SourceSpan, usize)>,
    /// The statement position of the exit that falls off the end of a unit
    /// body: the last statement when it is an expression, else one past it.
    pub fall_off: usize,
    /// Checked pattern arms omitted because an earlier unconditional case
    /// or wildcard already matches them: (later arm, earlier covering arm).
    /// These source coordinates grant no proof or execution authority.
    pub shadowed_patterns: Vec<(SourceSpan, SourceSpan)>,
    /// Per-site binding, call, callee, loan, and arm lookup tables (packed
    /// across waves of machines into shared `PackedMachineNamesSlab`s).
    pub lookups: NameLookupStorage,
}

/// What receives the value an operation computes.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Binder<'a> {
    /// A formal or local, by its authored name.
    Local(&'a str),
    /// The value the machine completes with.
    ReturnValue,
}

/// A clause's authored text with each formal left open, so it can be stated
/// over a call's actuals.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct ClauseText {
    text: String,
    pub pieces: Vec<Piece>,
    pub source: Option<SourceSpan>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Piece {
    Text(NameSpan),
    /// The formal at this position.
    Formal(usize),
}

impl ClauseText {
    pub fn literal(text: &str, source: Option<SourceSpan>) -> Self {
        let mut clause = Self {
            text: String::new(),
            pieces: Vec::new(),
            source,
        };
        clause.push_text(text);
        clause
    }

    pub fn set_literal(&mut self, text: &str) {
        self.text.clear();
        self.pieces.clear();
        self.push_text(text);
    }

    pub fn piece_text(&self, span: NameSpan) -> &str {
        let start = span.start as usize;
        let end = start + span.len as usize;
        &self.text[start..end]
    }

    pub fn push_text(&mut self, text: &str) {
        let start = u32::try_from(self.text.len()).expect("clause text slab fits in u32");
        let len = u32::try_from(text.len()).expect("clause text piece fits in u32");
        self.text.push_str(text);
        match self.pieces.last_mut() {
            Some(Piece::Text(last)) if last.start + last.len == start => {
                last.len = last
                    .len
                    .checked_add(len)
                    .expect("clause text piece fits in u32");
            }
            _ => self.pieces.push(Piece::Text(NameSpan { start, len })),
        }
    }

    /// The text with each formal replaced by `formal(position)`.
    pub fn render(&self, formal: &dyn Fn(usize) -> String) -> String {
        let mut rendered = String::with_capacity(self.estimated_rendered_len());
        for piece in &self.pieces {
            match *piece {
                Piece::Text(span) => rendered.push_str(self.piece_text(span)),
                Piece::Formal(position) => rendered.push_str(&formal(position)),
            }
        }
        rendered
    }

    /// Renders the clause by borrowing each formal's spelling directly without
    /// allocating a temporary `String` per formal occurrence.
    pub fn render_str<'a>(&self, formal: impl Fn(usize) -> &'a str) -> String {
        let mut rendered = String::with_capacity(self.estimated_rendered_len());
        for piece in &self.pieces {
            match *piece {
                Piece::Text(span) => rendered.push_str(self.piece_text(span)),
                Piece::Formal(position) => rendered.push_str(formal(position)),
            }
        }
        rendered
    }

    fn estimated_rendered_len(&self) -> usize {
        self.pieces
            .iter()
            .map(|piece| match *piece {
                Piece::Text(span) => span.len as usize,
                Piece::Formal(_) => 4,
            })
            .sum()
    }

    pub(crate) fn rehome_compact(&mut self) {
        if self.text.is_empty() {
            if self.text.capacity() != 0 {
                self.text = String::new();
            }
        } else {
            let mut moved = String::with_capacity(self.text.len());
            moved.push_str(&self.text);
            self.text = moved;
        }
        rehome_name_vec(&mut self.pieces);
    }
}

fn rehome_name_vec<T>(items: &mut Vec<T>) {
    if items.is_empty() {
        if items.capacity() != 0 {
            *items = Vec::new();
        }
        return;
    }
    let mut moved = Vec::with_capacity(items.len());
    moved.append(items);
    *items = moved;
}

fn rehome_boxed_str(text: &mut Box<str>) {
    if text.is_empty() {
        *text = Box::from("");
        return;
    }
    *text = Box::from(text.as_ref());
}

struct PendingNameSlice {
    machine_index: usize,
    text_start: u32,
    text_len: u32,
    bindings_start: u32,
    bindings_len: u32,
    call_args_start: u32,
    call_args_len: u32,
    calls_start: u32,
    calls_len: u32,
    callees_start: u32,
    callees_len: u32,
    loans_start: u32,
    loans_len: u32,
    arms_start: u32,
    arms_len: u32,
}

impl MachineNames {
    fn intern_text_in(buffer: &mut String, value: &str) -> NameSpan {
        if value.is_empty() {
            return NameSpan { start: 0, len: 0 };
        }
        let start = u32::try_from(buffer.len()).expect("machine diagnostic text fits in u32");
        let len = u32::try_from(value.len()).expect("diagnostic name fits in u32");
        buffer.push_str(value);
        NameSpan { start, len }
    }

    fn text_slice(&self, span: NameSpan) -> &str {
        if span.len == 0 {
            return "";
        }
        let start = span.start as usize;
        let end = start + span.len as usize;
        &self.lookups.text()[start..end]
    }

    pub fn intern_local_binder(&mut self, name: &str) -> BinderRef {
        let building = self.lookups.edit();
        BinderRef::Local(Self::intern_text_in(&mut building.text, name))
    }

    pub fn push_binding(&mut self, site: SourceSpan, binder: BinderRef) {
        self.lookups
            .edit()
            .bindings
            .push((CompactSpan::from_source_span(site), binder));
    }

    pub fn push_call(
        &mut self,
        site: SourceSpan,
        arguments: impl IntoIterator<Item = impl AsRef<str>>,
    ) {
        let building = self.lookups.edit();
        let iter = arguments.into_iter();
        building.call_args.reserve(iter.size_hint().0);
        let start = u32::try_from(building.call_args.len()).expect("call arg slab fits in u32");
        for argument in iter {
            let span = Self::intern_text_in(&mut building.text, argument.as_ref());
            building.call_args.push(span);
        }
        let call_argument_count =
            u32::try_from(building.call_args.len()).expect("call arg slab fits in u32") - start;
        building.calls.push((
            CompactSpan::from_source_span(site),
            start,
            call_argument_count,
        ));
    }

    pub fn push_callee(&mut self, site: SourceSpan, name: &str) {
        let building = self.lookups.edit();
        let span = Self::intern_text_in(&mut building.text, name);
        building
            .callees
            .push((CompactSpan::from_source_span(site), span));
    }

    pub fn push_loan(&mut self, site: SourceSpan, position: usize, lender: &str) {
        let building = self.lookups.edit();
        let span = Self::intern_text_in(&mut building.text, lender);
        let position = u32::try_from(position).expect("loan argument position fits in u32");
        building
            .loans
            .push((CompactSpan::from_source_span(site), position, span));
    }

    pub fn push_arm(&mut self, site: SourceSpan, label: &str) {
        let building = self.lookups.edit();
        let span = Self::intern_text_in(&mut building.text, label);
        building
            .arms
            .push((CompactSpan::from_source_span(site), span));
    }

    pub fn arm(&self, site: SourceSpan) -> Option<&str> {
        self.lookups
            .arms()
            .iter()
            .find(|(at, _)| at.matches(site))
            .map(|(_, label)| self.text_slice(*label))
    }

    pub fn compact(&mut self) {
        // Only shrink when spare capacity exceeds 12.5% and is large enough to
        // matter, avoiding repeated reallocations on tiny tables.
        fn shrink<T>(vec: &mut Vec<T>) {
            let len = vec.len();
            let cap = vec.capacity();
            if cap >= 16 && cap > len + len / 8 {
                vec.shrink_to_fit();
            }
        }
        if let NameLookupStorageInner::Building(building) = &mut self.lookups.0 {
            if building.text.capacity() >= 32
                && building.text.capacity() > building.text.len() + building.text.len() / 8
            {
                building.text.shrink_to_fit();
            }
            shrink(&mut building.bindings);
            shrink(&mut building.call_args);
            shrink(&mut building.calls);
            shrink(&mut building.callees);
            shrink(&mut building.loans);
            shrink(&mut building.arms);
        }
        shrink(&mut self.callee_requires);
        shrink(&mut self.exits);
        shrink(&mut self.shadowed_patterns);
        shrink(&mut self.formals);
        shrink(&mut self.formal_sources);
        shrink(&mut self.requires);
        shrink(&mut self.ensures);
    }

    /// Re-homes the outer header fields of `self` onto the current thread.
    pub fn rehome_header_compact(&mut self) {
        rehome_boxed_str(&mut self.machine);
        rehome_boxed_str(&mut self.state);
        rehome_name_vec(&mut self.formals);
        for formal in &mut self.formals {
            rehome_boxed_str(formal);
        }
        rehome_name_vec(&mut self.formal_sources);
        rehome_name_vec(&mut self.requires);
        for clause in &mut self.requires {
            clause.rehome_compact();
        }
        rehome_name_vec(&mut self.ensures);
        for clause in &mut self.ensures {
            clause.rehome_compact();
        }
        rehome_name_vec(&mut self.callee_requires);
        rehome_name_vec(&mut self.exits);
        rehome_name_vec(&mut self.shadowed_patterns);
    }

    /// Moves all diagnostic name tables into fresh exact-fit allocations on the
    /// current thread so worker-thread allocator pages can be purged cleanly.
    pub fn rehome_compact(&mut self) {
        self.rehome_header_compact();
        if let NameLookupStorageInner::Building(building) = &mut self.lookups.0 {
            if building.text.is_empty() {
                if building.text.capacity() != 0 {
                    building.text = String::new();
                }
            } else {
                let mut moved = String::with_capacity(building.text.len());
                moved.push_str(&building.text);
                building.text = moved;
            }
            rehome_name_vec(&mut building.bindings);
            rehome_name_vec(&mut building.call_args);
            rehome_name_vec(&mut building.calls);
            rehome_name_vec(&mut building.callees);
            rehome_name_vec(&mut building.loans);
            rehome_name_vec(&mut building.arms);
        }
    }

    /// Consolidates one wave of machines' diagnostic lookup tables into a
    /// single contiguous `PackedMachineNamesSlab` on the current thread,
    /// collapsing tens of thousands of tiny per-machine vectors into one slab.
    pub(crate) fn pack_wave(machines: &mut [MachineNames]) {
        let mut total_text = 0usize;
        let mut total_bindings = 0usize;
        let mut total_call_args = 0usize;
        let mut total_calls = 0usize;
        let mut total_callees = 0usize;
        let mut total_loans = 0usize;
        let mut total_arms = 0usize;

        for machine in machines.iter() {
            if machine.lookups.is_empty() {
                continue;
            }
            total_text += machine.lookups.text().len();
            total_bindings += machine.lookups.bindings().len();
            total_call_args += machine.lookups.call_args().len();
            total_calls += machine.lookups.calls().len();
            total_callees += machine.lookups.callees().len();
            total_loans += machine.lookups.loans().len();
            total_arms += machine.lookups.arms().len();
        }

        let mut text = String::with_capacity(total_text);
        let mut bindings = Vec::with_capacity(total_bindings);
        let mut call_args = Vec::with_capacity(total_call_args);
        let mut calls = Vec::with_capacity(total_calls);
        let mut callees = Vec::with_capacity(total_callees);
        let mut loans = Vec::with_capacity(total_loans);
        let mut arms = Vec::with_capacity(total_arms);
        let mut pending = Vec::with_capacity(machines.len());

        for (machine_index, machine) in machines.iter_mut().enumerate() {
            machine.rehome_header_compact();
            if machine.lookups.is_empty() {
                machine.lookups = NameLookupStorage::default();
                continue;
            }
            let text_start =
                u32::try_from(text.len()).expect("packed machine names text fits in u32");
            let text_slice = machine.lookups.text();
            let text_len =
                u32::try_from(text_slice.len()).expect("packed machine names text len fits in u32");
            text.push_str(text_slice);

            let bindings_start =
                u32::try_from(bindings.len()).expect("packed machine names bindings fit in u32");
            let bindings_slice = machine.lookups.bindings();
            let bindings_len = u32::try_from(bindings_slice.len())
                .expect("packed machine names bindings len fit in u32");
            bindings.extend_from_slice(bindings_slice);

            let call_args_start =
                u32::try_from(call_args.len()).expect("packed machine names call_args fit in u32");
            let call_args_slice = machine.lookups.call_args();
            let call_args_len = u32::try_from(call_args_slice.len())
                .expect("packed machine names call_args len fit in u32");
            call_args.extend_from_slice(call_args_slice);

            let calls_start =
                u32::try_from(calls.len()).expect("packed machine names calls fit in u32");
            let calls_slice = machine.lookups.calls();
            let calls_len = u32::try_from(calls_slice.len())
                .expect("packed machine names calls len fit in u32");
            calls.extend_from_slice(calls_slice);

            let callees_start =
                u32::try_from(callees.len()).expect("packed machine names callees fit in u32");
            let callees_slice = machine.lookups.callees();
            let callees_len = u32::try_from(callees_slice.len())
                .expect("packed machine names callees len fit in u32");
            callees.extend_from_slice(callees_slice);

            let loans_start =
                u32::try_from(loans.len()).expect("packed machine names loans fit in u32");
            let loans_slice = machine.lookups.loans();
            let loans_len = u32::try_from(loans_slice.len())
                .expect("packed machine names loans len fit in u32");
            loans.extend_from_slice(loans_slice);

            let arms_start =
                u32::try_from(arms.len()).expect("packed machine names arms fit in u32");
            let arms_slice = machine.lookups.arms();
            let arms_len =
                u32::try_from(arms_slice.len()).expect("packed machine names arms len fit in u32");
            arms.extend_from_slice(arms_slice);

            pending.push(PendingNameSlice {
                machine_index,
                text_start,
                text_len,
                bindings_start,
                bindings_len,
                call_args_start,
                call_args_len,
                calls_start,
                calls_len,
                callees_start,
                callees_len,
                loans_start,
                loans_len,
                arms_start,
                arms_len,
            });
            machine.lookups = NameLookupStorage::default();
        }

        if pending.is_empty() {
            return;
        }

        let slab = Arc::new(PackedMachineNamesSlab {
            text: text.into_boxed_str(),
            bindings: bindings.into_boxed_slice(),
            call_args: call_args.into_boxed_slice(),
            calls: calls.into_boxed_slice(),
            callees: callees.into_boxed_slice(),
            loans: loans.into_boxed_slice(),
            arms: arms.into_boxed_slice(),
        });

        for entry in pending {
            machines[entry.machine_index].lookups =
                NameLookupStorage(NameLookupStorageInner::Packed(PackedNameSlice {
                    slab: Arc::clone(&slab),
                    text_start: entry.text_start,
                    text_len: entry.text_len,
                    bindings_start: entry.bindings_start,
                    bindings_len: entry.bindings_len,
                    call_args_start: entry.call_args_start,
                    call_args_len: entry.call_args_len,
                    calls_start: entry.calls_start,
                    calls_len: entry.calls_len,
                    callees_start: entry.callees_start,
                    callees_len: entry.callees_len,
                    loans_start: entry.loans_start,
                    loans_len: entry.loans_len,
                    arms_start: entry.arms_start,
                    arms_len: entry.arms_len,
                }));
        }
    }

    /// Release Pass-1-only diagnostic tables (authored bindings, call args,
    /// clauses, arms, shadowed patterns) once source advisories have been
    /// materialized, preserving only provenance (`machine`, `declared`, `state`).
    pub fn strip_to_provenance(&mut self) {
        self.lookups = NameLookupStorage::default();
        self.formals = Vec::new();
        self.formal_sources = Vec::new();
        self.requires = Vec::new();
        self.ensures = Vec::new();
        self.callee_requires = Vec::new();
        self.exits = Vec::new();
        self.shadowed_patterns = Vec::new();
    }

    pub fn formal_name(&self, checked_position: usize) -> Option<&str> {
        let position = if self.formal_sources.is_empty() {
            checked_position
        } else {
            *self.formal_sources.get(checked_position)?
        };
        self.formals.get(position).map(Box::as_ref)
    }

    /// The clause as authored, over this machine's own formals.
    pub fn authored(&self, clause: &ClauseText) -> String {
        clause.render_str(|position| self.formals.get(position).map_or("?", Box::as_ref))
    }

    /// What receives the value computed at `site`.
    pub fn binder(&self, site: SourceSpan) -> Option<Binder<'_>> {
        self.lookups
            .bindings()
            .iter()
            .find(|(span, _)| span.matches(site))
            .map(|(_, binder)| match *binder {
                BinderRef::Local(name) => Binder::Local(self.text_slice(name)),
                BinderRef::ReturnValue => Binder::ReturnValue,
            })
    }

    /// The statement position of the exit at `site`.
    pub fn exit_statement(&self, site: crate::program::SourceOrigin) -> Option<usize> {
        match site {
            crate::program::SourceOrigin::Authored(site) => self
                .exits
                .iter()
                .find(|(span, _)| *span == site)
                .map(|(_, position)| *position),
            crate::program::SourceOrigin::Unpositioned(
                crate::program::Unpositioned::ImplicitReturn,
            ) => Some(self.fall_off),
            crate::program::SourceOrigin::Unpositioned(_) => None,
        }
    }

    /// The binding at the root of the place the call at `site` lends at
    /// argument `position`.
    pub fn lender(&self, site: SourceSpan, position: usize) -> Option<&str> {
        let target_position = u32::try_from(position).ok()?;
        self.lookups
            .loans()
            .iter()
            .find(|(span, at, _)| span.matches(site) && *at == target_position)
            .map(|(_, _, name)| self.text_slice(*name))
    }

    /// The authored name of the machine or boundary requirement the call at
    /// `site` names.
    pub fn callee(&self, site: SourceSpan) -> Option<&str> {
        self.lookups
            .callees()
            .iter()
            .find(|(span, _)| span.matches(site))
            .map(|(_, name)| self.text_slice(*name))
    }

    /// The formals and `requires` texts of the boundary requirement called
    /// at `site`.
    pub fn callee_requires(&self, site: SourceSpan) -> Option<(&[Box<str>], &[ClauseText])> {
        self.callee_requires
            .iter()
            .find(|(span, _, _)| *span == site)
            .map(|(_, formals, requires)| (formals.as_ref(), requires.as_ref()))
    }

    /// The argument texts of the call at `site`.
    pub fn arguments(&self, site: SourceSpan) -> Option<Vec<&str>> {
        self.lookups
            .calls()
            .iter()
            .find(|(span, _, _)| span.matches(site))
            .map(|(_, start, len)| {
                let start = *start as usize;
                let end = start + *len as usize;
                self.lookups.call_args()[start..end]
                    .iter()
                    .map(|span| self.text_slice(*span))
                    .collect()
            })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use source_text::{SourceId, Span};

    fn span(start: usize, end: usize) -> SourceSpan {
        SourceSpan::new(SourceId(1), Span::new(start, end))
    }

    #[test]
    fn machine_names_intern_lookups_formal_projection_and_authored_rendering() {
        let mut names = MachineNames {
            formals: vec![Box::from("count"), Box::from("limit")],
            fall_off: 5,
            ..Default::default()
        };

        assert_eq!(names.formal_name(0), Some("count"));
        assert_eq!(names.formal_name(1), Some("limit"));
        assert_eq!(names.formal_name(2), None);

        names.formal_sources.push(1);
        assert_eq!(names.formal_name(0), Some("limit"));
        assert_eq!(names.formal_name(1), None);

        let site_a = span(10, 20);
        let site_b = span(30, 40);
        let local = names.intern_local_binder("total");
        names.push_binding(site_a, local);
        names.push_binding(site_b, BinderRef::ReturnValue);
        assert_eq!(names.binder(site_a), Some(Binder::Local("total")));
        assert_eq!(names.binder(site_b), Some(Binder::ReturnValue));

        names.push_call(site_a, ["x", "y"]);
        assert_eq!(names.arguments(site_a), Some(vec!["x", "y"]));
        names.push_callee(site_a, "halve");
        names.push_loan(site_a, 1, "buf");
        names.push_arm(site_b, "true");
        names.exits.push((site_a, 3));
        assert_eq!(names.callee(site_a), Some("halve"));
        assert_eq!(names.lender(site_a, 1), Some("buf"));
        assert_eq!(names.lender(site_a, 0), None);
        assert_eq!(names.arm(site_b), Some("true"));
        assert_eq!(
            names.exit_statement(crate::program::SourceOrigin::Authored(site_a)),
            Some(3)
        );
        assert_eq!(
            names.exit_statement(crate::program::SourceOrigin::Unpositioned(
                crate::program::Unpositioned::ImplicitReturn,
            )),
            Some(5)
        );

        let mut clause = ClauseText::default();
        clause.pieces.push(Piece::Formal(0));
        clause.push_text(" >");
        clause.push_text(" ");
        assert_eq!(clause.pieces.len(), 2);
        clause.pieces.push(Piece::Formal(99));
        assert_eq!(names.authored(&clause), "count > ?");
        assert_eq!(
            clause.render(&|pos| if pos == 0 {
                String::from("n")
            } else {
                String::from("?")
            }),
            "n > ?"
        );

        names.formal_sources.reserve(64);
        names.compact();
        assert!(names.formal_sources.capacity() < 64);
    }

    #[test]
    fn wave_packed_machine_names_preserve_lookups_equality_and_edits() {
        let site_a = span(10, 20);
        let site_b = span(30, 40);
        let site_c = span(50, 60);

        let mut first = MachineNames {
            machine: Box::from("alpha"),
            state: Box::from("entry"),
            ..Default::default()
        };
        let binder = first.intern_local_binder("sum");
        first.push_binding(site_a, binder);
        first.push_call(site_a, ["left", "right"]);
        first.push_callee(site_a, "combine");
        first.push_loan(site_a, 0, "slice");
        first.push_arm(site_b, "Some(v)");

        let second = MachineNames {
            machine: Box::from("empty"),
            state: Box::from("entry"),
            ..Default::default()
        };

        let expected_first = first.clone();
        let expected_second = second.clone();

        let mut wave = vec![first, second];
        MachineNames::pack_wave(&mut wave);

        assert_eq!(wave[0], expected_first);
        assert_eq!(wave[1], expected_second);
        assert_eq!(wave[0].binder(site_a), Some(Binder::Local("sum")));
        assert_eq!(wave[0].arguments(site_a), Some(vec!["left", "right"]));
        assert_eq!(wave[0].callee(site_a), Some("combine"));
        assert_eq!(wave[0].lender(site_a, 0), Some("slice"));
        assert_eq!(wave[0].arm(site_b), Some("Some(v)"));

        // Mutating a packed entry detaches cleanly.
        wave[0].push_arm(site_c, "None");
        assert_eq!(wave[0].arm(site_c), Some("None"));
        assert_eq!(wave[0].arm(site_b), Some("Some(v)"));

        wave[0].strip_to_provenance();
        assert_eq!(wave[0].binder(site_a), None);
        assert_eq!(wave[0].machine.as_ref(), "alpha");
    }
}
