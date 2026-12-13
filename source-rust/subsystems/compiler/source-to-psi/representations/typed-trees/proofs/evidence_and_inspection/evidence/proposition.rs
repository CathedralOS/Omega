use crate::source_state::data::DataProperties;
use crate::source_state::expression::ExpressionHandle;
use crate::source_state::name::Identifier;
use crate::source_state::types::TypeReferenceHandle;
use crate::source_symbols::JoinedPath;
use arena::HandleSpan;
use symbols::SymbolHandle;

pub(crate) mod constructor_values;

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct PropositionDefinition {
    pub symbol: SymbolHandle,
    pub name: Identifier,
    pub is_public: bool,
    pub binders: HandleSpan<PropositionBinder>,
    pub parameters: HandleSpan<crate::source_state::signature::StateParameter>,
    pub body: PropositionBody,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct PropositionBinder {
    pub symbol: SymbolHandle,
    pub name: Identifier,
    pub kind: PropositionBinderKind,
    pub bounds: DataProperties,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub enum PropositionBinderKind {
    #[default]
    Type,
    Const {
        type_reference: TypeReferenceHandle,
    },
    Machine,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub enum PropositionBody {
    #[default]
    Primitive,
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct PropositionApplication {
    pub proposition: SymbolHandle,
    pub name: Identifier,
    pub binder_arguments: Box<[PropositionBinderArgument]>,
    pub arguments: HandleSpan<ExpressionHandle>,
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct PropositionBinderArgument {
    pub kind: PropositionBinderArgumentKind,
    pub path: Box<[Identifier]>,
    pub const_literal: Option<numeric_literals::IntegerLiteral>,
    pub evidence_projection: Option<crate::source_state::expression::EvidenceProjection>,
    pub symbol: SymbolHandle,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, record_storage::Record)]
pub enum PropositionBinderArgumentKind {
    Type,
    Const,
    Machine,
}

impl PropositionBinderArgument {
    pub fn display_name(&self) -> String {
        display_binder_argument(self)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum NormalizedPropositionFormula {
    Proposition { label: String },
}

impl crate::source_state::TypedTrees {
    pub fn type_reference_mentions_any(
        &self,
        reference: TypeReferenceHandle,
        symbols: &[SymbolHandle],
    ) -> bool {
        type_reference_mentions_any(self, reference, symbols)
    }
}

fn type_reference_mentions_any(
    program: &crate::source_state::TypedTrees,
    type_reference: TypeReferenceHandle,
    symbols: &[SymbolHandle],
) -> bool {
    if symbols.is_empty() {
        return false;
    }
    if symbols.len() <= 64 {
        let mut references = SmallFreeInputMentions::new(program, symbols);
        crate::source_state::references::visit_type_reference(
            program,
            &mut references,
            type_reference,
        );
        return references.mentioned;
    }
    let mut references = LargeFreeInputMentions::new(program, symbols);
    crate::source_state::references::visit_type_reference(program, &mut references, type_reference);
    references.mentioned
}

const SMALL_VISITED_LIMIT: usize = 16;
const SMALL_VISITED_OVERFLOW_INITIAL_SLOTS: usize = 64;

#[inline]
fn masked_handle_slot_hash(arena_index: u32, generation: u32, shadow_mask: u64) -> u64 {
    let low = arena_index as u64;
    let generation_part = generation as u64;
    let mixed_a =
        shadow_mask ^ (low << 17) ^ (low >> 7) ^ (generation_part << 29) ^ (generation_part >> 3);
    let mixed_b = mixed_a ^ (mixed_a >> 33);
    mixed_b ^ (mixed_b >> 16)
}

trait HandleOrder: Copy + Eq {
    fn order_key(self) -> (u32, u32);
}

impl HandleOrder for TypeReferenceHandle {
    #[inline]
    fn order_key(self) -> (u32, u32) {
        (self.arena_index(), self.generation())
    }
}

impl HandleOrder for ExpressionHandle {
    #[inline]
    fn order_key(self) -> (u32, u32) {
        (self.arena_index(), self.generation())
    }
}

enum SmallVisited<H: HandleOrder> {
    Inline {
        entries: [(H, u64); SMALL_VISITED_LIMIT],
        len: usize,
    },
    Overflow {
        slots: Vec<Option<((u32, u32), u64)>>,
        count: usize,
    },
}

impl<H: HandleOrder> SmallVisited<H> {
    fn new(empty: H) -> Self {
        Self::Inline {
            entries: [(empty, 0); SMALL_VISITED_LIMIT],
            len: 0,
        }
    }

    fn insert_into_slots(slots: &mut [Option<((u32, u32), u64)>], key: ((u32, u32), u64)) -> bool {
        let mask = slots.len() - 1;
        let mut slot_index = (masked_handle_slot_hash(key.0.0, key.0.1, key.1) as usize) & mask;
        loop {
            match slots[slot_index] {
                None => {
                    slots[slot_index] = Some(key);
                    return true;
                }
                Some(existing) if existing == key => return false,
                Some(_) => {
                    slot_index = (slot_index + 1) & mask;
                }
            }
        }
    }

    fn rehash_slots(slots: &mut Vec<Option<((u32, u32), u64)>>, new_slot_count: usize) {
        let mut next_slots = vec![None; new_slot_count];
        let mask = new_slot_count - 1;
        for entry in slots.drain(..).flatten() {
            let mut slot_index =
                (masked_handle_slot_hash(entry.0.0, entry.0.1, entry.1) as usize) & mask;
            while next_slots[slot_index].is_some() {
                slot_index = (slot_index + 1) & mask;
            }
            next_slots[slot_index] = Some(entry);
        }
        *slots = next_slots;
    }

    fn insert(&mut self, handle: H, mask: u64) -> bool {
        let entry = (handle, mask);
        let key = (handle.order_key(), mask);
        match self {
            Self::Inline { entries, len } => {
                if entries[..*len].contains(&entry) {
                    return false;
                }
                if *len < SMALL_VISITED_LIMIT {
                    entries[*len] = entry;
                    *len += 1;
                    return true;
                }
                let mut slots = vec![None; SMALL_VISITED_OVERFLOW_INITIAL_SLOTS];
                let mut count = 0usize;
                for &(existing_handle, existing_mask) in &entries[..*len] {
                    if Self::insert_into_slots(
                        &mut slots,
                        (existing_handle.order_key(), existing_mask),
                    ) {
                        count += 1;
                    }
                }
                let inserted = Self::insert_into_slots(&mut slots, key);
                if inserted {
                    count += 1;
                }
                *self = Self::Overflow { slots, count };
                inserted
            }
            Self::Overflow { slots, count } => {
                if (*count + 1) * 2 > slots.len() {
                    let next_len = slots.len() * 2;
                    Self::rehash_slots(slots, next_len);
                }
                let inserted = Self::insert_into_slots(slots, key);
                if inserted {
                    *count += 1;
                }
                inserted
            }
        }
    }
}

struct SmallFreeInputMentions<'program, 'query> {
    program: &'program crate::source_state::TypedTrees,
    symbols: &'query [SymbolHandle],
    all_symbols_mask: u64,
    mentioned: bool,
    shadowed_mask: u64,
    pending_mask: u64,
    scopes: Vec<u64>,
    types: SmallVisited<TypeReferenceHandle>,
    expressions: SmallVisited<ExpressionHandle>,
}

impl<'program, 'query> SmallFreeInputMentions<'program, 'query> {
    fn new(
        program: &'program crate::source_state::TypedTrees,
        symbols: &'query [SymbolHandle],
    ) -> Self {
        let all_symbols_mask = if symbols.len() == 64 {
            u64::MAX
        } else {
            (1u64 << symbols.len()) - 1
        };
        Self {
            program,
            symbols,
            all_symbols_mask,
            mentioned: false,
            shadowed_mask: 0,
            pending_mask: 0,
            scopes: Vec::new(),
            types: SmallVisited::new(TypeReferenceHandle::invalid()),
            expressions: SmallVisited::new(ExpressionHandle::invalid()),
        }
    }

    #[inline]
    fn symbol_mask(&self, target: SymbolHandle) -> u64 {
        let mut mask = 0u64;
        for (idx, &symbol) in self.symbols.iter().enumerate() {
            if symbol == target {
                mask |= 1u64 << idx;
            }
        }
        mask
    }

    #[inline]
    fn can_find_free(&self) -> bool {
        !self.mentioned && self.shadowed_mask != self.all_symbols_mask
    }
}

impl Extend<SymbolHandle> for SmallFreeInputMentions<'_, '_> {
    fn extend<T: IntoIterator<Item = SymbolHandle>>(&mut self, symbols: T) {
        if !self.can_find_free() {
            return;
        }
        let unshadowed = !self.shadowed_mask;
        for symbol in symbols {
            if (self.symbol_mask(symbol) & unshadowed) != 0 {
                self.mentioned = true;
                return;
            }
        }
    }
}

impl crate::source_state::references::TypedReferences for SmallFreeInputMentions<'_, '_> {
    fn callable_signature(&mut self, signature: &crate::source_state::signature::StateSignature) {
        let mut mask = 0u64;
        for parameter in self.program.state_signature_type_parameters(signature) {
            mask |= self.symbol_mask(parameter.symbol);
        }
        for parameter in self.program.state_signature_parameters(signature) {
            mask |= self.symbol_mask(parameter.symbol);
        }
        if signature.symbol.is_valid() {
            mask |= self.symbol_mask(signature.symbol);
            if let Some(children) = self.program.symbols.child_handles(signature.symbol) {
                for child in children {
                    mask |= self.symbol_mask(child);
                }
            }
        }
        self.pending_mask = mask;
    }
    fn callable_signature_contents(
        &mut self,
        _: &crate::source_state::signature::StateSignature,
    ) -> bool {
        self.can_find_free()
    }
    fn callable_contract(
        &mut self,
        _: crate::source_state::callable_values::RuntimeCallableContractHandle,
    ) -> bool {
        self.can_find_free()
    }
    fn enter_lexical_scope(&mut self, _: SymbolHandle) {
        let added = std::mem::take(&mut self.pending_mask);
        self.scopes.push(self.shadowed_mask);
        self.shadowed_mask |= added;
    }
    fn leave_lexical_scope(&mut self) {
        self.shadowed_mask = self.scopes.pop().unwrap_or(0);
    }
    fn statement(&mut self, _: &crate::source_state::statement::StatementNode) -> bool {
        self.can_find_free()
    }
    fn type_reference(&mut self, reference: TypeReferenceHandle) -> bool {
        self.can_find_free() && self.types.insert(reference, self.shadowed_mask)
    }
    fn expression(&mut self, expression: ExpressionHandle) -> bool {
        self.can_find_free() && self.expressions.insert(expression, self.shadowed_mask)
    }
}

fn insert_scoped_handle<H: HandleOrder>(
    entries: &mut Vec<(H, Vec<SymbolHandle>)>,
    handle: H,
    bound: Vec<SymbolHandle>,
) -> bool {
    let target_handle = handle.order_key();
    match entries.binary_search_by(|(existing_handle, existing_bound)| {
        existing_handle
            .order_key()
            .cmp(&target_handle)
            .then_with(|| {
                existing_bound
                    .iter()
                    .map(|s| (s.arena_index(), s.generation()))
                    .cmp(bound.iter().map(|s| (s.arena_index(), s.generation())))
            })
    }) {
        Ok(_) => false,
        Err(slot) => {
            entries.insert(slot, (handle, bound));
            true
        }
    }
}

struct LargeFreeInputMentions<'program, 'query> {
    program: &'program crate::source_state::TypedTrees,
    symbols: &'query [SymbolHandle],
    mentioned: bool,
    scopes: Vec<Vec<SymbolHandle>>,
    pending_binders: Vec<SymbolHandle>,
    types: Vec<(TypeReferenceHandle, Vec<SymbolHandle>)>,
    expressions: Vec<(ExpressionHandle, Vec<SymbolHandle>)>,
}

impl<'program, 'query> LargeFreeInputMentions<'program, 'query> {
    fn new(
        program: &'program crate::source_state::TypedTrees,
        symbols: &'query [SymbolHandle],
    ) -> Self {
        Self {
            program,
            symbols,
            mentioned: false,
            scopes: Vec::new(),
            pending_binders: Vec::new(),
            types: Vec::new(),
            expressions: Vec::new(),
        }
    }
    fn context(&self) -> Vec<SymbolHandle> {
        if self.scopes.iter().all(Vec::is_empty) {
            return Vec::new();
        }
        let mut bound = self.scopes.iter().flatten().copied().collect::<Vec<_>>();
        bound.sort_unstable_by_key(|symbol| (symbol.arena_index(), symbol.generation()));
        bound.dedup();
        bound
    }
}

impl Extend<SymbolHandle> for LargeFreeInputMentions<'_, '_> {
    fn extend<T: IntoIterator<Item = SymbolHandle>>(&mut self, symbols: T) {
        if self.mentioned {
            return;
        }
        self.mentioned |= symbols.into_iter().any(|symbol| {
            self.symbols.contains(&symbol)
                && !self.scopes.iter().flatten().any(|bound| *bound == symbol)
        });
    }
}

impl crate::source_state::references::TypedReferences for LargeFreeInputMentions<'_, '_> {
    fn callable_signature(&mut self, signature: &crate::source_state::signature::StateSignature) {
        self.pending_binders.clear();
        for parameter in self.program.state_signature_type_parameters(signature) {
            if self.symbols.contains(&parameter.symbol) {
                self.pending_binders.push(parameter.symbol);
            }
        }
        for parameter in self.program.state_signature_parameters(signature) {
            if self.symbols.contains(&parameter.symbol) {
                self.pending_binders.push(parameter.symbol);
            }
        }
        if signature.symbol.is_valid() {
            if self.symbols.contains(&signature.symbol) {
                self.pending_binders.push(signature.symbol);
            }
            if let Some(children) = self.program.symbols.child_handles(signature.symbol) {
                for child in children {
                    if self.symbols.contains(&child) {
                        self.pending_binders.push(child);
                    }
                }
            }
        }
    }
    fn callable_signature_contents(
        &mut self,
        _: &crate::source_state::signature::StateSignature,
    ) -> bool {
        !self.mentioned
    }
    fn callable_contract(
        &mut self,
        _: crate::source_state::callable_values::RuntimeCallableContractHandle,
    ) -> bool {
        !self.mentioned
    }
    fn enter_lexical_scope(&mut self, _: SymbolHandle) {
        self.scopes.push(std::mem::take(&mut self.pending_binders));
    }
    fn leave_lexical_scope(&mut self) {
        self.scopes.pop();
    }
    fn statement(&mut self, _: &crate::source_state::statement::StatementNode) -> bool {
        !self.mentioned
    }
    fn type_reference(&mut self, reference: TypeReferenceHandle) -> bool {
        if self.mentioned {
            return false;
        }
        let context = self.context();
        insert_scoped_handle(&mut self.types, reference, context)
    }
    fn expression(&mut self, expression: ExpressionHandle) -> bool {
        if self.mentioned {
            return false;
        }
        let context = self.context();
        insert_scoped_handle(&mut self.expressions, expression, context)
    }
}

fn exact_binder_argument_identity(
    program: &crate::source_state::TypedTrees,
    argument: &PropositionBinderArgument,
) -> Option<String> {
    if argument.const_literal.is_some() || !argument.symbol.is_valid() {
        return None;
    }
    if matches!(
        program.symbols.get(argument.symbol).kind,
        symbols::SymbolKind::TypeParameter
            | symbols::SymbolKind::MachineParameter
            | symbols::SymbolKind::PropositionParameter
            | symbols::SymbolKind::PropositionMachineParameter
    ) {
        return None;
    }
    let identity = program.symbols.display_path(argument.symbol, "::");
    (!identity.is_empty()).then_some(identity)
}

fn binder_argument_identities_for_labels(
    program: &crate::source_state::TypedTrees,
    application: &PropositionApplication,
    binder_labels: &[String],
) -> Option<Vec<Option<String>>> {
    if application.binder_arguments.len() == binder_labels.len() {
        return Some(
            application
                .binder_arguments
                .iter()
                .map(|argument| exact_binder_argument_identity(program, argument))
                .collect(),
        );
    }
    application
        .binder_arguments
        .is_empty()
        .then(|| vec![None; binder_labels.len()])
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NormalizedPropositionApplicationIdentity {
    pub declaration: SymbolHandle,
    pub name: String,
    pub binder_arguments: Vec<NormalizedPropositionBinderArgument>,
    pub arguments: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NormalizedPropositionBinderArgument {
    pub kind: PropositionBinderArgumentKind,
    pub identity: String,
}

impl NormalizedPropositionFormula {
    pub fn identity_label(&self) -> String {
        match self {
            Self::Proposition { label } => format!("proposition:fact:{label}"),
        }
    }
}

pub type ProofLabelResult<T> =
    Result<T, crate::source_state::runtime_callable_identity::RuntimeCallableIdentityError>;

#[derive(Clone, Copy)]
pub enum ProofSubstitutions<'a> {
    None,
    BySymbol(&'a [(SymbolHandle, String)]),
    ByParameter(&'a [(SymbolHandle, String, String)]),
}

#[derive(Clone, Copy)]
pub struct PropositionLabels<'a> {
    pub binder_labels: &'a [String],
    pub argument_labels: &'a [String],
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct OwnedPropositionLabels {
    pub binder_labels: Vec<String>,
    pub argument_labels: Vec<String>,
}

impl OwnedPropositionLabels {
    pub fn borrow(&self) -> PropositionLabels<'_> {
        PropositionLabels {
            binder_labels: &self.binder_labels,
            argument_labels: &self.argument_labels,
        }
    }
}

impl crate::source_state::TypedTrees {
    pub fn try_normalize_nominal_proposition_application(
        &self,
        application: &PropositionApplication,
        labels: Option<PropositionLabels<'_>>,
    ) -> ProofLabelResult<Option<NormalizedPropositionApplicationIdentity>> {
        let rendered = self.proposition_labels(application)?;
        let labels = labels.unwrap_or_else(|| rendered.borrow());
        let (binder_labels, argument_labels) = (labels.binder_labels, labels.argument_labels);
        let Some(binder_identities) =
            binder_argument_identities_for_labels(self, application, binder_labels)
        else {
            return Ok(None);
        };
        self.normalize_nominal_proposition_application_inner(
            application,
            binder_labels,
            argument_labels,
            &binder_identities,
        )
    }

    fn normalize_nominal_proposition_application_inner(
        &self,
        application: &PropositionApplication,
        binder_labels: &[String],
        argument_labels: &[String],
        binder_identities: &[Option<String>],
    ) -> ProofLabelResult<Option<NormalizedPropositionApplicationIdentity>> {
        let Some(declaration) = self.proposition_definition_by_symbol(application.proposition)
        else {
            return Ok(None);
        };
        let binders = self.proposition_binders(declaration);
        let parameters = self.proposition_parameters(declaration);
        if binders.len() != binder_labels.len()
            || binders.len() != binder_identities.len()
            || parameters.len() != argument_labels.len()
        {
            return Ok(None);
        }
        let endpoint = || NormalizedPropositionApplicationIdentity {
            declaration: declaration.symbol,
            name: declaration.name.as_str().to_owned(),
            binder_arguments: binders
                .iter()
                .zip(binder_labels)
                .map(|(binder, identity)| NormalizedPropositionBinderArgument {
                    kind: match binder.kind {
                        PropositionBinderKind::Type => PropositionBinderArgumentKind::Type,
                        PropositionBinderKind::Const { .. } => PropositionBinderArgumentKind::Const,
                        PropositionBinderKind::Machine => PropositionBinderArgumentKind::Machine,
                    },
                    identity: identity.clone(),
                })
                .collect(),
            arguments: argument_labels.to_vec(),
        };
        Ok(Some(endpoint()))
    }

    pub fn try_render_proof_expression(
        &self,
        expression: ExpressionHandle,
        substitutions: ProofSubstitutions<'_>,
    ) -> ProofLabelResult<String> {
        match substitutions {
            ProofSubstitutions::None => render_expression(self, expression, &[], &[]),
            ProofSubstitutions::BySymbol(substitutions) => {
                render_expression(self, expression, substitutions, &[])
            }
            ProofSubstitutions::ByParameter(substitutions) => {
                let symbol_substitutions = substitutions
                    .iter()
                    .map(|(symbol, _, replacement)| (*symbol, replacement.clone()))
                    .collect::<Vec<_>>();
                let name_substitutions = substitutions
                    .iter()
                    .map(|(_, name, replacement)| (name.clone(), replacement.clone()))
                    .collect::<Vec<_>>();
                render_expression(self, expression, &symbol_substitutions, &name_substitutions)
            }
        }
    }

    pub fn proposition_labels(
        &self,
        application: &PropositionApplication,
    ) -> ProofLabelResult<OwnedPropositionLabels> {
        Ok(OwnedPropositionLabels {
            binder_labels: application
                .binder_arguments
                .iter()
                .map(display_binder_argument)
                .collect(),
            argument_labels: self
                .expression_table
                .expression_handles(application.arguments)
                .iter()
                .map(|argument| {
                    self.try_render_proof_expression(*argument, ProofSubstitutions::None)
                })
                .collect::<ProofLabelResult<Vec<_>>>()?,
        })
    }

    pub fn normalize_proposition_application(
        &self,
        application: &PropositionApplication,
        labels: Option<PropositionLabels<'_>>,
    ) -> Option<NormalizedPropositionFormula> {
        self.try_normalize_proposition_application(application, labels)
            .ok()
            .flatten()
    }

    pub fn try_normalize_proposition_application(
        &self,
        application: &PropositionApplication,
        labels: Option<PropositionLabels<'_>>,
    ) -> ProofLabelResult<Option<NormalizedPropositionFormula>> {
        let rendered = self.proposition_labels(application)?;
        let labels = labels.unwrap_or_else(|| rendered.borrow());
        let (binder_labels, argument_labels) = (labels.binder_labels, labels.argument_labels);
        let Some(binder_identities) =
            binder_argument_identities_for_labels(self, application, binder_labels)
        else {
            return Ok(None);
        };
        self.normalize_proposition_application_inner(
            application,
            binder_labels,
            argument_labels,
            &binder_identities,
        )
    }

    fn normalize_proposition_application_inner(
        &self,
        application: &PropositionApplication,
        binder_labels: &[String],
        argument_labels: &[String],
        binder_identities: &[Option<String>],
    ) -> ProofLabelResult<Option<NormalizedPropositionFormula>> {
        let declaration = self.proposition_definition_by_symbol(application.proposition);
        if declaration.is_none()
            && self.symbols.get(application.proposition).kind
                == symbols::SymbolKind::PropositionParameter
        {
            let Some(parameter_count) = self
                .data_type_parameters
                .iter()
                .map(|(_, parameter)| parameter)
                .find_map(|parameter| match &parameter.kind {
                    crate::source_state::data::TypeParameterKind::Proposition { contract }
                        if parameter.symbol == application.proposition =>
                    {
                        Some(contract.parameters.len())
                    }
                    _ => None,
                })
            else {
                return Ok(None);
            };
            if !binder_labels.is_empty() || parameter_count != argument_labels.len() {
                return Ok(None);
            }
            return Ok(Some(NormalizedPropositionFormula::Proposition {
                label: canonical_application_label(
                    application.name.as_str(),
                    binder_labels,
                    argument_labels,
                ),
            }));
        }
        let Some(declaration) = declaration else {
            return Ok(None);
        };
        let binders = self.proposition_binders(declaration);
        let parameters = self.proposition_parameters(declaration);
        if binders.len() != binder_labels.len()
            || binders.len() != binder_identities.len()
            || parameters.len() != argument_labels.len()
        {
            return Ok(None);
        }

        Ok(Some(NormalizedPropositionFormula::Proposition {
            label: canonical_application_label(
                declaration.name.as_str(),
                binder_labels,
                argument_labels,
            ),
        }))
    }
}

fn canonical_application_label(name: &str, binders: &[String], arguments: &[String]) -> String {
    let binder_suffix = if binders.is_empty() {
        String::new()
    } else {
        format!("<{}>", binders.join(","))
    };
    format!("{name}{binder_suffix}({})", arguments.join(","))
}

fn display_binder_argument(argument: &PropositionBinderArgument) -> String {
    if let Some(literal) = &argument.const_literal {
        return literal.to_string();
    }
    if let Some(projection) = &argument.evidence_projection {
        return format!("{}.{}", projection.term, projection.member);
    }
    argument.path.joined_path()
}

// Display helpers accept total callbacks. Discard their complete output
// when a child cannot be normalized, preserving the original failure.
fn with_fallible_children<T>(
    render: impl Fn(ExpressionHandle) -> ProofLabelResult<String>,
    display: impl FnOnce(&dyn Fn(ExpressionHandle) -> String) -> T,
) -> ProofLabelResult<T> {
    let failure = std::cell::Cell::new(None);
    let result = display(&|expression| match render(expression) {
        Ok(label) => label,
        Err(error) => {
            if failure.get().is_none() {
                failure.set(Some(error));
            }
            String::new()
        }
    });
    match failure.into_inner() {
        Some(error) => Err(error),
        None => Ok(result),
    }
}

fn render_expression(
    program: &crate::source_state::TypedTrees,
    expression: ExpressionHandle,
    substitutions: &[(SymbolHandle, String)],
    name_substitutions: &[(String, String)],
) -> ProofLabelResult<String> {
    use crate::source_state::expression::ExpressionNode;
    if !program.expression_table.expression_is_valid(expression) {
        return Err(crate::source_state::runtime_callable_identity::RuntimeCallableIdentityError::UnresolvedContractFact);
    }
    let render =
        |expression| render_expression(program, expression, substitutions, name_substitutions);
    Ok(match program.expression_table.expression(expression) {
        // A contract fact holds no block value.
        ExpressionNode::Block(_) => {
            return Err(crate::source_state::runtime_callable_identity::RuntimeCallableIdentityError::UnresolvedContractFact);
        }
        ExpressionNode::MachineValue(value) => {
            return program.runtime_machine_value_identity(value, substitutions);
        }
        ExpressionNode::Match(dispatch) => with_fallible_children(render, |render| {
            crate::source_state::expression::display_match(&program.expression_table, *dispatch, " => ", render)
        })?,
        ExpressionNode::SavedSubject(saved) => format!(
            "<saved subject #{}:{}>",
            saved.capture.arena_index(),
            saved.capture.generation()
        ),
        ExpressionNode::Atomic(atomic) => {
            let inputs = atomic.inputs().map(render).collect::<ProofLabelResult<Vec<_>>>()?;
            format!("atomic[{:?}]({})", atomic.ordering, inputs.join(", "))
        }
        ExpressionNode::ArrayLiteral(values) => format!(
            "[{}]",
            program
                .expression_table
                .expression_handles(*values)
                .iter()
                .map(|value| render(*value))
                .collect::<ProofLabelResult<Vec<_>>>()?
                .join(", ")
        ),
        ExpressionNode::Binary(binary) => format!(
            "{} {} {}",
            render(binary.left)?,
            binary.operator.display_name(),
            render(binary.right)?
        ),
        ExpressionNode::Boolean(value) => value.to_string(),
        ExpressionNode::Cast(cast) => format!(
            "({} as {})",
            render(cast.value)?,
            crate::source_state::expression::display_name_path(
                program
                    .expression_table
                    .name_path_members(cast.target_label),
                "::",
            )
        ),
        ExpressionNode::Call(call) => with_fallible_children(render, |render| {
            crate::source_state::expression::display_call_label(&program.expression_table, call, render)
        })?,
        ExpressionNode::Float(value) => value.to_string(),
        ExpressionNode::UndeterminedNaN(format) => {
            format!("<undetermined NaN {}>", format.name())
        }
        ExpressionNode::Indexed(indexed) => {
            format!(
                "{}[{}]",
                render(indexed.collection)?,
                render(indexed.index)?
            )
        }
        ExpressionNode::Integer(value) => value.to_string(),
        ExpressionNode::Member(member) => {
            format!("{}.{}", render(member.receiver)?, member.member)
        }
        ExpressionNode::Borrow(inner) => format!(
            "{}{}",
            inner.access.borrow_prefix(),
            render(inner.target)?
        ),
        ExpressionNode::Name(path) => {
            if let Some((_, replacement)) = substitutions
                .iter()
                .find(|(symbol, _)| *symbol == path.symbol || *symbol == path.head_symbol)
            {
                return Ok(replacement.clone());
            }
            let members = program.expression_table.name_path_members(path.members);
            if let Some(first) = members.first()
                && let Some((_, replacement)) = name_substitutions
                    .iter()
                    .find(|(name, _)| name == first.as_str())
            {
                return Ok(replacement.clone());
            }
            let selected = program
                .expression_table
                .name_path_member_symbols(path.member_symbols);
            if selected.len() == members.len()
                && selected.len() >= 2
                && selected.first() == Some(&path.head_symbol)
                && selected.last() == Some(&path.symbol)
                && selected.iter().all(|symbol| symbol.is_valid())
                && selected.windows(2).all(|pair| {
                    program
                        .symbols
                        .child_handles(pair[0])
                        .is_some_and(|mut children| children.any(|child| child == pair[1]))
                })
                && program.symbols.get(path.symbol).kind == symbols::SymbolKind::Variant
            {
                let label = with_fallible_children(render, |render| {
                    constructor_values::render(
                        program,
                        program.symbols.get(path.symbol).parent,
                        Some(path.symbol),
                        &[],
                        render,
                    )
                })?;
                return label.ok_or(crate::source_state::runtime_callable_identity::RuntimeCallableIdentityError::UnresolvedContractFact);
            }
            crate::source_state::expression::display_name_path(members, "::")
        }
        ExpressionNode::Range(range) => {
            match (range.start.is_valid(), range.end.is_valid()) {
                (true, true) => format!("{}..{}", render(range.start)?, render(range.end)?),
                (true, false) => format!("{}..", render(range.start)?),
                (false, true) => format!("..{}", render(range.end)?),
                (false, false) => "..".to_owned(),
            }
        }
        ExpressionNode::String(value) => format!("{value:?}"),
        ExpressionNode::StructLiteral(literal) => {
            with_fallible_children(render, |render| {
                constructor_values::render(
                    program,
                    literal.type_symbol,
                    literal.case_symbol,
                    program.expression_table.struct_fields(literal.fields),
                    render,
                )
            })?
            .ok_or(crate::source_state::runtime_callable_identity::RuntimeCallableIdentityError::UnresolvedContractFact)?
        }
        ExpressionNode::TypeExpression(reference) => {
            program.display_type_reference(*reference)
        }
        ExpressionNode::ZeroValue(_) => program.expression_table.display_name(expression),
        ExpressionNode::Unary(unary) => {
            format!(
                "{}{}",
                unary.operator.display_name(),
                render(unary.operand)?
            )
        }
    })
}
#[cfg(test)]
mod proof_label_tests;

#[cfg(test)]
mod small_visited_open_set_tests {
    use super::{SMALL_VISITED_LIMIT, SmallVisited};
    use crate::source_state::expression::ExpressionHandle;
    use arena::Handle;

    #[test]
    fn small_visited_spills_from_inline_to_open_addressed_table_and_rehashes() {
        let mut visited = SmallVisited::new(ExpressionHandle::invalid());
        for i in 1..=(SMALL_VISITED_LIMIT as u32) {
            let handle: ExpressionHandle = Handle::from_parts(i, 1);
            assert!(visited.insert(handle, 0b101));
            assert!(!visited.insert(handle, 0b101));
        }
        assert!(matches!(visited, SmallVisited::Inline { .. }));
        // Spill into open-addressed table and force rehashes beyond 64 slots.
        for i in 1..=80u32 {
            let handle: ExpressionHandle = Handle::from_parts(i, 2);
            assert!(visited.insert(handle, (i as u64) & 0xF));
            assert!(!visited.insert(handle, (i as u64) & 0xF));
        }
        assert!(matches!(
            visited,
            SmallVisited::Overflow { count, ref slots } if count == SMALL_VISITED_LIMIT + 80 && slots.len() >= 256
        ));
        // Previously inserted inline entries remain deduplicated after spill and rehash.
        for i in 1..=(SMALL_VISITED_LIMIT as u32) {
            let handle: ExpressionHandle = Handle::from_parts(i, 1);
            assert!(!visited.insert(handle, 0b101));
            assert!(visited.insert(handle, 0b111));
        }
    }
}
