// Path-sensitive custody and projection-geometry checker for content partition returns.
//
// `check` walks the machine's control-flow graph starting from `machine.entry`, splitting on
// disjunctive preconditions in `machine.requires`. Along each path, `Flow` tracks integer terms
// (`values`), branch predicates (`booleans`), structural record storage (`storage`), and ordering
// inequalities (`bounds`). Every law input starts in `held` paired with its active projection:
// - `DecomposeStructuralValue` moves a held record from `held` into `consumed` so its content must
//   reappear in records constructed by the body.
// - Direct calls either exchange held inputs for the callee's conserved output pieces (recorded as
//   a proven-separate group in `separated_spans`/`separated_keys`) or open a parameter via a
//   disposal wrapper (`opens_parameter`, e.g. `drop`).
// - At every `ReturnStructural`, all `held` records must be exhausted (either opened and rebuilt or
//   forwarded whole under the same projection), and `Measurements::conserve` verifies that original
//   content equals the returned pieces.
// Constructed-child `arrivals` across block edges are collected into `retained`, and any
// `(edge, place)` that fails to land in a returned output on any path is recorded in `lost` and
// removed at the end so casts are only licensed when every path delivers them.

// Scope boundary: loops are rejected (revisiting a block requires a loop invariant), path
// exploration is capped by a 65,536-unit work budget (`remaining`) and 128-level expression/
// precondition nesting depth, and unexamined cleanup calls on terminators are refused.

mod measurements;
#[cfg(test)]
mod tests;
use super::intervals::Bounds;
use measurements::Measurements;
use semantic_vocabulary::{
    BlockId, CanonicalStructuralPathSegment as Segment, ContentAlgebra,
    ContentProjectionExpression, ContentProjectionIdentity, ContentProjectionScalar, EdgeId,
    IntegerMathTerm as Term, IntegerSign, IntegerValue, PlaceId, Proposition, ScalarTerm,
    ScalarType, StructuralDomainId, StructuralFieldId, StructuralTypeId, ValueId,
};
use std::rc::Rc;
use terminal_psi::{
    Operation, OperationKind as Op, RecordFieldValue, StructuralAccess, StructuralArgument,
    StructuralPathSegment as Path, TerminalMachine, TerminalModule, Terminator,
};

type Checked<T> = Result<T, &'static str>;

/// A tracked record that does not descend from the law's inputs.
pub(super) static OUTSIDE_CUSTODY: &str =
    "content law opens a record that does not descend from its inputs";

pub(super) struct Input {
    pub(super) place: PlaceId,
    pub(super) projection: ContentProjectionIdentity,
}

pub(super) struct Output<'a> {
    pub(super) path: Vec<Path>,
    pub(super) domain: StructuralDomainId,
    pub(super) projection: ContentProjectionIdentity,
    pub(super) expression: &'a ContentProjectionExpression,
}

// Global identities may be sparse. Branches clone only the rows this path has seen.
#[derive(Clone)]
struct Rows<Id, T> {
    local: arena::FlatFnvMap<u64, Id>,
    rows: arena::IdTable<Id, T>,
}

impl<Id, T> Default for Rows<Id, T> {
    fn default() -> Self {
        Self {
            local: arena::FlatFnvMap::default(),
            rows: arena::IdTable::default(),
        }
    }
}

impl<Id: arena::NumericId, T> Rows<Id, T> {
    fn len(&self) -> usize {
        self.rows.len()
    }

    fn get(&self, id: &Id) -> Option<&T> {
        self.rows.get(*self.local.get(id.get())?)
    }

    fn insert(&mut self, id: Id, value: T) -> Checked<Option<T>> {
        if let Some(&local) = self.local.get(id.get()) {
            let row = self
                .rows
                .get_mut(local)
                .ok_or("missing dense partition identity")?;
            return Ok(Some(std::mem::replace(row, value)));
        }
        let local = self.rows.push(value);
        self.local.insert(id.get(), local);
        Ok(None)
    }
}

#[derive(Clone)]
enum Slot {
    Scalar(Term),
    Record(Record),
}

#[derive(Clone)]
struct Record {
    ty: StructuralTypeId,
    fields: Fields,
}

#[derive(Clone)]
enum Fields {
    /// A record this body received whole, as a parameter or a call result.
    /// Its fields are read as observations of that place and path.
    Stored(PlaceId, Vec<Segment>),
    Built(PlaceId, Rc<Rows<StructuralFieldId, Slot>>), // Record assembled here; `PlaceId` is its construction origin.
}

/// The place and path that identify a received record through every move.
type Key = (PlaceId, Vec<Segment>);

fn projection_expression<'a>(
    module: &'a TerminalModule,
    carrier: StructuralTypeId,
    projection: ContentProjectionIdentity,
    algebra: &ContentAlgebra,
) -> Checked<&'a ContentProjectionExpression> {
    crate::exactly_one::exactly_one(module.types.structural_domains.iter(), |domain| {
        domain.carrier == carrier
            && domain
                .content_projection
                .as_ref()
                .is_some_and(|owner| owner.identity == projection && owner.algebra == *algebra)
    })
    .and_then(|domain| domain.content_projection.as_ref())
    .map(|owner| &owner.expression)
    .ok_or("content projection has no exact owner expression")
}

impl Rows<StructuralFieldId, Slot> {
    fn initialize(&mut self, field: StructuralFieldId, value: Slot) -> Checked<()> {
        if self.insert(field, value)?.is_some() {
            return Err("partition field is initialized twice");
        }
        Ok(())
    }
}

impl Record {
    fn key(&self) -> Option<Key> {
        match &self.fields {
            Fields::Stored(root, path) => Some((*root, path.clone())),
            Fields::Built(..) => None,
        }
    }

    fn child(
        &self,
        module: &TerminalModule,
        selected: impl Fn(&terminal_psi::StructuralFieldDeclaration) -> bool,
    ) -> Checked<Slot> {
        let field = module
            .structural_type(self.ty)
            .and_then(|ty| ty.shape.direct_fields())
            .and_then(|fields| fields.iter().find(|field| selected(field)))
            .ok_or("content projection selects an absent field")?;
        self.field_slot(field)
    }

    fn field_slot(&self, field: &terminal_psi::StructuralFieldDeclaration) -> Checked<Slot> {
        let erased_integer = match field.field_type {
            terminal_psi::StructuralFieldType::Erased {
                scalar: Some(ScalarType::Integer(integer)),
                ..
            } => Some(integer),
            _ => None,
        };
        match &self.fields {
            Fields::Built(origin, fields) => {
                if let Some(slot) = fields.get(&field.id) {
                    Ok(slot.clone())
                } else if let Some(integer) = erased_integer {
                    Ok(Slot::Scalar(embed(ScalarTerm::integer_field_path(
                        *origin,
                        vec![Segment::Field(field.id)],
                        integer,
                    ))?))
                } else {
                    Err("returned record has no initializer for an projected field")
                }
            }
            Fields::Stored(root, path) => {
                let mut path = path.clone();
                path.push(Segment::Field(field.id));
                if let Some(integer) = field
                    .field_type
                    .scalar_type()
                    .and_then(|scalar| match scalar {
                        ScalarType::Integer(integer) => Some(integer),
                        _ => None,
                    })
                    .or(erased_integer)
                {
                    Ok(Slot::Scalar(embed(ScalarTerm::integer_field_path(
                        *root, path, integer,
                    ))?))
                } else if let terminal_psi::StructuralFieldType::Structural(ty) = field.field_type {
                    Ok(Slot::Record(Record {
                        ty,
                        fields: Fields::Stored(*root, path),
                    }))
                } else {
                    Err("content projection selects a noninteger field")
                }
            }
        }
    }

    fn select(&self, module: &TerminalModule, path: &[Path]) -> Checked<Slot> {
        let mut slot = Slot::Record(self.clone());
        for step in path {
            let (Slot::Record(record), Path::Field(identity)) = (slot, step) else {
                return Err("content projection requires a named record field");
            };
            slot = record.child(module, |field| field.identity == *identity)?;
        }
        Ok(slot)
    }
}

fn embed(term: ScalarTerm) -> Checked<Term> {
    Term::embed(term).ok_or("projected value is not an integer observation")
}

fn normalize_entry_scalar_term(term: &ScalarTerm) -> ScalarTerm {
    match term {
        ScalarTerm::IntegerField {
            version: semantic_vocabulary::ContentPlaceVersion::Entry,
            root,
            path,
            scalar_type,
        } => ScalarTerm::integer_field_path(*root, path.clone(), *scalar_type),
        other => other.clone(),
    }
}

fn normalize_entry_math_term(term: &Term, depth: usize) -> Checked<Term> {
    if depth > 128 {
        return Err("partition precondition exceeds its nesting budget");
    }
    Ok(match term {
        Term::Embed(scalar) => embed(normalize_entry_scalar_term(scalar))?,
        Term::Add(left, right) => Term::Add(
            Box::new(normalize_entry_math_term(left, depth + 1)?),
            Box::new(normalize_entry_math_term(right, depth + 1)?),
        ),
        Term::Subtract(left, right) => Term::Subtract(
            Box::new(normalize_entry_math_term(left, depth + 1)?),
            Box::new(normalize_entry_math_term(right, depth + 1)?),
        ),
        Term::Multiply(left, right) => Term::Multiply(
            Box::new(normalize_entry_math_term(left, depth + 1)?),
            Box::new(normalize_entry_math_term(right, depth + 1)?),
        ),
        other => other.clone(),
    })
}

/// Exact fixed-width arithmetic in a precondition denotes its mathematical
/// value, so `right.base == left.base + left.length` relates the same
/// endpoints as the projection's `embed(base) + embed(length)`.
fn embed_exact(term: &ScalarTerm, depth: usize) -> Checked<Term> {
    if depth > 128 {
        return Err("partition precondition exceeds its nesting budget");
    }
    let pair = |left: &ScalarTerm, right: &ScalarTerm| -> Checked<(Box<Term>, Box<Term>)> {
        Ok((
            Box::new(embed_exact(left, depth + 1)?),
            Box::new(embed_exact(right, depth + 1)?),
        ))
    };
    Ok(match term {
        ScalarTerm::ExactIntegerAdd { left, right, .. } => {
            let (left, right) = pair(left, right)?;
            Term::Add(left, right)
        }
        ScalarTerm::ExactIntegerSubtract { left, right, .. } => {
            let (left, right) = pair(left, right)?;
            Term::Subtract(left, right)
        }
        other => embed(normalize_entry_scalar_term(other))?,
    })
}

fn checked(term: Term) -> Checked<Term> {
    closed_predicates::check_integer_math_term_size(&term, &term)
        .map_err(|_| "projected expression exceeds its proof budget")?;
    Ok(term)
}

#[derive(Clone)]
enum Boolean {
    Literal(bool),
    Less(Term, Term),
    AtMost(Term, Term),
    Equal(Term, Term),
    Not(std::sync::Arc<Boolean>),
}

impl Boolean {
    fn known(&self, bounds: &Bounds) -> Checked<Option<bool>> {
        use std::cmp::Ordering;
        Ok(match self {
            Self::Literal(value) => Some(*value),
            Self::Equal(left, right) => bounds
                .compare(left, right)?
                .map(|order| order == Ordering::Equal),
            Self::Less(left, right) => bounds
                .compare(left, right)?
                .map(|order| order == Ordering::Less),
            Self::AtMost(left, right) => bounds
                .compare(left, right)?
                .map(|order| order != Ordering::Greater),
            Self::Not(inner) => inner.known(bounds)?.map(|value| !value),
        })
    }

    fn assume(&self, value: bool, bounds: &mut Bounds) {
        match (self, value) {
            (Self::Not(inner), value) => inner.assume(!value, bounds),
            (Self::Less(left, right) | Self::AtMost(left, right), true) => {
                bounds.order(left.clone(), right.clone())
            }
            (Self::Less(left, right) | Self::AtMost(left, right), false) => {
                bounds.order(right.clone(), left.clone())
            }
            (Self::Equal(left, right), true) => {
                bounds.order(left.clone(), right.clone());
                bounds.order(right.clone(), left.clone());
            }
            (Self::Literal(..) | Self::Equal(..), _) => {}
        }
    }
}

#[derive(Clone)]
struct SortedMap<K, V>(Vec<(K, V)>);

impl<K, V> Default for SortedMap<K, V> {
    fn default() -> Self {
        Self(Vec::new())
    }
}

impl<K: Ord, V> SortedMap<K, V> {
    fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    fn len(&self) -> usize {
        self.0.len()
    }

    fn get(&self, key: &K) -> Option<&V> {
        self.0
            .binary_search_by(|(entry_key, _)| entry_key.cmp(key))
            .ok()
            .map(|position| &self.0[position].1)
    }

    fn insert(&mut self, key: K, value: V) -> Option<V> {
        if !self
            .0
            .last()
            .is_some_and(|(last_key, _)| !(*last_key < key))
        {
            self.0.push((key, value));
            return None;
        }
        match self
            .0
            .binary_search_by(|(entry_key, _)| entry_key.cmp(&key))
        {
            Ok(position) => Some(std::mem::replace(&mut self.0[position].1, value)),
            Err(position) => {
                self.0.insert(position, (key, value));
                None
            }
        }
    }

    fn remove(&mut self, key: &K) -> Option<V> {
        self.0
            .binary_search_by(|(entry_key, _)| entry_key.cmp(key))
            .ok()
            .map(|position| self.0.remove(position).1)
    }

    fn iter(&self) -> impl Iterator<Item = (&K, &V)> {
        self.0.iter().map(|(key, value)| (key, value))
    }
}

#[derive(Clone, Default)]
struct Flow {
    values: Rows<ValueId, Term>, // Known mathematical integer terms for scalar SSA values.
    booleans: Rows<ValueId, Boolean>, // Tracked comparison predicates for branch pruning and assumption.
    storage: Rows<PlaceId, Record>,   // Current record value held in each structural place.
    bounds: Bounds,                   // Accumulated ordering and nonnegativity facts on this path.
    // Received records whose content this proof must still account for: the
    // law's inputs, then the pieces each conserving call returns for them,
    // each paired with its active content projection.
    held: SortedMap<Key, ContentProjectionIdentity>,
    // Held records this body opened, paired with their active projection.
    // Their content must reappear in the records it builds.
    consumed: Vec<(Record, ContentProjectionIdentity)>,
    // The pieces each conserving call returned together, packed into one flat
    // sorted-run CSR table (`separated_spans` indexes into `separated_keys`).
    // The callee's law already proves each group separate from one another.
    separated_spans: Vec<(usize, usize)>,
    separated_keys: Vec<Key>,
    // Locals declared without a value. A whole-value store fills one once.
    vacant: arena::IdSet<PlaceId>,
    // Exact arrivals of constructed children, including the destination of a
    // qualification-changing edge. Construction identity survives owned moves.
    arrivals: SortedMap<(EdgeId, PlaceId), PlaceId>,
}

impl Flow {
    fn has_separated_group(&self, forwarded: &[Key]) -> bool {
        self.separated_spans
            .iter()
            .any(|&(start_index, end_index)| {
                end_index - start_index == forwarded.len()
                    && self.separated_keys[start_index..end_index] == *forwarded
            })
    }

    fn number(&self, id: ValueId) -> Checked<Term> {
        self.values
            .get(&id)
            .cloned()
            .ok_or("projected field has no checked scalar origin")
    }

    fn record(&self, module: &TerminalModule, root: PlaceId, path: &[Path]) -> Checked<Record> {
        let slot = self
            .storage
            .get(&root)
            .ok_or("projected field has no original record")?
            .select(module, path)?;
        match slot {
            Slot::Record(record) => Ok(record),
            _ => Err("interval output path does not name a record"),
        }
    }

    fn argument(&self, module: &TerminalModule, arg: &StructuralArgument) -> Checked<Record> {
        if arg.access != StructuralAccess::Owned {
            return Err("content partition crosses a borrowed result");
        }
        self.record(module, arg.place, &arg.path)
    }

    /// Opening a held record ends its wrapper and leaves its content to the
    /// records this body builds.
    fn open(&mut self, record: Record) -> Checked<()> {
        let Some(key) = record.key() else {
            return Err("content partition opens a record it does not track");
        };
        let Some(projection) = self.held.remove(&key) else {
            return Err(OUTSIDE_CUSTODY);
        };
        self.consumed.push((record, projection));
        Ok(())
    }

    /// A direct call can take held records by value. The callee's own
    /// conservation law, proved against its body, exchanges them for the
    /// pieces it returns; a callee that only opens one, such as core `drop`,
    /// ends that wrapper as an authored destructuring pattern would. Any
    /// other callee could keep the claim alive beside the returned pieces.
    fn call(
        &mut self,
        module: &TerminalModule,
        types: crate::descriptor_lifetimes::locations::IndexedOrSlice<'_>,
        operation: &Operation,
        algebra: &ContentAlgebra,
    ) -> Checked<()> {
        let callee = operation
            .kind
            .direct_callee()
            .and_then(|id| module.machine(id))
            .ok_or("partition call names an absent machine")?;
        let arguments = operation.kind.structural_arguments();
        if arguments.len() != callee.structural_parameters.len() {
            return Err("partition call changes its structural arity");
        }
        let laws = callee
            .ensures
            .iter()
            .filter_map(|clause| match &clause.proposition {
                Proposition::ContentConservation(law) if law.algebra() == algebra => {
                    super::Exchange::read(law)
                }
                _ => None,
            })
            .collect::<Vec<_>>();
        let mut exchanged = Vec::new();
        for (argument, formal) in arguments.iter().zip(&callee.structural_parameters) {
            let record = self.argument(module, argument)?;
            if formal.access != StructuralAccess::Owned {
                return Err("partition call does not take its argument by value");
            }
            let Some((key, held_projection)) = record
                .key()
                .and_then(|key| self.held.get(&key).copied().map(|proj| (key, proj)))
            else {
                if matches!(record.fields, Fields::Built(..)) {
                    return Err("content partition passes a constructed record to a call");
                }
                continue;
            };
            let conserving = laws
                .iter()
                .filter(|law| {
                    law.inputs.iter().any(|input| {
                        input.place.root == formal.place && input.projection == held_projection
                    })
                })
                .count();
            if conserving == 1 {
                self.held.remove(&key);
                exchanged.push((formal.place, held_projection));
            } else if conserving == 0 && opens_parameter(module, types, callee, formal.place, 0)? {
                self.open(record)?;
            } else {
                return Err(
                    "content partition passes held content to a call that neither conserves nor opens it",
                );
            }
        }
        let result = operation.result.as_structural();
        let returned = result.map(|result| Record {
            ty: result.structural_type,
            fields: Fields::Stored(result.place, Vec::new()),
        });
        for law in &laws {
            let supplied = law
                .inputs
                .iter()
                .filter(|input| exchanged.contains(&(input.place.root, input.projection)))
                .count();
            if supplied == 0 {
                continue;
            }
            let (Some(result), Some(returned), Some(declared)) =
                (result, &returned, callee.result.structural())
            else {
                return Err("conserving call has no owned structural result");
            };
            if supplied != law.inputs.len() {
                return Err("conserving call receives content this partition does not hold");
            }
            let group_start = self.separated_keys.len();
            self.separated_keys.reserve(law.outputs.len());
            for output in &law.outputs {
                let path = (output.place.root == declared.place)
                    .then(|| {
                        crate::content_transformations::structural_path(
                            types,
                            &module.identities,
                            result.structural_type,
                            &output.place.segments,
                        )
                    })
                    .flatten()
                    .ok_or("conserving call names an unknown returned piece")?;
                let Slot::Record(piece) = returned.select(module, &path)? else {
                    return Err("conserving call returns a scalar piece");
                };
                let key = piece
                    .key()
                    .filter(|key| self.held.insert(key.clone(), output.projection).is_none())
                    .ok_or("conserving call returns the same piece more than once")?;
                self.separated_keys.push(key);
            }
            let group_slice = &mut self.separated_keys[group_start..];
            if group_slice.len() > 1 && !group_slice.is_sorted() {
                group_slice.sort();
            }
            self.separated_spans
                .push((group_start, self.separated_keys.len()));
        }
        if let (Some(result), Some(returned)) = (result, returned) {
            self.storage.insert(result.place, returned)?;
        } else if let Some(result) = operation.result.as_scalar()
            && let ScalarType::Integer(integer) = result.scalar_type
        {
            let term = embed(ScalarTerm::Value {
                id: result.id,
                scalar_type: result.scalar_type,
            })?;
            if integer.sign() == IntegerSign::Unsigned {
                self.bounds.nonnegative(term.clone());
            }
            self.values.insert(result.id, term)?;
            self.assume_scalar_guarantees(operation, callee, &result)?;
        }
        Ok(())
    }

    /// A callee's scalar guarantees hold of its result at the call, with its
    /// formals read as the actual arguments. A guarantee that names anything
    /// else, such as a structural place, is left out.
    fn assume_scalar_guarantees(
        &mut self,
        operation: &Operation,
        callee: &TerminalMachine,
        result: &terminal_psi::ValueDeclaration,
    ) -> Checked<()> {
        let (Op::Call { arguments, .. }
        | Op::CallStructuralScalar { arguments, .. }
        | Op::CallStructuralWithScalarArguments { arguments, .. }) = &operation.kind
        else {
            return Ok(());
        };
        let terminal_psi::TerminalMachineResult::Scalar(declared) = &callee.result else {
            return Ok(());
        };
        if arguments.len() != callee.parameters.len() {
            return Ok(());
        }
        let mut bindings: Vec<(ValueId, ScalarTerm)> = arguments
            .iter()
            .zip(&callee.parameters)
            .map(|(actual, formal)| {
                (
                    formal.id,
                    ScalarTerm::Value {
                        id: *actual,
                        scalar_type: formal.scalar_type,
                    },
                )
            })
            .collect();
        bindings.push((
            declared.id,
            ScalarTerm::Value {
                id: result.id,
                scalar_type: result.scalar_type,
            },
        ));
        if bindings.len() > 1 && !bindings.windows(2).all(|pair| pair[0].0 < pair[1].0) {
            if !bindings.is_sorted_by_key(|(id, _)| *id) {
                bindings.sort_by_key(|(id, _)| *id);
            }
            let mut write_cursor = 0usize;
            for read_cursor in 1..bindings.len() {
                if bindings[read_cursor].0 == bindings[write_cursor].0 {
                    bindings.swap(write_cursor, read_cursor);
                } else {
                    write_cursor += 1;
                    if write_cursor != read_cursor {
                        bindings.swap(write_cursor, read_cursor);
                    }
                }
            }
            bindings.truncate(write_cursor + 1);
        }
        let bindings = SortedMap(bindings);
        // The guarantee names each argument by its value; relate that value
        // to the term this flow already knows it by.
        for (actual, formal) in arguments.iter().zip(&callee.parameters) {
            let named = Term::embed(ScalarTerm::Value {
                id: *actual,
                scalar_type: formal.scalar_type,
            });
            if let (Some(named), Some(known)) = (named, self.values.get(actual).cloned()) {
                self.bounds.order(named.clone(), known.clone());
                self.bounds.order(known, named);
            }
        }
        for clause in &callee.ensures {
            let unbound = std::cell::Cell::new(false);
            let guarantee = crate::substitution::substitute_proposition_values_with(
                &clause.proposition,
                &|value| {
                    let term = bindings.get(&value);
                    if term.is_none() {
                        unbound.set(true);
                    }
                    term
                },
            )?;
            if !unbound.get() {
                self.assume_requirement(&guarantee)?;
            }
        }
        Ok(())
    }

    fn operation(
        &mut self,
        module: &TerminalModule,
        types: crate::descriptor_lifetimes::locations::IndexedOrSlice<'_>,
        operation: &Operation,
        algebra: &ContentAlgebra,
    ) -> Checked<()> {
        let scalar = |flow: &mut Self, value| -> Checked<()> {
            let result = operation
                .result
                .as_scalar()
                .ok_or("partition scalar operation has no result")?;
            let value = checked(value)?;
            if matches!(result.scalar_type, ScalarType::Integer(integer) if integer.sign() == IntegerSign::Unsigned)
            {
                flow.bounds.nonnegative(value.clone());
            }
            flow.values.insert(result.id, value)?;
            Ok(())
        };
        let boolean = |flow: &mut Self, value| -> Checked<()> {
            let result = operation
                .result
                .as_scalar()
                .ok_or("partition comparison has no result")?;
            flow.booleans.insert(result.id, value)?;
            Ok(())
        };
        match &operation.kind {
            Op::DecomposeStructuralValue { subject: opened } => {
                let record = self.argument(module, opened)?;
                self.open(record)
            }
            kind if kind.direct_callee().is_some() => self.call(module, types, operation, algebra),
            // A boundary call given only scalars and returning nothing can
            // neither receive nor produce a record.
            Op::BoundaryCall {
                structural_arguments,
                ..
            } if structural_arguments.is_empty()
                && operation.result == terminal_psi::OperationResult::Unit =>
            {
                Ok(())
            }
            Op::PrimitiveScalarRead { source, path } => {
                let record = self
                    .storage
                    .get(source)
                    .ok_or("partition read has no known source")?;
                let Slot::Scalar(term) = record.select(module, path)? else {
                    return Err("partition read is not scalar");
                };
                scalar(self, term)
            }
            Op::IntegerConstant { value } => scalar(self, Term::literal(*value)),
            Op::ExactIntegerAdd { left, right, .. } => scalar(
                self,
                Term::Add(
                    Box::new(self.number(*left)?),
                    Box::new(self.number(*right)?),
                ),
            ),
            Op::ExactIntegerSubtract { left, right, .. } => scalar(
                self,
                Term::Subtract(
                    Box::new(self.number(*left)?),
                    Box::new(self.number(*right)?),
                ),
            ),
            Op::IntegerLessThan { left, right } => boolean(
                self,
                Boolean::Less(self.number(*left)?, self.number(*right)?),
            ),
            Op::IntegerLessOrEqual { left, right } => boolean(
                self,
                Boolean::AtMost(self.number(*left)?, self.number(*right)?),
            ),
            Op::IntegerEqual { left, right } => boolean(
                self,
                Boolean::Equal(self.number(*left)?, self.number(*right)?),
            ),
            Op::BooleanConstant { value } => boolean(self, Boolean::Literal(*value)),
            Op::BooleanEqual { left, right } => {
                // A boolean this proof knows nothing about, such as a `bool`
                // parameter, decides no geometry: both branches are checked.
                let (Some(left_predicate), Some(right_predicate)) =
                    (self.booleans.get(left), self.booleans.get(right))
                else {
                    return Ok(());
                };
                let Some(predicate) = (match (left_predicate, right_predicate) {
                    (Boolean::Literal(true), other) | (other, Boolean::Literal(true)) => {
                        Some(other.clone())
                    }
                    (Boolean::Literal(false), other) | (other, Boolean::Literal(false)) => {
                        Some(match other {
                            Boolean::Not(inner) => inner.as_ref().clone(),
                            negated => Boolean::Not(std::sync::Arc::new(negated.clone())),
                        })
                    }
                    _ => None,
                }) else {
                    return Ok(());
                };
                boolean(self, predicate)
            }
            Op::EstablishRecord { fields } => {
                let out = operation
                    .result
                    .as_structural()
                    .ok_or("partition constructor has no record")?;
                let mut initialized = Rows::default();
                for field in fields {
                    let value = match &field.value {
                        RecordFieldValue::Uninitialized => continue,
                        RecordFieldValue::Scalar { value, .. }
                        | RecordFieldValue::PendingScalar { value } => {
                            Slot::Scalar(self.number(*value)?)
                        }
                        RecordFieldValue::Structural(arg) => {
                            Slot::Record(self.argument(module, arg)?)
                        }
                    };
                    initialized.initialize(field.field, value)?;
                }
                self.storage.insert(
                    out.place,
                    Record {
                        ty: out.structural_type,
                        fields: Fields::Built(out.place, Rc::new(initialized)),
                    },
                )?;
                Ok(())
            }
            Op::MoveStructuralValue { source } => {
                let out = operation
                    .result
                    .as_structural()
                    .ok_or("partition move has no result")?;
                let record = self.argument(module, source)?;
                self.storage.insert(out.place, record)?;
                Ok(())
            }
            // `let name: T = value;` declares a home and then fills it whole.
            // The home holds the same record afterwards, like an owned move.
            Op::EstablishStructuralLocal {} => {
                let out = operation
                    .result
                    .as_structural()
                    .ok_or("partition local has no home")?;
                self.vacant.insert(out.place);
                Ok(())
            }
            Op::StoreStructuralField {
                disposition: terminal_psi::StructuralStoreDisposition::Vacant,
                destination,
                path,
                field: None,
                value,
                ..
            } if path.is_empty()
                && self.vacant.contains(*destination)
                && self.storage.get(destination).is_none() =>
            {
                let record = self.argument(module, value)?;
                self.storage.insert(*destination, record)?;
                Ok(())
            }
            Op::MoveStructuralField {
                source,
                path,
                field,
            } => {
                let out = operation
                    .result
                    .as_structural()
                    .ok_or("partition field move has no result")?;
                let mut slot = self
                    .storage
                    .get(source)
                    .ok_or("partition field move has no known source")?
                    .select(module, path)?;
                if let (Slot::Record(record), Some(field)) = (&slot, field) {
                    slot = record.child(module, |declared| declared.id == *field)?;
                }
                let Slot::Record(record) = slot else {
                    return Err("partition field move does not name a record");
                };
                self.storage.insert(out.place, record)?;
                Ok(())
            }
            _ => Err("content partition has an operation with unproved custody or geometry"),
        }
    }

    fn assume_requirement(&mut self, proposition: &Proposition) -> Checked<()> {
        let Some((left, right, equal)) = (match proposition {
            Proposition::Equal(left, right)
            | Proposition::LessOrEqual(left, right)
            | Proposition::LessThan(left, right) => {
                let (Ok(embedded_left), Ok(embedded_right)) =
                    (embed_exact(left, 0), embed_exact(right, 0))
                else {
                    return Ok(());
                };
                if closed_predicates::check_integer_math_term_size(&embedded_left, &embedded_right)
                    .is_err()
                {
                    return Ok(());
                }
                Some((
                    embedded_left,
                    embedded_right,
                    matches!(proposition, Proposition::Equal(..)),
                ))
            }
            Proposition::IntegerMathEqual(left, right)
            | Proposition::IntegerMathLessOrEqual(left, right)
            | Proposition::IntegerMathLessThan(left, right) => {
                closed_predicates::check_integer_math_term_size(left, right)
                    .map_err(|_| "interval assumption exceeds its proof budget")?;
                Some((
                    normalize_entry_math_term(left, 0)?,
                    normalize_entry_math_term(right, 0)?,
                    matches!(proposition, Proposition::IntegerMathEqual(..)),
                ))
            }
            _ => None,
        }) else {
            return Ok(());
        };
        if equal {
            self.bounds.order(right.clone(), left.clone());
        }
        self.bounds.order(left, right);
        Ok(())
    }

    fn coordinate(
        &mut self,
        module: &TerminalModule,
        types: crate::descriptor_lifetimes::locations::IndexedOrSlice<'_>,
        record: &Record,
        expression: &ContentProjectionScalar,
        depth: usize,
    ) -> Checked<Term> {
        use ContentProjectionScalar as Expr;
        if depth > 128 {
            return Err("content projection expression is too deep");
        }
        let next = |flow: &mut Self, subexpression| {
            flow.coordinate(module, types, record, subexpression, depth + 1)
                .map(Box::new)
        };
        checked(match expression {
            Expr::RuntimeScalarEmbedding(names) => {
                let (_, value_type) = crate::domain_preservation::content_scalar_path(
                    types,
                    &module.identities,
                    record.ty,
                    names,
                )
                .ok_or("content owner projection has an unknown scalar field")?;
                let ScalarType::Integer(integer) = value_type else {
                    return Err("content owner projection is not integer-valued");
                };
                if integer.sign() != IntegerSign::Unsigned {
                    return Err("content owner projection needs an unsigned observation");
                }
                let path = names
                    .iter()
                    .map(|name| {
                        module
                            .identities
                            .index_of(name)
                            .map(Path::Field)
                            .ok_or("content owner projection has an unknown field identity")
                    })
                    .collect::<Checked<Vec<_>>>()?;
                let Slot::Scalar(term) = record.select(module, &path)? else {
                    return Err("content owner projection did not read a scalar");
                };
                self.bounds.nonnegative(term.clone());
                term
            }
            Expr::Natural(lit) => Term::literal(IntegerValue::Unsigned(
                lit.parse::<u128>()
                    .map_err(|_| "projection literal exceeds the supported projection budget")?,
            )),
            Expr::Successor(operand) => Term::Add(
                next(self, operand)?,
                Box::new(Term::literal(IntegerValue::Unsigned(1))),
            ),
            Expr::Add(left, right) => Term::Add(next(self, left)?, next(self, right)?),
            Expr::Subtract(left, right) => Term::Subtract(next(self, left)?, next(self, right)?),
            Expr::Multiply(left, right) => Term::Multiply(next(self, left)?, next(self, right)?),
            Expr::SubjectField(_) => {
                return Err("content partition requires an evaluated natural field");
            }
        })
    }
}

/// Whether `machine` ends the owned parameter at `place` by opening its
/// wrapper on every path: a destructuring pattern in the entry block, or an
/// entry block that returns with the value still whole and hands it to the
/// carrier's declared cleanup machine, which is judged the same way.
fn opens_parameter(
    module: &TerminalModule,
    types: crate::descriptor_lifetimes::locations::IndexedOrSlice<'_>,
    machine: &TerminalMachine,
    place: PlaceId,
    depth: usize,
) -> Checked<bool> {
    if depth > 16 {
        return Err("partition disposal exceeds its call depth");
    }
    let body =
        crate::module_analyses::body_cursor::MachineBodyRef::from_machine_in(module, machine);
    let Some(entry_slot) = body.block_slot(machine.entry) else {
        return Err("partition disposal names a missing block");
    };
    let entry = body.block_at(entry_slot);
    let whole = |subject: &StructuralArgument| {
        subject.place == place
            && subject.path.is_empty()
            && subject.access == StructuralAccess::Owned
    };
    if entry.operations.iter().any(|operation| {
        matches!(&operation.kind, Op::DecomposeStructuralValue { subject } if whole(subject))
    }) {
        return Ok(true);
    }
    if !entry.operations.is_empty() {
        return Ok(false);
    }
    let (Terminator::Return {
        cleanup_actions, ..
    }
    | Terminator::ReturnUnit {
        cleanup_actions, ..
    }) = &entry.terminator
    else {
        return Ok(false);
    };
    for action in cleanup_actions {
        if let terminal_psi::TerminalAffineCleanupAction::InvokeOwned(cleanup) = action
            && whole(&cleanup.subject)
        {
            let target =
                crate::nominal_cleanup::owned_target(types, module.machines.iter(), cleanup)?;
            let [formal] = target.structural_parameters.as_slice() else {
                return Ok(false);
            };
            return opens_parameter(module, types, target, formal.place, depth + 1);
        }
    }
    Ok(false)
}

/// Check each alternative of a disjunctive precondition separately. Other
/// preconditions may be weakened: every remaining case must prove the law.
fn assume(
    mut flow: Flow,
    proposition: &Proposition,
    depth: usize,
    remaining: &mut usize,
) -> Checked<Vec<Flow>> {
    if depth > 128 {
        return Err("partition precondition exceeds its nesting budget");
    }
    *remaining = remaining
        .checked_sub(1 + flow.bounds.len() + flow.storage.len())
        .ok_or("content partition exceeds its receiving work budget")?;
    match proposition {
        Proposition::Falsehood => Ok(Vec::new()),
        Proposition::Disjunction(arms) => {
            let mut cases = Vec::new();
            if let Some((last, rest)) = arms.split_last() {
                for arm in rest {
                    cases.extend(assume(flow.clone(), arm, depth + 1, remaining)?);
                }
                cases.extend(assume(flow, last, depth + 1, remaining)?);
            }
            Ok(cases)
        }
        Proposition::Conjunction(parts) => assume_all(vec![flow], parts, depth + 1, remaining),
        _ => {
            flow.assume_requirement(proposition)?;
            Ok(vec![flow])
        }
    }
}

fn assume_all(
    mut flows: Vec<Flow>,
    predicates: &[Proposition],
    depth: usize,
    remaining: &mut usize,
) -> Checked<Vec<Flow>> {
    for predicate in predicates {
        let mut next = Vec::new();
        for flow in flows {
            next.extend(assume(flow, predicate, depth, remaining)?);
        }
        flows = next;
    }
    Ok(flows)
}

pub(super) fn check(
    module: &TerminalModule,
    types: crate::descriptor_lifetimes::locations::IndexedOrSlice<'_>,
    machine: &TerminalMachine,
    inputs: &[Input],
    outputs: &[Output<'_>],
    algebra: &ContentAlgebra,
) -> Result<super::Casts, super::Failure> {
    let mut initial = Flow::default();
    for parameter in &machine.parameters {
        if matches!(parameter.scalar_type, ScalarType::Integer(_)) {
            let term = embed(ScalarTerm::Value {
                id: parameter.id,
                scalar_type: parameter.scalar_type,
            })?;
            if matches!(
                parameter.scalar_type,
                ScalarType::Integer(integer) if integer.sign() == IntegerSign::Unsigned
            ) {
                initial.bounds.nonnegative(term.clone());
            }
            initial.values.insert(parameter.id, term)?;
        }
    }
    for parameter in &machine.structural_parameters {
        initial.storage.insert(
            parameter.place,
            Record {
                ty: parameter.structural_type,
                fields: Fields::Stored(parameter.place, Vec::new()),
            },
        )?;
    }
    let mut remaining = 65_536usize;
    for input in inputs {
        initial
            .held
            .insert((input.place, Vec::new()), input.projection);
    }
    let mut pending = assume_all(vec![initial], &machine.requires, 0, &mut remaining)?
        .into_iter()
        .map(|flow| (machine.entry, flow, arena::IdSet::<BlockId>::new()))
        .collect::<Vec<_>>();
    let mut returned = false;
    let mut retained = super::Casts::new();
    let mut lost: Vec<(EdgeId, PlaceId)> = Vec::new();
    while let Some((current, flow, mut visited)) = pending.pop() {
        if !visited.insert(current) {
            return Err("content partition requires a loop invariant".into());
        }
        let block_invariants: Vec<Proposition> = module
            .proofs
            .scalar_block_invariants
            .iter()
            .filter(|invariant| invariant.machine == machine.id && invariant.header == current)
            .map(|invariant| invariant.predicate.clone())
            .collect();
        let entry_flows = if block_invariants.is_empty() {
            vec![flow]
        } else {
            assume_all(vec![flow], &block_invariants, 0, &mut remaining)?
        };
        let block = machine
            .block(&current)
            .ok_or("partition path names a missing block")?;
        for mut flow in entry_flows {
            remaining = remaining
                .checked_sub(block.operations.len() + 1)
                .ok_or("content partition exceeds its receiving work budget")?;
            for operation in &block.operations {
                flow.operation(module, types, operation, algebra)?;
            }
            if block.terminator.cleanup_rosters().any(|(_, actions)| {
                actions
                    .iter()
                    .any(|action| action.invoked_machine().is_some())
            }) {
                return Err("content partition crosses an unexamined cleanup call".into());
            }
            match &block.terminator {
                Terminator::ReturnStructural {
                    source,
                    returned_claims,
                    ..
                } => {
                    let mut pieces = Measurements::new(algebra.kind);
                    let mut origins = SortedMap::<PlaceId, StructuralDomainId>::default();
                    let mut leaving = flow.consumed.clone();
                    let mut forwarded = Vec::new();
                    for output in outputs {
                        if crate::exactly_one::exactly_one(returned_claims.iter(), |claim| {
                            claim.path.as_ref() == output.path.as_slice()
                        })
                        .is_none()
                        {
                            return Err("partition output lacks its actual returned claim".into());
                        }
                        let record = flow.record(module, *source, &output.path)?;
                        match &record.fields {
                            Fields::Built(origin, _) => {
                                if origins.insert(*origin, output.domain).is_some() {
                                    return Err(
                                    "partition returns the same constructed child more than once"
                                        .into(),
                                );
                                }
                            }
                            // A held record returned whole keeps its claim and
                            // fields, so it stands on both sides of the equation.
                            Fields::Stored(root, stored) => {
                                let key = (*root, stored.clone());
                                let Some(held_projection) = flow.held.remove(&key) else {
                                    return Err(
                                        "partition output is neither built here nor held content"
                                            .into(),
                                    );
                                };
                                if held_projection != output.projection {
                                    return Err(
                                    "partition forwards held content under a different projection"
                                        .into(),
                                );
                                }
                                forwarded.push(key);
                                leaving.push((record.clone(), held_projection));
                            }
                        }
                        pieces.observe(
                            &mut flow,
                            module,
                            types,
                            &record,
                            output.expression,
                            &mut remaining,
                        )?;
                    }
                    if !flow.held.is_empty() {
                        return Err(
                            "content partition did not consume its promised original input".into(),
                        );
                    }
                    // Returning exactly the pieces one conserving call produced
                    // restates that call's law: the same records stand on both
                    // sides, and the callee proved them separate.
                    if forwarded.len() > 1 && !forwarded.is_sorted() {
                        forwarded.sort_unstable();
                    }
                    let restated = flow.consumed.is_empty()
                        && origins.is_empty()
                        && flow.has_separated_group(&forwarded);
                    let mut originals = Measurements::new(algebra.kind);
                    for (record, projection) in leaving.iter().filter(|_| !restated) {
                        let expression =
                            projection_expression(module, record.ty, *projection, algebra)?;
                        originals.observe(
                            &mut flow,
                            module,
                            types,
                            record,
                            expression,
                            &mut remaining,
                        )?;
                    }
                    if restated {
                        pieces = Measurements::new(algebra.kind);
                    }
                    originals.conserve(&pieces, &flow.bounds)?;
                    for (arrival, origin) in flow.arrivals.iter() {
                        if let Some(&domain) = origins.get(origin) {
                            retained.insert((arrival.0, arrival.1, domain));
                        } else {
                            lost.push(*arrival);
                        }
                    }
                    returned = true;
                }
                Terminator::Crash { .. } => {}
                Terminator::Jump { .. } | Terminator::Conditional { .. } => {
                    let arrivals = match &block.terminator {
                        Terminator::Jump {
                            edge,
                            target,
                            arguments,
                            structural_arguments,
                            ..
                        } => [
                            Some((*edge, *target, arguments, structural_arguments)),
                            None,
                        ],
                        Terminator::Conditional {
                            when_true,
                            when_false,
                            ..
                        } => [when_true, when_false].map(|to| {
                            Some((to.edge, to.target, &to.arguments, &to.structural_arguments))
                        }),
                        _ => unreachable!(),
                    };
                    for (edge, target, scalars, records) in arrivals.into_iter().flatten() {
                        let destination = machine
                            .block(&target)
                            .ok_or("partition arrival has no destination")?;
                        if scalars.len() != destination.parameters.len()
                            || records.len() != destination.structural_parameters.len()
                        {
                            return Err("partition arrival changes parameter arity".into());
                        }
                        // A branch copies the retained value origins along its path.
                        remaining = remaining
                            .checked_sub(
                                flow.values.len()
                                    + flow.booleans.len()
                                    + flow.storage.len()
                                    + flow.arrivals.len()
                                    + visited.len()
                                    + flow.bounds.len(),
                            )
                            .ok_or("content partition exceeds its receiving work budget")?;
                        let branch_condition = if let Terminator::Conditional {
                            condition,
                            when_true,
                            ..
                        } = &block.terminator
                        {
                            let truth = when_true.edge == edge;
                            if let Some(test) = flow.booleans.get(condition) {
                                if test
                                    .known(&flow.bounds)?
                                    .is_some_and(|value| value != truth)
                                {
                                    continue;
                                }
                                Some((test, truth))
                            } else {
                                None
                            }
                        } else {
                            None
                        };
                        let mut next = flow.clone();
                        if let Some((test, truth)) = branch_condition {
                            test.assume(truth, &mut next.bounds);
                        }
                        for (formal, actual) in destination.parameters.iter().zip(scalars) {
                            // An unknown scalar stays unknown at its destination;
                            // arithmetic that needs it is refused where it is used.
                            if let Some(value) = flow.booleans.get(actual) {
                                next.booleans.insert(formal.id, value.clone())?;
                            } else if let Some(value) = flow.values.get(actual) {
                                if let Some(named) = Term::embed(ScalarTerm::Value {
                                    id: formal.id,
                                    scalar_type: formal.scalar_type,
                                }) {
                                    next.bounds.order(named.clone(), value.clone());
                                    next.bounds.order(value.clone(), named);
                                }
                                next.values.insert(formal.id, value.clone())?;
                            }
                        }
                        for (formal, actual) in
                            destination.structural_parameters.iter().zip(records)
                        {
                            let record = flow.argument(module, actual)?;
                            if let Fields::Built(origin, _) = &record.fields {
                                next.arrivals.insert((edge, formal.place), *origin);
                                if let Some(fields) = module
                                    .structural_type(record.ty)
                                    .and_then(|ty| ty.shape.direct_fields())
                                {
                                    for field in fields {
                                        let terminal_psi::StructuralFieldType::Erased {
                                            scalar: Some(ScalarType::Integer(integer)),
                                            ..
                                        } = field.field_type
                                        else {
                                            continue;
                                        };
                                        let path = vec![Segment::Field(field.id)];
                                        let origin_term = embed(ScalarTerm::integer_field_path(
                                            *origin,
                                            path.clone(),
                                            integer,
                                        ))?;
                                        let formal_term = embed(ScalarTerm::integer_field_path(
                                            formal.place,
                                            path,
                                            integer,
                                        ))?;
                                        next.bounds.order(origin_term.clone(), formal_term.clone());
                                        next.bounds.order(formal_term, origin_term);
                                    }
                                }
                            }
                            next.storage.insert(formal.place, record)?;
                        }
                        pending.push((target, next, visited.clone()));
                    }
                }
                _ => {
                    return Err(
                        "content partition has an unsupported normal control transfer".into(),
                    );
                }
            }
        }
    }
    if !returned {
        return Err("content partition has no checked normal return".into());
    }
    if !lost.is_empty() {
        if lost.len() > 1 && !lost.windows(2).all(|pair| pair[0] < pair[1]) {
            if !lost.is_sorted() {
                lost.sort_unstable();
            }
            lost.dedup();
        }
        retained.retain(|(edge, place, _)| lost.binary_search(&(*edge, *place)).is_err());
    }
    Ok(retained)
}
