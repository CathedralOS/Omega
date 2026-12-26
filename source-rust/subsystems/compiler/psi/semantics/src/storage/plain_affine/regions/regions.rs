// Frontier region trie, join lattice (`State::meet`), qualification protection,
// and store-target classification for plain affine storage.
//
// Each `Region` node represents an inline storage subtree with a default
// availability (`base`) and a sorted sparse vector of exception `children`.
// Updating a path walks down to the target node, updates `unavailable_children`
// and `partition_count` on the way back up, and prunes any `Mode::Value` child
// that collapses back to its parent's `base`. When a segment is a fixed or
// runtime array index, queries consult an `IndexRelation` callback (`Equal`,
// `NotEqual`, `Unknown`): an `Unknown` relation conservatively treats any
// unavailable sibling element as blocking a read or making a store ambiguous
// (`StoreTarget::AmbiguousIndex`).
//
// `State::meet` intersects two arriving block frontiers: a root stays live only
// if both arrivals own it in the same allocation order and agree on its nominal
// `Mode::Components` partition, and its region becomes the intersection of both
// arrivals' available subtrees.

// Scope boundary: this module manipulates region trees, canonical inline paths,
// and store classification in isolation. CFG fixpoint iteration and edge
// cleanup live in `walk/`; scalar index proofs live in `index_relations.rs`;
// placed and resident extent accessors live in `placed.rs` and `resident.rs`.

use super::*;

impl Region {
    pub(super) fn new(available: bool) -> Self {
        Self {
            mode: Mode::Value,
            partition_count: 0,
            base: available,
            whole: available,
            unavailable_children: 0,
            children: Vec::new(),
        }
    }

    pub(super) fn available(&self, path: &[Segment]) -> bool {
        if path.is_empty() {
            return self.whole;
        }
        let path = static_path(path);
        self.available_with(&path, &mut static_index_relation)
    }

    #[cfg(test)]
    pub(super) fn tag_available(&self, path: &[Segment]) -> bool {
        let path = static_path(path);
        self.tag_available_with(&path, &mut static_index_relation)
    }

    #[cfg(test)]
    pub(super) fn set(&mut self, path: &[Segment], available: bool) {
        let path = static_path(path);
        self.set_with(&path, available, &mut static_index_relation);
    }

    pub(super) fn available_with(
        &self,
        path: &[AffineSegment],
        rel: &mut impl FnMut(IndexSelector, IndexSelector) -> IndexRelation,
    ) -> bool {
        self.available_for_with(path, |region| region.whole, rel)
    }

    pub(super) fn tag_available_with(
        &self,
        path: &[AffineSegment],
        rel: &mut impl FnMut(IndexSelector, IndexSelector) -> IndexRelation,
    ) -> bool {
        self.available_for_with(
            path,
            |region| region.mode == Mode::Value && region.base,
            rel,
        )
    }

    pub(super) fn available_for_with(
        &self,
        path: &[AffineSegment],
        at: fn(&Region) -> bool,
        rel: &mut impl FnMut(IndexSelector, IndexSelector) -> IndexRelation,
    ) -> bool {
        let Some((head, tail)) = path.split_first() else {
            return at(self);
        };
        if let AffineSegment::Window { start, end } = *head {
            // The window is only an observation. No path that extracts or
            // initializes storage may use it as an individual element.
            return tail.is_empty()
                && start <= end
                && self.base
                && self
                    .children
                    .iter()
                    .all(|(segment, child)| !segment.may_select_window(start, end) || at(child));
        }
        let Some(query) = head.index_selector() else {
            return match self
                .children
                .binary_search_by_key(head, |(segment, _)| *segment)
            {
                Ok(position) => self.children[position].1.available_for_with(tail, at, rel),
                Err(_) => self.base,
            };
        };
        if self.children.is_empty() {
            return self.base;
        }
        let mut matched_equal = false;
        for (segment, child) in &self.children {
            let Some(existing) = segment.index_selector() else {
                continue;
            };
            match rel(query, existing) {
                IndexRelation::Equal => {
                    matched_equal = true;
                    if !child.available_for_with(tail, at, rel) {
                        return false;
                    }
                }
                IndexRelation::NotEqual => {}
                IndexRelation::Unknown => {
                    if !child.available_for_with(tail, at, rel) {
                        return false;
                    }
                }
            }
        }
        if matched_equal { true } else { self.base }
    }

    pub(super) fn selected_with<'r>(
        &'r self,
        path: &[AffineSegment],
        rel: &mut impl FnMut(IndexSelector, IndexSelector) -> IndexRelation,
    ) -> Option<&'r Region> {
        let Some((head, tail)) = path.split_first() else {
            return Some(self);
        };
        let Some(query) = head.index_selector() else {
            return match self
                .children
                .binary_search_by_key(head, |(segment, _)| *segment)
            {
                Ok(position) => self.children[position].1.selected_with(tail, rel),
                Err(_) => None,
            };
        };
        for (segment, child) in &self.children {
            if let Some(existing) = segment.index_selector()
                && rel(query, existing) == IndexRelation::Equal
            {
                return child.selected_with(tail, rel);
            }
        }
        None
    }

    /// Moving a value or one of its whole ancestors carries its qualifications.
    /// Vacating individual descendants cannot retire a qualification on their parent.
    pub(super) fn moved_whole(&self, path: &[Segment]) -> bool {
        let Some((head, tail)) = path.split_first() else {
            return !self.base && self.children.is_empty();
        };
        let key = AffineSegment::Static(*head);
        match self
            .children
            .binary_search_by_key(&key, |(segment, _)| *segment)
        {
            Ok(index) => self.children[index].1.moved_whole(tail),
            Err(_) => !self.base,
        }
    }

    /// Only a qualification on the selected payload can survive its parent's cleanup.
    /// An unresolved case still needs its normal branch before disposal.
    pub(super) fn qualification_survives(
        &self,
        path: &[Segment],
        mut active_case: impl FnMut(&[Segment]) -> Result<semantic_vocabulary::StructuralCaseId, Error>,
    ) -> Result<bool, Error> {
        if self.moved_whole(path) {
            return Ok(false);
        }
        for (index, segment) in path.iter().enumerate() {
            if let Segment::Case(case) = segment
                && active_case(&path[..index])? != *case
            {
                return Ok(false);
            }
        }
        Ok(true)
    }

    pub(super) fn view(&self, path: &[Segment]) -> Region {
        let path = static_path(path);
        self.view_affine(&path)
    }

    pub(super) fn view_affine(&self, path: &[AffineSegment]) -> Region {
        let Some((head, tail)) = path.split_first() else {
            return self.clone();
        };
        match self
            .children
            .binary_search_by_key(head, |(segment, _)| *segment)
        {
            Ok(position) => self.children[position].1.view_affine(tail),
            Err(_) => Region::new(self.base),
        }
    }

    pub(super) fn set_with(
        &mut self,
        path: &[AffineSegment],
        available: bool,
        rel: &mut impl FnMut(IndexSelector, IndexSelector) -> IndexRelation,
    ) {
        self.replace_with(path, &Self::new(available), rel);
    }

    /// Replace exactly the selected storage region. Installing a freshly
    /// constructed aggregate carries its nested field vacancies with it.
    pub(super) fn replace_with(
        &mut self,
        path: &[AffineSegment],
        replacement: &Region,
        rel: &mut impl FnMut(IndexSelector, IndexSelector) -> IndexRelation,
    ) {
        let Some((head, tail)) = path.split_first() else {
            self.clone_from(replacement);
            return;
        };
        if let Some(query) = head.index_selector() {
            let mut matched = Vec::new();
            for (position, (segment, _)) in self.children.iter().enumerate() {
                if let Some(existing) = segment.index_selector()
                    && rel(query, existing) == IndexRelation::Equal
                {
                    matched.push(position);
                }
            }
            if !matched.is_empty() {
                for position in matched.into_iter().rev() {
                    let child = &mut self.children[position].1;
                    let was_unavailable = !child.whole;
                    let old_partitions = child.partition_count;
                    child.replace_with(tail, replacement, rel);
                    self.partition_count =
                        self.partition_count + child.partition_count - old_partitions;
                    let now_unavailable = !child.whole;
                    self.unavailable_children = self.unavailable_children
                        + usize::from(now_unavailable)
                        - usize::from(was_unavailable);
                    if child.mode == Mode::Value
                        && child.base == self.base
                        && child.children.is_empty()
                    {
                        self.unavailable_children -= usize::from(!child.whole);
                        self.children.remove(position);
                    }
                }
                self.refresh_availability();
                return;
            }
        }
        let position = match self
            .children
            .binary_search_by_key(head, |(segment, _)| *segment)
        {
            Ok(position) => position,
            Err(position) => {
                if replacement.mode == Mode::Value
                    && replacement.base == self.base
                    && replacement.children.is_empty()
                {
                    return;
                }
                self.children
                    .insert(position, (*head, Self::new(self.base)));
                self.unavailable_children += usize::from(!self.base);
                position
            }
        };
        let child = &mut self.children[position].1;
        let was_unavailable = !child.whole;
        let old_partitions = child.partition_count;
        child.replace_with(tail, replacement, rel);
        self.partition_count = self.partition_count + child.partition_count - old_partitions;
        let now_unavailable = !child.whole;
        self.unavailable_children =
            self.unavailable_children + usize::from(now_unavailable) - usize::from(was_unavailable);
        if child.mode == Mode::Value && child.base == self.base && child.children.is_empty() {
            self.unavailable_children -= usize::from(!child.whole);
            self.children.remove(position);
        }
        self.refresh_availability();
    }

    fn refresh_availability(&mut self) {
        if self.mode == Mode::Initializing && self.base && self.unavailable_children == 0 {
            self.mode = Mode::Value;
        }
        self.whole = self.mode == Mode::Value && self.base && self.unavailable_children == 0;
    }

    /// The frontier marks the aggregate that needs establishment. A field store can
    /// fill its vacant slot without observing the aggregate. Other projections must
    /// wait until the aggregate enclosing them is complete.
    pub(super) fn initializing_at(&self, path: &[AffineSegment]) -> bool {
        self.initializing_with(path, &mut static_index_relation)
    }

    pub(super) fn initializing_with(
        &self,
        path: &[AffineSegment],
        rel: &mut impl FnMut(IndexSelector, IndexSelector) -> IndexRelation,
    ) -> bool {
        if self.whole {
            return false;
        }
        if self.mode == Mode::Initializing {
            return true;
        }
        match path.split_first() {
            None => self
                .children
                .iter()
                .any(|(_, child)| child.initializing_with(&[], rel)),
            Some((AffineSegment::Window { start, end }, [])) => {
                self.children.iter().any(|(segment, child)| {
                    segment.may_select_window(*start, *end) && child.initializing_with(&[], rel)
                })
            }
            Some((head, tail)) => self.children.iter().any(|(segment, child)| {
                (segment == head
                    || segment
                        .index_selector()
                        .zip(head.index_selector())
                        .is_some_and(|(existing, query)| {
                            rel(query, existing) != IndexRelation::NotEqual
                        }))
                    && child.initializing_with(tail, rel)
            }),
        }
    }

    fn mark_initializing(&mut self, path: &[AffineSegment]) {
        let mut node = self;
        for segment in path {
            let Ok(index) = node.children.binary_search_by_key(segment, |(key, _)| *key) else {
                return;
            };
            node = &mut node.children[index].1;
        }
        if !node.whole {
            node.mode = Mode::Initializing;
        }
    }

    fn preserve_initializations(&self, prefix: &mut Vec<AffineSegment>, into: &mut Region) {
        if self.mode == Mode::Initializing {
            into.mark_initializing(prefix);
        } else if !self.whole {
            for (segment, child) in &self.children {
                prefix.push(*segment);
                child.preserve_initializations(prefix, into);
                prefix.pop();
            }
        }
    }

    pub(super) fn partition(&mut self, path: &[AffineSegment]) {
        let Some((head, tail)) = path.split_first() else {
            if self.mode != Mode::Components {
                self.partition_count += 1;
            }
            self.mode = Mode::Components;
            self.whole = false;
            return;
        };
        let position = match self
            .children
            .binary_search_by_key(head, |(segment, _)| *segment)
        {
            Ok(position) => position,
            Err(position) => {
                self.children
                    .insert(position, (*head, Self::new(self.base)));
                self.unavailable_children += usize::from(!self.base);
                position
            }
        };
        let child = &mut self.children[position].1;
        let before = !child.whole;
        let old_partitions = child.partition_count;
        child.partition(tail);
        self.partition_count = self.partition_count + child.partition_count - old_partitions;
        self.unavailable_children =
            self.unavailable_children + usize::from(!child.whole) - usize::from(before);
        self.refresh_availability();
    }

    pub(super) fn contains_partition_with(
        &self,
        path: &[AffineSegment],
        rel: &mut impl FnMut(IndexSelector, IndexSelector) -> IndexRelation,
    ) -> bool {
        let Some((head, tail)) = path.split_first() else {
            return self.partition_count != 0;
        };
        if let Some(query) = head.index_selector() {
            return self.children.iter().any(|(segment, child)| {
                segment.index_selector().is_some_and(|existing| {
                    rel(query, existing) != IndexRelation::NotEqual
                        && child.contains_partition_with(tail, rel)
                })
            });
        }
        self.children
            .binary_search_by_key(head, |(segment, _)| *segment)
            .is_ok_and(|position| self.children[position].1.contains_partition_with(tail, rel))
    }

    pub(super) fn contains_partition(&self, path: &[Segment]) -> bool {
        if path.is_empty() {
            return self.partition_count != 0;
        }
        let path = static_path(path);
        self.contains_partition_with(&path, &mut static_index_relation)
    }

    pub(super) fn same_partitions(&self, other: &Region) -> bool {
        if self.partition_count != other.partition_count {
            return false;
        }
        if self.partition_count == 0 {
            return true;
        }
        if (self.mode == Mode::Components) != (other.mode == Mode::Components) {
            return false;
        }
        let mut mine = self
            .children
            .iter()
            .filter(|(_, child)| child.partition_count != 0);
        let mut theirs = other
            .children
            .iter()
            .filter(|(_, child)| child.partition_count != 0);
        loop {
            match (mine.next(), theirs.next()) {
                (None, None) => return true,
                (Some((seg_a, child_a)), Some((seg_b, child_b))) => {
                    if seg_a != seg_b || !child_a.same_partitions(child_b) {
                        return false;
                    }
                }
                _ => return false,
            }
        }
    }

    /// What both regions hold available: every part either has vacated is
    /// vacant.
    pub(super) fn intersection(&self, other: &Region) -> Region {
        if other.whole || self == other {
            return self.clone();
        }
        let mut both = self.clone();
        let mut prefix = Vec::new();
        other.visit_vacancies(&mut prefix, &mut |path| {
            both.set_with(path, false, &mut static_index_relation);
        });
        prefix.clear();
        other.preserve_initializations(&mut prefix, &mut both);
        both
    }

    pub(super) fn visit_vacancies(
        &self,
        prefix: &mut Vec<AffineSegment>,
        visit: &mut impl FnMut(&[AffineSegment]),
    ) {
        if !self.base {
            visit(prefix);
            return;
        }
        for (segment, child) in &self.children {
            if child.whole {
                continue;
            }
            prefix.push(*segment);
            child.visit_vacancies(prefix, visit);
            prefix.pop();
        }
    }

    pub(super) fn try_for_each_vacancy<E>(
        &self,
        prefix: &mut Vec<AffineSegment>,
        visit: &mut impl FnMut(&[AffineSegment]) -> Result<(), E>,
    ) -> Result<(), E> {
        if !self.base {
            return visit(prefix);
        }
        for (segment, child) in &self.children {
            if child.whole {
                continue;
            }
            prefix.push(*segment);
            child.try_for_each_vacancy(prefix, visit)?;
            prefix.pop();
        }
        Ok(())
    }

    pub(super) fn try_visit_vacancies<E>(
        &self,
        prefix: &mut Vec<AffineSegment>,
        visit: &mut impl FnMut(&[AffineSegment]) -> Result<std::ops::ControlFlow<()>, E>,
    ) -> Result<std::ops::ControlFlow<()>, E> {
        if !self.base {
            return visit(prefix);
        }
        for (segment, child) in &self.children {
            if child.whole {
                continue;
            }
            prefix.push(*segment);
            let flow = child.try_visit_vacancies(prefix, visit)?;
            prefix.pop();
            if flow.is_break() {
                return Ok(flow);
            }
        }
        Ok(std::ops::ControlFlow::Continue(()))
    }

    #[cfg(test)]
    pub(super) fn vacancies(
        &self,
        prefix: &mut Vec<AffineSegment>,
        output: &mut Vec<Vec<AffineSegment>>,
    ) {
        self.visit_vacancies(prefix, &mut |path| output.push(path.to_vec()));
    }

    pub(super) fn collect_runtime_selectors(&self, output: &mut Vec<semantic_vocabulary::ValueId>) {
        for (segment, child) in &self.children {
            if let AffineSegment::RuntimeIndex(value) = segment {
                output.push(*value);
            }
            child.collect_runtime_selectors(output);
        }
    }

    pub(super) fn has_rebuilt_hole(&self) -> bool {
        !self.base && !self.children.is_empty()
            || self
                .children
                .iter()
                .any(|(_, child)| child.has_rebuilt_hole())
    }

    /// Whether storing to `path` meets an indexed vacancy whose index relation
    /// is neither proved equal nor proved distinct.
    pub(super) fn has_ambiguous_index_store(
        &self,
        path: &[AffineSegment],
        rel: &mut impl FnMut(IndexSelector, IndexSelector) -> IndexRelation,
    ) -> bool {
        let Some((head, tail)) = path.split_first() else {
            return false;
        };
        let Some(query) = head.index_selector() else {
            return self
                .children
                .binary_search_by_key(head, |(segment, _)| *segment)
                .is_ok_and(|pos| self.children[pos].1.has_ambiguous_index_store(tail, rel));
        };
        let mut matched_equal = false;
        let mut saw_unknown_unavailable = false;
        for (segment, child) in &self.children {
            let Some(existing) = segment.index_selector() else {
                continue;
            };
            match rel(query, existing) {
                IndexRelation::Equal => {
                    matched_equal = true;
                    if child.has_ambiguous_index_store(tail, rel) {
                        return true;
                    }
                }
                IndexRelation::NotEqual => {}
                IndexRelation::Unknown => {
                    if !child.available_with(tail, rel) {
                        saw_unknown_unavailable = true;
                    }
                }
            }
        }
        !matched_equal && saw_unknown_unavailable
    }
}

pub(super) fn owned_qualification_region<'a>(
    types: impl crate::StructuralDeclarations<'a>,
    root: semantic_vocabulary::StructuralTypeId,
    path: &[terminal_psi::StructuralPathSegment],
) -> Option<Option<Vec<Segment>>> {
    if let Some(at) = path
        .iter()
        .position(|step| *step == terminal_psi::StructuralPathSegment::Referent)
        && let Some((_, descriptor)) =
            crate::canonical_static_projection(types.clone(), root, &path[..at])
        && matches!(
            descriptor.shape,
            terminal_psi::StructuralTypeShape::Reference { .. }
        )
    {
        return None;
    }
    Some(crate::canonical_inline_region(types, root, path))
}

impl Decomposition {
    /// Keep the whole restriction when a projection cannot be resolved to an
    /// inline storage region (for example, membership of every array element).
    pub(super) fn protect(&mut self, path: Option<Vec<Segment>>) {
        let Some(path) = path.filter(|path| !path.is_empty()) else {
            *self = Self::QualifiedRoot;
            return;
        };
        match self {
            Self::Plain => {
                *self = Self::QualifiedFields(std::sync::Arc::new(vec![path]));
            }
            Self::QualifiedFields(paths) => {
                if let Err(insert_index) = paths.binary_search(&path) {
                    std::sync::Arc::make_mut(paths).insert(insert_index, path);
                }
            }
            Self::QualifiedRoot => {}
        }
    }

    pub(super) fn requires_conservation_at(&self, path: &[Segment]) -> bool {
        match self {
            Self::Plain => false,
            Self::QualifiedFields(fields) => fields.iter().any(|field| path.starts_with(field)),
            Self::QualifiedRoot => true,
        }
    }
}

impl Root {
    /// Moving one field leaves the other record or active payload fields with
    /// their own dispositions. A claim on the wrapper still needs its owner.
    pub(super) fn can_dispose_remaining_fields(
        &self,
        declaration: &StructuralTypeDeclaration,
    ) -> bool {
        self.multiplicity != terminal_psi::StructuralMultiplicity::Linear
            && !declaration.owns_linear_claim
            && declaration.nominal_cleanup.is_none()
            && matches!(
                declaration.shape,
                StructuralTypeShape::Record { .. }
                    | StructuralTypeShape::Sum { .. }
                    | StructuralTypeShape::Mixed { .. }
                    | StructuralTypeShape::TargetSum { .. }
            )
    }
}

impl State {
    /// The frontier two arrivals at one block agree on. A root one arrival
    /// no longer owns (its home was consumed by a whole transfer, or it was
    /// disposed of) is not owned at the join. Of a root both still own, the
    /// join owns the part both own: a part one arrival moved out is vacant
    /// there, and the arrival that still holds it discards it on its edge
    /// and keeps the home (`Analysis::walk`).
    pub(super) fn meet(&self, other: &State) -> Result<State, Error> {
        if self.regions.len() != other.regions.len() {
            return Err(Error::malformed("two arrivals track different places"));
        }
        let regions = self
            .regions
            .iter()
            .zip(&other.regions)
            .map(|pair| {
                if let (Some(mine), Some(theirs)) = pair {
                    if !mine.same_partitions(theirs) {
                        return Err(Error::unsupported(
                            "arrivals disagree on the nominal component partition",
                        ));
                    }
                    Ok(Some(mine.intersection(theirs)))
                } else {
                    Ok(None)
                }
            })
            .collect::<Result<Vec<_>, _>>()?;
        let mut active = Vec::with_capacity(self.active.len());
        for &place in &self.active {
            if regions[index(place.get())?].is_some() {
                active.push(place);
            }
        }
        let mut matched = 0usize;
        for &place in &other.active {
            if regions[index(place.get())?].is_some() {
                if active.get(matched) != Some(&place) {
                    return Err(Error::unsupported(
                        "owned homes established in different orders at a reconvergence",
                    ));
                }
                matched += 1;
            }
        }
        if matched != active.len() {
            return Err(Error::unsupported(
                "owned homes established in different orders at a reconvergence",
            ));
        }
        let mut erased_sources = self.erased_sources.clone();
        for (raw, source) in erased_sources.iter_mut().enumerate() {
            let Some(retired) = source else { continue };
            let whole = |state: &State| {
                state.regions[raw].as_ref().map_or_else(
                    || state.erased_sources.get(raw) == Some(&Some(true)),
                    |region| region.available(&[]) && !region.initializing_at(&[]),
                )
            };
            *retired = regions[raw].is_none() && whole(self) && whole(other);
        }
        Ok(State {
            erased_sources,
            regions,
            active,
            claims: self.claims.meet(&other.claims)?,
            residents: self.residents.meet(&other.residents)?,
        })
    }
}

impl FrontierPass<'_> {
    pub(super) fn settled(self) -> bool {
        !matches!(self, Self::FindJoins)
    }
}

impl<'a> Components<'a> {
    pub(super) fn fields(
        &self,
    ) -> impl DoubleEndedIterator<
        Item = (
            Option<semantic_vocabulary::StructuralCaseId>,
            &'a terminal_psi::StructuralFieldDeclaration,
        ),
    > + '_ {
        self.common.iter().map(|field| (None, field)).chain(
            self.case
                .into_iter()
                .flat_map(|case| case.fields.iter().map(move |field| (Some(case.id), field))),
        )
    }
}

impl WindowBacking {
    pub(super) fn targets(&self) -> &[BackingPath] {
        match self {
            Self::Exact(target) => std::slice::from_ref(target),
            Self::Resident(_) => &[],
            Self::Alternatives(targets) => targets,
        }
    }
    /// The one storage a window names, when it names exactly one.
    pub(super) fn exact(self) -> Option<BackingPath> {
        match self {
            Self::Exact(target) => Some(target),
            Self::Resident(_) | Self::Alternatives(_) => None,
        }
    }
}

pub(super) fn affine_path_tip<'a>(
    types: &crate::descriptor_lifetimes::StructuralTypeIndex<'a>,
    mut root: StructuralTypeId,
    path: &[AffineSegment],
) -> Option<&'a StructuralTypeDeclaration> {
    let mut case_fields: Option<&[terminal_psi::StructuralFieldDeclaration]> = None;
    for segment in path {
        let declaration = types.find(root)?;
        match segment {
            AffineSegment::Static(Segment::Referent) | AffineSegment::Window { .. } => return None,
            AffineSegment::Static(Segment::Case(case_id)) => {
                if case_fields.is_some() {
                    return None;
                }
                let cases = declaration.shape.sum_cases()?;
                let case = terminal_psi::find_structural_case(cases, *case_id)?;
                case_fields = Some(case.fields.as_slice());
            }
            AffineSegment::Static(Segment::Field(field_id)) => {
                let fields = match case_fields.take() {
                    Some(fields) => fields,
                    None => match &declaration.shape {
                        terminal_psi::record_or_mixed_shape_pattern!(fields) => fields.as_slice(),
                        _ => return None,
                    },
                };
                let mut matching = fields.iter().filter(|field| field.id == *field_id);
                let field = matching.next()?;
                if matching.next().is_some() || field.relevance.is_erased() {
                    return None;
                }
                root = match &field.field_type {
                    terminal_psi::StructuralFieldType::Structural(child) => *child,
                    leaf if leaf.byte_sequence_carrier().is_some()
                        || (leaf.atomic_cell_type().is_some()
                            && field.inline_carrier.is_some()) =>
                    {
                        let carrier = types.find(field.inline_carrier?)?;
                        crate::inline_carrier_declaration(std::iter::once(carrier), field)?.id
                    }
                    _ => return None,
                };
            }
            AffineSegment::Static(Segment::FixedIndex(_)) | AffineSegment::RuntimeIndex(_) => {
                if case_fields.is_some() {
                    return None;
                }
                // An authenticated view selector may already have resolved
                // to a constant by the time we classify the receiving region.
                let (StructuralTypeShape::FixedArray { element, .. }
                | StructuralTypeShape::ElementView {
                    element,
                    access: None | Some(terminal_psi::StructuralAccess::MutableBorrow),
                }) = declaration.shape
                else {
                    return None;
                };
                root = element;
            }
        }
    }
    if case_fields.is_some() {
        return None;
    }
    types.find(root)
}

pub(super) fn canonical_affine_inline_region(
    types: &crate::descriptor_lifetimes::StructuralTypeIndex<'_>,
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
) -> Option<Vec<AffineSegment>> {
    if !path
        .iter()
        .any(|segment| matches!(segment, StructuralPathSegment::RuntimeIndex { .. }))
    {
        return crate::canonical_inline_region(types, root, path)
            .map(|canonical| static_path(&canonical));
    }
    enum Position {
        Declared(StructuralTypeId),
        Terminal,
    }
    let mut position = Position::Declared(root);
    let mut payload_fields: Option<&[terminal_psi::StructuralFieldDeclaration]> = None;
    let mut canonical = Vec::with_capacity(path.len());
    for segment in path {
        let Position::Declared(current) = position else {
            return None;
        };
        let declaration = types.find(current)?;
        if let StructuralPathSegment::Case(case_id) = segment {
            if payload_fields.is_some() {
                return None;
            }
            let cases = declaration.shape.sum_cases()?;
            let case = terminal_psi::find_structural_case(cases, *case_id)?;
            payload_fields = Some(case.fields.as_slice());
            canonical.push(AffineSegment::Static(Segment::Case(*case_id)));
            continue;
        }
        if payload_fields.is_some() && !matches!(segment, StructuralPathSegment::Field(_)) {
            return None;
        }
        position = match (segment, &declaration.shape) {
            (StructuralPathSegment::Field(identity), shape) => {
                let fields = match payload_fields.take() {
                    Some(fields) => fields,
                    None => match shape {
                        terminal_psi::record_or_mixed_shape_pattern!(fields) => fields.as_slice(),
                        _ => return None,
                    },
                };
                let field = terminal_psi::live_field(fields, *identity)?;
                canonical.push(AffineSegment::Static(Segment::Field(field.id)));
                match &field.field_type {
                    terminal_psi::StructuralFieldType::Structural(child) => {
                        Position::Declared(*child)
                    }
                    leaf if leaf.atomic_cell_type().is_some() && field.inline_carrier.is_some() => {
                        let carrier = types.find(field.inline_carrier?)?;
                        Position::Declared(
                            crate::inline_carrier_declaration(std::iter::once(carrier), field)?.id,
                        )
                    }
                    leaf if leaf.byte_sequence_carrier().is_some() => {
                        match leaf.byte_sequence_carrier().expect("checked above") {
                            terminal_psi::ByteSequenceCarrier::BoundedOwned { .. } => {
                                let carrier = types.find(field.inline_carrier?)?;
                                Position::Declared(
                                    crate::inline_carrier_declaration(
                                        std::iter::once(carrier),
                                        field,
                                    )?
                                    .id,
                                )
                            }
                            _ => Position::Terminal,
                        }
                    }
                    _ => Position::Terminal,
                }
            }
            (
                StructuralPathSegment::FixedIndex(index),
                StructuralTypeShape::FixedArray { element, length },
            ) if !length.literal().is_some_and(|length| !(*index < length)) => {
                canonical.push(AffineSegment::Static(Segment::FixedIndex(*index)));
                Position::Declared(*element)
            }
            (
                StructuralPathSegment::RuntimeIndex { index, .. },
                StructuralTypeShape::FixedArray { element, .. },
            ) => {
                canonical.push(AffineSegment::RuntimeIndex(*index));
                Position::Declared(*element)
            }
            (
                StructuralPathSegment::FixedIndex(index),
                StructuralTypeShape::ByteSequence(
                    terminal_psi::ByteSequenceCarrier::BoundedOwned { capacity },
                ),
            ) if index < capacity => {
                canonical.push(AffineSegment::Static(Segment::FixedIndex(*index)));
                Position::Terminal
            }
            _ => return None,
        };
    }
    if payload_fields.is_some() {
        return None;
    }
    Some(canonical)
}

pub(super) fn vacant_region_with(
    types: &crate::descriptor_lifetimes::StructuralTypeIndex<'_>,
    root_type: StructuralTypeId,
    region: &Region,
    path: &[AffineSegment],
    rel: &mut impl FnMut(IndexSelector, IndexSelector) -> IndexRelation,
) -> Result<bool, Error> {
    let Some(selected) = region.selected_with(path, rel) else {
        return Ok(false);
    };
    // A partially rebuilt missing ancestor needs its remaining missing
    // complement modeled explicitly; it cannot be collapsed to a hole.
    if selected.mode == Mode::Components || (!selected.base && !selected.children.is_empty()) {
        return Ok(false);
    }
    if !selected.base && selected.children.is_empty() {
        return Ok(true);
    }
    let selected_type = affine_path_tip(types, root_type, path)
        .ok_or(Error::malformed("vacancy has no typed receiving region"))?
        .id;
    let mut missing = Vec::new();
    let mut static_path = Vec::new();
    if selected
        .try_visit_vacancies(&mut Vec::new(), &mut |path| {
            if !to_static_path_into(path, &mut static_path) {
                return Ok(std::ops::ControlFlow::Break(()));
            }
            let storage =
                crate::canonical_structural_storage_path(types, selected_type, &static_path)
                    .ok_or(Error::malformed("vacancy has an untyped missing child"))?;
            missing.push(storage);
            Ok(std::ops::ControlFlow::Continue(()))
        })?
        .is_break()
    {
        return Ok(false);
    }
    if missing.len() > 1 && missing.windows(2).any(|pair| pair[0] >= pair[1]) {
        missing.sort_unstable();
        missing.dedup();
    }
    Ok(crate::structural_region_is_vacant(
        types.types(),
        selected_type,
        &missing,
        &[],
        &|_, _| false,
    ))
}

pub(super) fn classify_store(
    types: &crate::descriptor_lifetimes::StructuralTypeIndex<'_>,
    root_type: StructuralTypeId,
    region: &Region,
    path: &[AffineSegment],
    rel: &mut impl FnMut(IndexSelector, IndexSelector) -> IndexRelation,
) -> Result<StoreTarget, Error> {
    if region.available_with(path, rel) {
        return Ok(StoreTarget::Occupied);
    }
    if vacant_region_with(types, root_type, region, path, rel)? {
        return Ok(StoreTarget::Vacant);
    }
    if region.has_ambiguous_index_store(path, rel) {
        return Ok(StoreTarget::AmbiguousIndex);
    }
    Ok(StoreTarget::Partial)
}

#[cfg(test)]
mod target_sum_region_tests {
    use super::super::Decomposition;
    use super::Root;
    use semantic_vocabulary::StructuralTypeId;
    use terminal_psi::{
        LayoutApplicationId, StructuralMultiplicity, StructuralSumStorage,
        StructuralTypeDeclaration, StructuralTypeShape, TerminalIdentityIndex,
    };

    #[test]
    fn can_dispose_remaining_fields_accepts_affine_target_sum_and_rejects_linear() {
        let mut decl = StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            id: StructuralTypeId::new(1).unwrap(),
            identity: TerminalIdentityIndex(1),
            quotient_carrier: None,
            owns_linear_claim: false,
            multiplicity: StructuralMultiplicity::Affine,
            no_code_affine_cleanup: false,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape: StructuralTypeShape::TargetSum {
                storage: StructuralSumStorage::Target(LayoutApplicationId(1)),
                fields: Vec::new(),
                cases: Vec::new(),
            },
            scalar_restriction: None,
            requires: Vec::new(),
        };
        let make_root = |multiplicity| Root {
            lexical_cleanup: false,
            structural_type: decl.id,
            owned: true,
            affine: multiplicity != StructuralMultiplicity::Unrestricted,
            multiplicity,
            whole_restoration: false,
            decomposition: Decomposition::Plain,
            parameter: false,
            exclusive: false,
            last_unavailable: None,
        };
        assert!(make_root(StructuralMultiplicity::Affine).can_dispose_remaining_fields(&decl));
        assert!(!make_root(StructuralMultiplicity::Linear).can_dispose_remaining_fields(&decl));
        decl.owns_linear_claim = true;
        assert!(!make_root(StructuralMultiplicity::Affine).can_dispose_remaining_fields(&decl));
    }
}
