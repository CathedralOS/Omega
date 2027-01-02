// Descriptor contents queries, transfer construction, and payload membership
// intersection.
//
// We translate structural paths and runtime index terms into
// `DescriptorContentsQuery` steps, classify where a query stays inside inline
// storage versus crossing a reference or view boundary (`InlineLayout`), expand
// copies and leaf stores into `DescriptorContentsTransfer` rows, and intersect
// `PayloadMembershipContract` domain qualifications across storage targets and
// incoming element queries (delegating element-view and fixed-array element
// selection to `incoming_memberships.rs`).
//
// Scope boundary: unknown runtime indices stay symbolic `Element` steps rather
// than expanding into concrete cells, and presentation-changing segments
// (`FixedRange`, `RepresentationView`, `UnknownContents`, `Extent`) stop inline
// layout classification because storage coordinates do not establish scalar
// value equations across a change of presentation. Cut-indexed history and
// version tracking live in `payload/history/` and `payload/versions.rs`.

use super::*;
pub(crate) mod incoming_memberships;
use crate::descriptors::descriptor_lifetimes::{
    descriptor_location, descriptor_location_type, descriptor_path,
};

pub use crate::descriptors::descriptor_lifetimes::{
    DescriptorContentsQuery, DescriptorContentsStep,
};
use semantic_vocabulary::ScalarRefinement;
use semantic_vocabulary::{ScalarType, ValueId};
use terminal_psi::StructuralPathQualification;

pub struct DescriptorContentsTransfer {
    pub source: DescriptorContentsQuery, // Where the transferred descriptor or opaque value packet is read from.
    pub destination: DescriptorContentsQuery, // Where it is written; shares the slot suffix with `source`.
    pub removes_source: bool, // True for moves that consume the source slot rather than copying it.
}

impl DescriptorFlowStep {
    /// A copy through an index carries the selected value's borrowed fields,
    /// including the opaque contents of a type parameter.
    pub fn record_selected_copy(
        &mut self,
        types: &[StructuralTypeDeclaration],
        kind: DescriptorSlotKind,
        position: DescriptorPosition,
        queries: &mut DescriptorReadQueries,
        source: (Option<DescriptorContentsQuery>, StructuralTypeId),
        destination: (PlaceId, StructuralTypeId),
    ) {
        let index = crate::descriptors::descriptor_lifetimes::StructuralTypeIndex::new(types);
        self.record_selected_copy_indexed(&index, kind, position, queries, source, destination);
    }

    pub(crate) fn record_selected_copy_indexed(
        &mut self,
        index: &crate::descriptors::descriptor_lifetimes::StructuralTypeIndex<'_>,
        kind: DescriptorSlotKind,
        position: DescriptorPosition,
        queries: &mut DescriptorReadQueries,
        (source, source_type): (Option<DescriptorContentsQuery>, StructuralTypeId),
        (destination, ty): (PlaceId, StructuralTypeId),
    ) {
        let known = source.and_then(|query| {
            if query.selected_type_indexed(index, source_type)? != Some(ty) {
                return None;
            }
            Some((query, kind.owned_inventory_indexed(index, destination, ty)?))
        });
        let Some((source, inventory)) = known else {
            self.may_escape = true;
            return;
        };
        let from = source.observation();
        for slot in inventory.into_observations() {
            self.may_escape = true;
            let mut query = source.clone();
            query.steps.extend(
                slot.path
                    .iter()
                    .copied()
                    .map(DescriptorContentsStep::Address),
            );
            self.derivations.push((from.clone(), slot.clone()));
            queries.insert((position, from.clone(), slot), query);
        }
    }
}

pub struct DescriptorContentsOperand<'a> {
    pub root: PlaceId,
    pub root_type: StructuralTypeId,
    pub path: &'a [StructuralPathSegment],
    pub field: Option<semantic_vocabulary::StructuralFieldId>,
}

pub fn descriptor_contents_transfers(
    types: &[StructuralTypeDeclaration],
    slot_kind: DescriptorSlotKind,
    source: DescriptorContentsOperand<'_>,
    destination: DescriptorContentsOperand<'_>,
    value_type: StructuralTypeId,
    removes_source: bool,
    select: impl Fn(ValueId) -> Option<semantic_vocabulary::ScalarTerm>,
) -> Option<Vec<DescriptorContentsTransfer>> {
    let index = crate::descriptors::descriptor_lifetimes::StructuralTypeIndex::new(types);
    descriptor_contents_transfers_indexed(
        &index,
        slot_kind,
        source,
        destination,
        value_type,
        removes_source,
        select,
    )
}

pub fn descriptor_contents_transfers_indexed(
    index: &crate::descriptors::descriptor_lifetimes::StructuralTypeIndex<'_>,
    slot_kind: DescriptorSlotKind,
    source: DescriptorContentsOperand<'_>,
    destination: DescriptorContentsOperand<'_>,
    value_type: StructuralTypeId,
    removes_source: bool,
    select: impl Fn(ValueId) -> Option<semantic_vocabulary::ScalarTerm>,
) -> Option<Vec<DescriptorContentsTransfer>> {
    let mut inventory = slot_kind.owned_inventory_indexed(index, source.root, value_type)?;
    if inventory.slots.is_empty() && inventory.unknown_contents.is_empty() {
        return Some(Vec::new());
    }
    let source_type = source.root_type;
    let destination_type = destination.root_type;
    let source = descriptor_contents_query_with_indexed(
        index,
        source.root,
        source.root_type,
        source.path,
        source.field,
        &select,
    )?;
    let destination = descriptor_contents_query_with_indexed(
        index,
        destination.root,
        destination.root_type,
        destination.path,
        destination.field,
        select,
    )?;
    if !inventory.unknown_contents.is_empty() {
        if source.selected_type_indexed(index, source_type)? != Some(value_type)
            || destination.selected_type_indexed(index, destination_type)? != Some(value_type)
            || inventory.unknown_contents.iter().any(|packet| {
                packet.kind != super::UnknownContentsKind::Value
                    || packet.location.path.last() != Some(&DescriptorPathSegment::UnknownContents)
            })
        {
            return None;
        }
        if !source.is_exact_location() || !destination.is_exact_location() {
            if removes_source
                || !source.can_identify_packet_storage(index, source_type)
                || !destination.can_identify_packet_storage(index, destination_type)
            {
                return None;
            }
            inventory.slots.extend(
                inventory
                    .unknown_contents
                    .into_iter()
                    .map(|packet| packet.location),
            );
        }
    }
    let mut transfers = Vec::with_capacity(inventory.slots.len());
    for slot in inventory.slots {
        let mut source = source.clone();
        let mut destination = destination.clone();
        let suffix = slot.path.into_iter().map(DescriptorContentsStep::Address);
        source.steps.extend(suffix.clone());
        destination.steps.extend(suffix);
        transfers.push(DescriptorContentsTransfer {
            source,
            destination,
            removes_source,
        });
    }
    Some(transfers)
}

#[cfg(test)]
#[test]
fn unknown_payload_transfers_require_the_same_exact_carrier() {
    let first = StructuralTypeId::new(1).unwrap();
    let second = StructuralTypeId::new(2).unwrap();
    let declaration = |id| StructuralTypeDeclaration {
        declaration_identity: Default::default(),
        requires: Vec::new(),
        quotient_carrier: None,
        id,
        identity: terminal_psi::TerminalIdentityIndex::ABSENT,
        owns_linear_claim: true,
        no_code_affine_cleanup: false,
        multiplicity: terminal_psi::StructuralMultiplicity::Affine,
        descriptor_cleanup: false,
        has_erased_lifetimes: false,
        nominal_cleanup: None,
        shape: StructuralTypeShape::TypeParameter,
        scalar_restriction: None,
    };
    let array = StructuralTypeId::new(3).unwrap();
    let types = [
        declaration(first),
        declaration(second),
        StructuralTypeDeclaration {
            shape: StructuralTypeShape::FixedArray {
                element: first,
                length: terminal_psi::ArrayExtent::Literal(2),
            },
            ..declaration(array)
        },
    ];
    let operand = |root, root_type| DescriptorContentsOperand {
        root: PlaceId::new(root).unwrap(),
        root_type,
        path: &[],
        field: None,
    };
    assert!(
        descriptor_contents_transfers(
            &types,
            DescriptorSlotKind::BorrowedStorage,
            operand(1, first),
            operand(2, first),
            first,
            false,
            |_| None,
        )
        .is_some()
    );
    assert!(
        descriptor_contents_transfers(
            &types,
            DescriptorSlotKind::BorrowedStorage,
            operand(1, first),
            operand(2, second),
            first,
            false,
            |_| None,
        )
        .is_none()
    );
    let index = ValueId::new(7).unwrap();
    let path = [StructuralPathSegment::RuntimeIndex {
        index,
        obligation: semantic_vocabulary::ObligationId::new(1).unwrap(),
    }];
    let integer =
        semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
            .unwrap();
    let term = semantic_vocabulary::ScalarTerm::value(index, ScalarType::Integer(integer));
    let indexed = |binder, moving, selector: Option<semantic_vocabulary::ScalarTerm>| {
        descriptor_contents_transfers(
            &types,
            DescriptorSlotKind::BorrowedStorage,
            operand(1, binder),
            DescriptorContentsOperand {
                path: &path,
                ..operand(2, array)
            },
            binder,
            moving,
            |_| selector.clone(),
        )
    };
    let transfers = indexed(first, false, Some(term.clone())).unwrap();
    let [copy] = transfers.as_slice() else {
        panic!("one opaque value packet expected")
    };
    let packet = DescriptorContentsStep::Address(DescriptorPathSegment::UnknownContents);
    assert_eq!(copy.source.steps.as_slice(), std::slice::from_ref(&packet));
    assert_eq!(
        copy.destination.steps,
        [
            DescriptorContentsStep::Element {
                element: first,
                selector: Some(std::sync::Arc::new(term.clone()))
            },
            packet,
        ]
    );
    let broad = indexed(first, false, None).unwrap();
    assert_eq!(
        broad[0].destination.steps,
        [
            DescriptorContentsStep::Element {
                element: first,
                selector: None
            },
            DescriptorContentsStep::Address(DescriptorPathSegment::UnknownContents),
        ]
    );
    assert!(indexed(second, false, Some(term.clone())).is_none());
    assert!(indexed(first, true, Some(term)).is_none());

    let mut wildcard = DescriptorContentsQuery {
        root: PlaceId::new(1).unwrap(),
        steps: vec![
            DescriptorContentsStep::any_element(array),
            DescriptorContentsStep::any_element(first),
        ],
    };
    let outer = StructuralTypeId::new(4).unwrap();
    let nested = |outer_length, inner_length| {
        let mut inner = declaration(array);
        inner.shape = StructuralTypeShape::FixedArray {
            element: first,
            length: terminal_psi::ArrayExtent::Literal(inner_length),
        };
        let mut container = declaration(outer);
        container.shape = StructuralTypeShape::FixedArray {
            element: array,
            length: terminal_psi::ArrayExtent::Literal(outer_length),
        };
        [declaration(first), inner, container]
    };
    let identifies = |query: &DescriptorContentsQuery, types: &[StructuralTypeDeclaration]| {
        let index = crate::descriptors::descriptor_lifetimes::StructuralTypeIndex::new(types);
        query.can_identify_packet_storage(&index, outer)
    };
    assert!(identifies(&wildcard, &nested(2, 2)));
    assert!(!identifies(&wildcard, &nested(0, 2)));
    assert!(!identifies(&wildcard, &nested(2, 0)));
    wildcard.steps.push(DescriptorContentsStep::Address(
        DescriptorPathSegment::Referent,
    ));
    assert!(!identifies(&wildcard, &nested(2, 2)));
}

#[cfg(test)]
#[test]
fn inline_slots_require_a_matching_path_with_only_known_selectors() {
    use DescriptorContentsStep::Address;
    use DescriptorPathSegment::{FixedIndex, Referent};

    let root = PlaceId::new(1).unwrap();
    let mut slot = DescriptorLocation::whole(root);
    let mut query = DescriptorContentsQuery::from_location(&slot);
    assert!(query.is_exact_location());
    assert!(!query.selects_inline_slot(&slot));
    slot.path.push(FixedIndex(2));
    query.steps.push(Address(FixedIndex(2)));
    assert!(query.is_exact_location());
    assert!(!query.selects_inline_slot(&slot));

    let element = StructuralTypeId::new(1).unwrap();
    let selector = DescriptorContentsStep::Element {
        element,
        selector: Some(std::sync::Arc::new(semantic_vocabulary::ScalarTerm::value(
            ValueId::new(1).unwrap(),
            ScalarType::Integer(
                semantic_vocabulary::IntegerType::new(
                    semantic_vocabulary::IntegerSign::Unsigned,
                    64,
                )
                .unwrap(),
            ),
        ))),
    };
    query.steps.extend([selector.clone(), selector]);
    assert!(!query.is_exact_location());
    assert!(!query.selects_inline_slot(&slot));
    slot.path.extend([FixedIndex(0), FixedIndex(1)]);
    assert!(query.selects_inline_slot(&slot));
    slot.path[2] = Referent;
    assert!(!query.selects_inline_slot(&slot));
    slot.path[2] = FixedIndex(1);
    query.steps[2] = DescriptorContentsStep::any_element(element);
    assert!(!query.is_symbolic_location());
    assert!(!query.selects_inline_slot(&slot));
    query.steps.swap(1, 2);
    assert!(!query.selects_inline_slot(&slot));
}

#[cfg(test)]
#[test]
fn inline_layout_tracks_the_last_crossing_and_address_permissions() {
    use DescriptorContentsStep::Address;
    use DescriptorPathSegment::{Case, Extent, Field, FixedIndex, Referent};
    use semantic_vocabulary::{StructuralCaseId, StructuralFieldId};

    let root_type = StructuralTypeId::new(1).unwrap();
    let view = StructuralTypeShape::ElementView {
        element: root_type,
        access: None,
    };
    let array = StructuralTypeShape::FixedArray {
        element: root_type,
        length: terminal_psi::ArrayExtent::Literal(2),
    };
    let case = Address(Case(StructuralCaseId::new(1).unwrap()));
    let field = Address(Field(StructuralFieldId::new(1).unwrap()));
    let element = DescriptorContentsStep::any_element(root_type);
    let mut query = DescriptorContentsQuery {
        root: PlaceId::new(1).unwrap(),
        steps: Vec::new(),
    };
    let classify =
        |query: &DescriptorContentsQuery| query.inline_layout_with(root_type, |_, _| Some(&view));
    assert!(classify(&query).unwrap().is_inline());
    query
        .steps
        .extend([element.clone(), case.clone(), field.clone()]);
    let selected = classify(&query).unwrap();
    assert_eq!(selected.tail_start, 1);
    assert!(selected.address_steps_inline(false));
    assert!(
        query
            .inline_layout_with(root_type, |_, _| Some(&array))
            .unwrap()
            .is_inline()
    );

    query
        .steps
        .extend([Address(Referent), element, case, field]);
    let borrowed = classify(&query).unwrap();
    assert_eq!(borrowed.tail_start, 5);
    assert!(!borrowed.address_steps_inline(false));
    assert!(borrowed.address_steps_inline(true));
    query.steps.push(Address(FixedIndex(0)));
    let external = classify(&query).unwrap();
    assert_eq!(external.tail_start, 8);
    assert!(!external.address_steps_inline(true));
    query.steps.push(Address(Extent));
    assert_eq!(classify(&query), None);
}

/// A suffix stays in the selected value when it starts at or after
/// `tail_start`. Typed element steps can leave the value without crossing
/// an address step, so borrow checks track address crossings separately.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct InlineLayout {
    pub(crate) tail_start: usize, // First step index that stays inside the selected value; 0 means the whole query is inline.
    crosses_referent: bool, // True if any step before `tail_start` dereferenced a `Referent` segment.
    crosses_other_address: bool, // True if any non-`Referent` address step crossed into external storage.
    wildcard_without_positive_extent: bool, // True if an unindexed `Element` step hit a fixed array without a literal extent >= 1.
}

impl InlineLayout {
    pub(crate) fn is_inline(self) -> bool {
        self.tail_start == 0
    }

    pub(crate) fn address_steps_inline(self, allow_referents: bool) -> bool {
        !self.crosses_other_address && (allow_referents || !self.crosses_referent)
    }
}

impl DescriptorContentsQuery {
    pub(crate) fn is_exact_location(&self) -> bool {
        self.steps
            .iter()
            .all(|step| matches!(step, DescriptorContentsStep::Address(_)))
    }

    pub(crate) fn selects_inline_slot(&self, location: &DescriptorLocation) -> bool {
        if self.root != location.root || self.steps.len() != location.path.len() {
            return false;
        }
        let mut saw_selector = false;
        for (step, segment) in self.steps.iter().zip(&location.path) {
            if !step.may_match(&DescriptorContentsStep::Address(*segment)) {
                return false;
            }
            if let DescriptorContentsStep::Element { selector, .. } = step {
                if selector.is_none() {
                    return false;
                }
                saw_selector = true;
            }
        }
        saw_selector
    }

    pub(crate) fn retains_selector(&self) -> bool {
        self.steps.iter().any(|step| {
            matches!(
                step,
                DescriptorContentsStep::Element {
                    selector: Some(_),
                    ..
                }
            )
        })
    }

    pub(crate) fn without_selectors(&self) -> Self {
        Self {
            root: self.root,
            steps: self
                .steps
                .iter()
                .map(|step| match step {
                    DescriptorContentsStep::Element { element, .. } => {
                        DescriptorContentsStep::any_element(*element)
                    }
                    step => step.clone(),
                })
                .collect(),
        }
    }

    pub(crate) fn selects_packet(&self, root: PlaceId, parent: &[DescriptorPathSegment]) -> bool {
        let [
            prefix @ ..,
            DescriptorContentsStep::Element { .. },
            DescriptorContentsStep::Address(DescriptorPathSegment::UnknownContents),
        ] = self.steps.as_slice()
        else {
            return false;
        };
        self.root == root
            && prefix.len() == parent.len()
            && prefix
                .iter()
                .zip(parent)
                .all(|(step, segment)| *step == DescriptorContentsStep::Address(*segment))
    }

    // A wildcard normally needs a finite set of slots to merge old and
    // new loans. A caller-supplied array of copy parameters instead uses
    // an incoming element query; bounds are still proved at the access.
    fn can_identify_packet_storage(
        &self,
        index: &crate::descriptors::descriptor_lifetimes::StructuralTypeIndex<'_>,
        root_type: StructuralTypeId,
    ) -> bool {
        // The transfer already validated the selected type, including each
        // element's container. Only a wildcard needs storage enumeration.
        if !self
            .steps
            .iter()
            .any(|step| matches!(step, DescriptorContentsStep::Element { selector: None, .. }))
        {
            return true;
        }
        self.inline_layout_indexed(index, root_type)
            .is_some_and(|layout| {
                if !layout.is_inline() || !layout.wildcard_without_positive_extent {
                    return layout.is_inline();
                }
                let parent = self.observation().path;
                self.steps.len() == parent.len() + 1
                    && index.symbolic_copy_array(root_type, &parent)
            })
    }

    pub(crate) fn is_symbolic_location(&self) -> bool {
        let mut saw_selector = false;
        for step in &self.steps {
            match step {
                DescriptorContentsStep::Element {
                    selector: Some(_), ..
                } => saw_selector = true,
                DescriptorContentsStep::Element { selector: None, .. } => return false,
                DescriptorContentsStep::Address(_) => {}
            }
        }
        saw_selector
    }

    /// Summarize where the query crosses into external storage.
    pub(crate) fn inline_layout(
        &self,
        types: &[StructuralTypeDeclaration],
        root_type: StructuralTypeId,
    ) -> Option<InlineLayout> {
        self.inline_layout_with(root_type, |base, path| {
            let container = descriptor_location_type(types, base, path)?;
            Some(&terminal_psi::find_structural_type(types, container)?.shape)
        })
    }

    pub(crate) fn inline_layout_indexed(
        &self,
        types: &crate::descriptors::descriptor_lifetimes::StructuralTypeIndex<'_>,
        root_type: StructuralTypeId,
    ) -> Option<InlineLayout> {
        self.inline_layout_with(root_type, |base, path| {
            let container = types.descriptor_location_type(base, path)?;
            Some(&types.find(container)?.shape)
        })
    }

    fn inline_layout_with<'a>(
        &self,
        root_type: StructuralTypeId,
        mut container_shape: impl FnMut(
            StructuralTypeId,
            &[DescriptorPathSegment],
        ) -> Option<&'a StructuralTypeShape>,
    ) -> Option<InlineLayout> {
        let mut base = root_type;
        let mut path = Vec::new();
        let mut layout = InlineLayout::default();
        for (index, step) in self.steps.iter().enumerate() {
            let mut container = || container_shape(base, &path);
            let inline = match step {
                // Storage coordinates do not establish a scalar
                // value equation across a change of presentation.
                DescriptorContentsStep::Address(
                    DescriptorPathSegment::FixedRange { .. }
                    | DescriptorPathSegment::RepresentationView { .. }
                    | DescriptorPathSegment::RuntimeIndex { .. }
                    | DescriptorPathSegment::AnyElement
                    | DescriptorPathSegment::UnknownContents
                    | DescriptorPathSegment::Extent,
                ) => return None,
                DescriptorContentsStep::Address(DescriptorPathSegment::Referent) => false,
                DescriptorContentsStep::Address(DescriptorPathSegment::Case(_)) => true,
                DescriptorContentsStep::Address(DescriptorPathSegment::Field(_)) => {
                    matches!(path.last(), Some(DescriptorPathSegment::Case(_)))
                        || container().is_some_and(|shape| match shape {
                            StructuralTypeShape::Record { .. } => !shape.is_access_record(),
                            StructuralTypeShape::Mixed { .. }
                            | StructuralTypeShape::TargetSum { .. } => true,
                            _ => false,
                        })
                }
                DescriptorContentsStep::Address(DescriptorPathSegment::FixedIndex(_))
                | DescriptorContentsStep::Element { .. } => {
                    if let Some(StructuralTypeShape::FixedArray { length, .. }) = container() {
                        if matches!(step, DescriptorContentsStep::Element { selector: None, .. }) {
                            layout.wildcard_without_positive_extent |=
                                !matches!(length.literal(), Some(1..));
                        }
                        true
                    } else {
                        false
                    }
                }
            };
            if !inline {
                layout.tail_start = index + 1;
                match step {
                    DescriptorContentsStep::Address(DescriptorPathSegment::Referent) => {
                        layout.crosses_referent = true
                    }
                    DescriptorContentsStep::Address(_) => layout.crosses_other_address = true,
                    DescriptorContentsStep::Element { .. } => {}
                }
            }
            if index + 1 == self.steps.len() {
                break;
            }
            match step {
                DescriptorContentsStep::Address(segment) => path.push(*segment),
                DescriptorContentsStep::Element { element, .. } => {
                    base = *element;
                    path.clear();
                }
            }
        }
        Some(layout)
    }

    pub fn exact_location(&self) -> Option<DescriptorLocation> {
        Some(DescriptorLocation {
            root: self.root,
            path: self
                .steps
                .iter()
                .map(|step| match step {
                    DescriptorContentsStep::Address(segment) => Some(*segment),
                    DescriptorContentsStep::Element { .. } => None,
                })
                .collect::<Option<_>>()?,
        })
    }

    pub fn from_location(location: &DescriptorLocation) -> Self {
        Self {
            root: location.root,
            steps: location
                .path
                .iter()
                .cloned()
                .map(DescriptorContentsStep::Address)
                .collect(),
        }
    }

    pub fn observation(&self) -> DescriptorLocation {
        DescriptorLocation {
            root: self.root,
            path: self
                .steps
                .iter()
                .map_while(|step| match step {
                    DescriptorContentsStep::Address(segment) => Some(*segment),
                    DescriptorContentsStep::Element { .. } => None,
                })
                .collect(),
        }
    }

    pub(crate) fn selected_type(
        &self,
        types: &[StructuralTypeDeclaration],
        root_type: StructuralTypeId,
    ) -> Option<Option<StructuralTypeId>> {
        self.selected_type_using(types, root_type, |carrier, path, _| {
            descriptor_path(types, carrier, path)?;
            Some(descriptor_location_type(types, carrier, path))
        })
    }

    pub(crate) fn selected_type_indexed(
        &self,
        index: &crate::descriptors::descriptor_lifetimes::StructuralTypeIndex<'_>,
        root_type: StructuralTypeId,
    ) -> Option<Option<StructuralTypeId>> {
        let mut tip = root_type;
        let mut path = Vec::new();
        for step in &self.steps {
            match step {
                DescriptorContentsStep::Address(segment) => path.push(*segment),
                DescriptorContentsStep::Element { element, .. } => {
                    tip = index.resolved_tip(tip, &path, |_, _, _| None)??;
                    let declaration = index.find(tip)?;
                    match declaration.shape {
                        StructuralTypeShape::FixedArray {
                            element: actual, ..
                        }
                        | StructuralTypeShape::ElementView {
                            element: actual, ..
                        } if actual == *element => {}
                        _ => return None,
                    }
                    tip = *element;
                    path.clear();
                }
            }
        }
        if path.last() == Some(&DescriptorPathSegment::UnknownContents) {
            path.pop();
            let carrier = index.resolved_tip(tip, &path, |_, _, _| None)??;
            return index
                .find(carrier)?
                .shape
                .carries_hidden_contents()
                .then_some(Some(carrier));
        }
        index.resolved_tip(tip, &path, |_, _, _| None)
    }

    pub(crate) fn validate_indexed(
        &self,
        index: &crate::descriptors::descriptor_lifetimes::StructuralTypeIndex<'_>,
        root_type: StructuralTypeId,
    ) -> Option<()> {
        self.selected_type_indexed(index, root_type).map(|_| ())
    }

    pub fn validate(
        &self,
        types: &[StructuralTypeDeclaration],
        root_type: StructuralTypeId,
    ) -> Option<()> {
        self.selected_type(types, root_type).map(|_| ())
    }

    /// `location_type` answers `Some` for a path that resolves from
    /// its carrier, holding the structural type at the path's end
    /// when the end has one. A leaf need not: a byte view held in a
    /// field resolves and has no declaration of its own. A query may
    /// end at such a leaf and may not step through it.
    pub(crate) fn validate_using_indexed(
        &self,
        index: &crate::descriptors::descriptor_lifetimes::StructuralTypeIndex<'_>,
        root_type: StructuralTypeId,
        location_type: impl FnMut(
            StructuralTypeId,
            &[DescriptorPathSegment],
            bool,
        ) -> Option<Option<StructuralTypeId>>,
    ) -> Option<()> {
        self.selected_type_using_indexed(index, root_type, location_type)
            .map(|_| ())
    }

    pub(crate) fn selected_type_using_indexed(
        &self,
        index: &crate::descriptors::descriptor_lifetimes::StructuralTypeIndex<'_>,
        root_type: StructuralTypeId,
        mut location_type: impl FnMut(
            StructuralTypeId,
            &[DescriptorPathSegment],
            bool,
        ) -> Option<Option<StructuralTypeId>>,
    ) -> Option<Option<StructuralTypeId>> {
        let mut tip = root_type;
        let mut original = true;
        let mut path = Vec::new();
        for step in &self.steps {
            match step {
                DescriptorContentsStep::Address(segment) => path.push(*segment),
                DescriptorContentsStep::Element { element, .. } => {
                    tip = location_type(tip, &path, original)??;
                    let declaration = index.find(tip)?;
                    match declaration.shape {
                        StructuralTypeShape::FixedArray {
                            element: actual, ..
                        }
                        | StructuralTypeShape::ElementView {
                            element: actual, ..
                        } if actual == *element => {}
                        _ => return None,
                    }
                    tip = *element;
                    original = false;
                    path.clear();
                }
            }
        }
        if path.last() == Some(&DescriptorPathSegment::UnknownContents) {
            path.pop();
            let carrier = location_type(tip, &path, original)??;
            return index
                .find(carrier)?
                .shape
                .carries_hidden_contents()
                .then_some(Some(carrier));
        }
        location_type(tip, &path, original)
    }

    pub(crate) fn selected_type_using(
        &self,
        types: &[StructuralTypeDeclaration],
        root_type: StructuralTypeId,
        mut location_type: impl FnMut(
            StructuralTypeId,
            &[DescriptorPathSegment],
            bool,
        ) -> Option<Option<StructuralTypeId>>,
    ) -> Option<Option<StructuralTypeId>> {
        let mut tip = root_type;
        let mut original = true;
        let mut path = Vec::new();
        for step in &self.steps {
            match step {
                DescriptorContentsStep::Address(segment) => path.push(*segment),
                DescriptorContentsStep::Element { element, .. } => {
                    tip = location_type(tip, &path, original)??;
                    let declaration = terminal_psi::find_structural_type(types, tip)?;
                    match declaration.shape {
                        StructuralTypeShape::FixedArray {
                            element: actual, ..
                        }
                        | StructuralTypeShape::ElementView {
                            element: actual, ..
                        } if actual == *element => {}
                        _ => return None,
                    }
                    tip = *element;
                    original = false;
                    path.clear();
                }
            }
        }
        if path.last() == Some(&DescriptorPathSegment::UnknownContents) {
            path.pop();
            let carrier = location_type(tip, &path, original)??;
            return terminal_psi::find_structural_type(types, carrier)?
                .shape
                .carries_hidden_contents()
                .then_some(Some(carrier));
        }
        location_type(tip, &path, original)
    }

    /// Append a checked inline projection using the selected value's
    /// own field declarations. Unknown addresses, windows and past
    /// captures cannot become an exact memory-access query here.
    pub(crate) fn projected(
        &self,
        index: &crate::descriptors::descriptor_lifetimes::StructuralTypeIndex<'_>,
        root_type: StructuralTypeId,
        projection: &Projection,
        through_contents: bool,
    ) -> Option<Self> {
        let path = projection.static_access_path()?;
        if path.is_empty() {
            self.validate_indexed(index, root_type)?;
            return Some(self.clone());
        }
        let mut query = self.clone();
        let mut selected = self.selected_type_indexed(index, root_type)??;
        // A projected incoming reference supplies its pointee's address.
        // Keep the slot holding the reference in the path so its enclosing
        // policies and the referent's field policies both apply.
        if through_contents
            && let StructuralTypeShape::Reference { referent, .. } = index.find(selected)?.shape
            && !(matches!(path.first(), Some(StructuralPathSegment::Referent))
                && !matches!(
                    index.find(referent).map(|ty| &ty.shape),
                    Some(StructuralTypeShape::Reference { .. })
                ))
        {
            query.steps.push(DescriptorContentsStep::Address(
                DescriptorPathSegment::Referent,
            ));
            selected = referent;
        }
        let suffix = descriptor_contents_query_with_indexed(
            index,
            self.root,
            selected,
            &path,
            None,
            |_| None,
        )?;
        query.steps.extend(suffix.steps);
        query.validate_indexed(index, root_type)?;
        Some(query)
    }

    /// Inline byte fields and separately declared byte values can both carry
    /// a view. A scalar field has no backing descriptor to trace.
    #[cfg(test)]
    pub(crate) fn access_byte_carrier(
        &self,
        types: &[StructuralTypeDeclaration],
        root_type: StructuralTypeId,
    ) -> Option<Option<terminal_psi::ByteSequenceCarrier>> {
        let mut bytes = None;
        self.selected_type_using(types, root_type, |carrier, address, _| {
            let path = descriptor_path(types, carrier, address)?;
            let selected = descriptor_location_type(types, carrier, address);
            bytes = match selected {
                Some(tip) => match terminal_psi::find_structural_type(types, tip)?.shape {
                    StructuralTypeShape::ByteSequence(bytes) => Some(bytes),
                    _ => None,
                },
                None => {
                    let bytes = crate::runtime_structural_field(types.iter(), carrier, &path)
                        .and_then(|field| field.field_type.byte_sequence_carrier());
                    if bytes.is_none() {
                        crate::primitive_read_projection_type(types.iter(), carrier, &path)?;
                    }
                    bytes
                }
            };
            Some(selected)
        })?;
        Some(bytes)
    }

    pub(crate) fn access_byte_carrier_indexed(
        &self,
        types: &crate::descriptors::descriptor_lifetimes::StructuralTypeIndex<'_>,
        root_type: StructuralTypeId,
    ) -> Option<Option<terminal_psi::ByteSequenceCarrier>> {
        if self.steps.is_empty() {
            return Some(match types.find(root_type)?.shape {
                StructuralTypeShape::ByteSequence(bytes) => Some(bytes),
                _ => None,
            });
        }
        // Allocation-free fast path for pure Address paths (`Field`, `Case`,
        // `FixedIndex`, `Referent`) — falling through to the general path on
        // any unusual shape so behavior is 100% identical.
        let fast_result: Option<Option<terminal_psi::ByteSequenceCarrier>> = 'fast: {
            use crate::StructuralDeclarations;
            let declarations = &types;
            let mut tip = root_type;
            let mut case_fields: Option<&[terminal_psi::StructuralFieldDeclaration]> = None;
            let step_count = self.steps.len();
            for (step_index, step) in self.steps.iter().enumerate() {
                let DescriptorContentsStep::Address(segment) = step else {
                    break 'fast None;
                };
                let Some(declaration) = declarations.unique(tip) else {
                    break 'fast None;
                };
                match segment {
                    DescriptorPathSegment::Referent if case_fields.is_none() => {
                        let StructuralTypeShape::Reference { referent, .. } = declaration.shape
                        else {
                            break 'fast None;
                        };
                        tip = referent;
                    }
                    DescriptorPathSegment::FixedIndex(index) if case_fields.is_none() => {
                        match declaration.shape {
                            StructuralTypeShape::FixedArray {
                                element,
                                length: terminal_psi::ArrayExtent::Literal(extent),
                            } if *index < extent => {
                                tip = element;
                            }
                            _ => break 'fast None,
                        }
                    }
                    DescriptorPathSegment::Case(id) if case_fields.is_none() => {
                        let Some(cases) = declaration.shape.sum_cases() else {
                            break 'fast None;
                        };
                        let mut matched = None;
                        for case in cases {
                            if case.id == *id {
                                if matched.is_some() {
                                    break 'fast None;
                                }
                                matched = Some(case.fields.as_slice());
                            }
                        }
                        let Some(fields) = matched else {
                            break 'fast None;
                        };
                        case_fields = Some(fields);
                    }
                    DescriptorPathSegment::Field(id) => {
                        let fields = match case_fields.take() {
                            Some(fields) => fields,
                            None => match &declaration.shape {
                                StructuralTypeShape::Record { fields, .. } => fields.as_slice(),
                                _ => break 'fast None,
                            },
                        };
                        let mut matched = None;
                        for field in fields {
                            if field.id == *id && !field.relevance.is_erased() {
                                if matched.is_some() {
                                    break 'fast None;
                                }
                                matched = Some(field);
                            }
                        }
                        let Some(field) = matched else {
                            break 'fast None;
                        };
                        tip = match field.field_type {
                            terminal_psi::StructuralFieldType::Structural(next_id) => next_id,
                            _ => match declarations.inline_carrier(field) {
                                Some(decl) => decl.id,
                                None if step_index + 1 == step_count => {
                                    if let Some(carrier) = field.field_type.byte_sequence_carrier()
                                    {
                                        return Some(Some(carrier));
                                    }
                                    break 'fast None;
                                }
                                None => break 'fast None,
                            },
                        };
                    }
                    _ => break 'fast None,
                }
            }
            if case_fields.is_some() {
                break 'fast None;
            }
            let Some(final_decl) = types.find(tip) else {
                break 'fast None;
            };
            Some(match final_decl.shape {
                StructuralTypeShape::ByteSequence(bytes) => Some(bytes),
                _ => None,
            })
        };
        if let Some(carrier) = fast_result {
            return Some(carrier);
        }
        let mut bytes = None;
        let mut tip = root_type;
        let mut path = Vec::new();
        let mut resolve_segment = |carrier: StructuralTypeId, address: &[DescriptorPathSegment]| {
            let projected = types.descriptor_path(carrier, address)?;
            let selected = types.descriptor_location_type(carrier, address);
            bytes = match selected {
                Some(tip) => match types.find(tip)?.shape {
                    StructuralTypeShape::ByteSequence(bytes) => Some(bytes),
                    _ => None,
                },
                None => {
                    let bytes = crate::runtime_structural_field(types, carrier, &projected)
                        .and_then(|field| field.field_type.byte_sequence_carrier());
                    if bytes.is_none() {
                        crate::primitive_read_projection_type(types, carrier, &projected)?;
                    }
                    bytes
                }
            };
            Some(selected)
        };
        for step in &self.steps {
            match step {
                DescriptorContentsStep::Address(segment) => path.push(*segment),
                DescriptorContentsStep::Element { element, .. } => {
                    tip = resolve_segment(tip, &path)??;
                    let declaration = types.find(tip)?;
                    match declaration.shape {
                        StructuralTypeShape::FixedArray {
                            element: actual, ..
                        }
                        | StructuralTypeShape::ElementView {
                            element: actual, ..
                        } if actual == *element => {}
                        _ => return None,
                    }
                    tip = *element;
                    path.clear();
                }
            }
        }
        if path.last() == Some(&DescriptorPathSegment::UnknownContents) {
            path.pop();
            let carrier = resolve_segment(tip, &path)??;
            types
                .find(carrier)?
                .shape
                .carries_hidden_contents()
                .then_some(())?;
        } else {
            resolve_segment(tip, &path)?;
        }
        Some(bytes)
    }

    /// A slice or runtime-indexed element may select different offsets on each
    /// invocation. Its enclosing inline array or element step bounds every
    /// element while retaining the field's policies.
    pub(crate) fn access_bound(
        &self,
        index: &crate::descriptors::descriptor_lifetimes::StructuralTypeIndex<'_>,
        root_type: StructuralTypeId,
        projection: &Projection,
        through_contents: bool,
        mut position_exists: impl FnMut(DescriptorPosition) -> bool,
    ) -> Option<Self> {
        if let Some(exact) = self.projected(index, root_type, projection, through_contents) {
            return Some(exact);
        }
        if !projection.indirect
            && !projection.is_native_enclosing_storage()
            && !projection.is_within_region_enclosing_storage()
            && !projection.is_resident_extent_view()
        {
            let mut query = self.clone();
            let raw_path_result =
                projection.validate_captured_storage_address(&mut position_exists);
            let single_byte_element = |path: &[StructuralPathSegment]| {
                matches!(
                    path,
                    [StructuralPathSegment::RuntimeIndex { .. }
                        | StructuralPathSegment::FixedIndex(_)]
                )
            };
            if let Some(Some(_)) = self.access_byte_carrier_indexed(index, root_type) {
                let is_single_element = match &raw_path_result {
                    Ok(Some(raw_path)) => single_byte_element(raw_path),
                    _ => matches!(
                        projection
                            .captured_element_bound_path(&mut position_exists)
                            .as_deref(),
                        Some([terminal_psi::ReferenceOriginProjection::Element])
                    ),
                };
                if is_single_element {
                    query.validate_indexed(index, root_type)?;
                    return Some(query);
                }
            }
            let mut selected = self.selected_type_indexed(index, root_type)??;
            if through_contents
                && let StructuralTypeShape::Reference { referent, .. } = index.find(selected)?.shape
            {
                query.steps.push(DescriptorContentsStep::Address(
                    DescriptorPathSegment::Referent,
                ));
                selected = referent;
            }
            let suffix = if let Ok(Some(raw_path)) = raw_path_result {
                (!raw_path.iter().any(|segment| {
                    matches!(
                        segment,
                        StructuralPathSegment::Referent
                            | StructuralPathSegment::FixedRange { .. }
                            | StructuralPathSegment::RepresentationView { .. }
                    )
                }))
                .then_some(raw_path)
                .and_then(|raw_path| {
                    descriptor_contents_query_indexed(index, self.root, selected, &raw_path, None)
                        .or_else(|| {
                            matches!(
                                raw_path.last(),
                                Some(
                                    StructuralPathSegment::RuntimeIndex { .. }
                                        | StructuralPathSegment::FixedIndex(_)
                                )
                            )
                            .then(|| &raw_path[..raw_path.len() - 1])
                            .and_then(|prefix_path| {
                                let prefix_query = descriptor_contents_query_indexed(
                                    index,
                                    self.root,
                                    selected,
                                    prefix_path,
                                    None,
                                )?;
                                prefix_query
                                    .access_byte_carrier_indexed(index, selected)
                                    .flatten()
                                    .map(|_| prefix_query)
                            })
                        })
                })
            } else {
                projection
                    .captured_element_bound_path(&mut position_exists)
                    .and_then(|origin_path| {
                        descriptor_contents_query_for_origin_path(
                            index.types(),
                            self.root,
                            selected,
                            &origin_path,
                        )
                        .or_else(|| {
                            matches!(
                                origin_path.last(),
                                Some(terminal_psi::ReferenceOriginProjection::Element)
                            )
                            .then(|| &origin_path[..origin_path.len() - 1])
                            .and_then(|prefix_path| {
                                let prefix_query = descriptor_contents_query_for_origin_path(
                                    index.types(),
                                    self.root,
                                    selected,
                                    prefix_path,
                                )?;
                                prefix_query
                                    .access_byte_carrier_indexed(index, selected)
                                    .flatten()
                                    .map(|_| prefix_query)
                            })
                        })
                    })
            };
            if let Some(suffix) = suffix {
                query.steps.extend(suffix.steps);
                query.validate_indexed(index, root_type)?;
                return Some(query);
            }
        }
        let array = if let Some(input) = projection
            .enclosing_window_input_path(&mut position_exists)
            .or_else(|| projection.window_presentation_input_path(index, &mut position_exists))
        {
            self.projected(index, root_type, &Projection::new(input), through_contents)?
        } else {
            let origin_path =
                projection.captured_window_element_bound_path(&mut position_exists)?;
            let mut query = self.clone();
            let mut selected = self.selected_type_indexed(index, root_type)??;
            if through_contents
                && let StructuralTypeShape::Reference { referent, .. } = index.find(selected)?.shape
            {
                query.steps.push(DescriptorContentsStep::Address(
                    DescriptorPathSegment::Referent,
                ));
                selected = referent;
            }
            let suffix = descriptor_contents_query_for_origin_path(
                index.types(),
                self.root,
                selected,
                &origin_path,
            )?;
            query.steps.extend(suffix.steps);
            query.validate_indexed(index, root_type)?;
            query
        };
        let value_type = array.selected_type_indexed(index, root_type)??;
        match index.find(value_type)?.shape {
            StructuralTypeShape::FixedArray { .. }
            | StructuralTypeShape::ByteSequence(
                terminal_psi::ByteSequenceCarrier::BoundedOwned { .. }
                | terminal_psi::ByteSequenceCarrier::BorrowedView { .. }
                | terminal_psi::ByteSequenceCarrier::BoundedView { .. },
            )
            | StructuralTypeShape::ElementView { .. } => Some(array),
            _ => None,
        }
    }

    pub(crate) fn conservative_projection_indexed(
        &self,
        index: &crate::descriptors::descriptor_lifetimes::StructuralTypeIndex<'_>,
        root_type: StructuralTypeId,
    ) -> Option<Projection> {
        let prefix = self.observation();
        let mut projection = Projection::new(&index.descriptor_path(root_type, &prefix.path)?);
        projection.exact = false;
        projection.indirect = true;
        Some(projection.without_captured_address())
    }
}

pub fn descriptor_contents_query(
    types: &[StructuralTypeDeclaration],
    root: PlaceId,
    root_type: StructuralTypeId,
    path: &[StructuralPathSegment],
    final_field: Option<semantic_vocabulary::StructuralFieldId>,
) -> Option<DescriptorContentsQuery> {
    descriptor_contents_query_with(types, root, root_type, path, final_field, |_| None)
}

#[derive(PartialEq, Eq)]
pub(crate) enum ByteSequenceAccess {
    Descriptor,
    Bytes,
}

impl ByteSequenceAccess {
    pub(crate) fn for_operation(operation: &terminal_psi::OperationKind) -> Option<Self> {
        use terminal_psi::OperationKind as Op;
        match operation {
            Op::ByteSequenceLength { .. }
            | Op::StructuralByteSequenceFieldLength { .. }
            | Op::ByteSequenceSubslice { .. }
            | Op::ElementViewLength { .. }
            | Op::ElementViewSubslice { .. }
            | Op::ElementViewFixedArray { .. }
            | Op::StructuralByteViewFieldStore { .. } => Some(Self::Descriptor),
            Op::ByteSequenceRead { .. }
            | Op::ByteSequenceWrite { .. }
            | Op::StructuralByteSequenceFieldRead { .. }
            | Op::StructuralByteSequenceFieldByteStore { .. }
            | Op::ByteSequenceStore { .. }
            | Op::StructuralByteSequenceFieldStore { .. }
            | Op::EstablishByteSequenceConcatenation { .. }
            | Op::ByteSequenceEqual { .. }
            | Op::ByteSequencePredicate { .. } => Some(Self::Bytes),
            _ => None,
        }
    }
}

pub(crate) fn storage_use_keeps_query(
    operation: &terminal_psi::OperationKind,
    _query: &DescriptorContentsQuery,
    bytes: Option<Option<terminal_psi::ByteSequenceCarrier>>,
) -> bool {
    bytes.is_some_and(|bytes| {
        !bytes.is_some_and(|carrier| {
            !(ByteSequenceAccess::for_operation(operation).is_some()
                // Copying a shared view reads its descriptor. A later
                // byte access still resolves and checks the backing.
                || (matches!(operation, terminal_psi::OperationKind::StructuralLeafCopy { .. })
                    && carrier.is_shared_readable_view())
                // Moving or passing a borrowed byte view (whole value or struct
                // field) transfers its descriptor intact; later byte reads and
                // writes still resolve and check the backing.
                || (carrier.is_borrowed()
                    && (matches!(
                        operation,
                        terminal_psi::OperationKind::MoveStructuralValue { .. }
                            | terminal_psi::OperationKind::MoveStructuralField { .. }
                            | terminal_psi::OperationKind::StoreStructuralField { .. }
                    ) || matches!(
                        operation,
                        terminal_psi::call_structural_argument_variants!(_arguments)
                    ))))
        })
    })
}

#[cfg(test)]
pub(crate) fn descriptor_storage_use_source(
    types: &[StructuralTypeDeclaration],
    root_type: Option<StructuralTypeId>,
    operation: &terminal_psi::OperationKind,
    used: terminal_psi::StructuralStorageUse<'_>,
    select: impl Fn(semantic_vocabulary::ValueId) -> Option<semantic_vocabulary::ScalarTerm>,
) -> crate::descriptor_lifetimes::DescriptorFlowSource {
    use crate::descriptor_lifetimes::DescriptorFlowSource;
    use terminal_psi::StructuralStorageUse;

    let (root, query) = match used {
        StructuralStorageUse::Place(root) => (
            root,
            Some(DescriptorContentsQuery::from_location(
                &DescriptorLocation::whole(root),
            )),
        ),
        StructuralStorageUse::Projection(source) => (
            source.root,
            root_type.and_then(|ty| {
                descriptor_contents_query_with(
                    types,
                    source.root,
                    ty,
                    source.path,
                    source.field,
                    &select,
                )
            }),
        ),
        StructuralStorageUse::Canonical { root, path } => (
            root,
            root_type.and_then(|ty| {
                let location = crate::descriptor_lifetimes::canonical_descriptor_location(
                    types, root, ty, path,
                )?;
                Some(DescriptorContentsQuery::from_location(&location))
            }),
        ),
        StructuralStorageUse::ObservedField { root, path, field } => (
            root,
            root_type.and_then(|ty| {
                let mut selected = path.to_vec();
                selected.push(semantic_vocabulary::CanonicalStructuralPathSegment::Field(
                    field,
                ));
                let location = crate::descriptor_lifetimes::canonical_descriptor_location(
                    types, root, ty, &selected,
                )?;
                Some(DescriptorContentsQuery::from_location(&location))
            }),
        ),
        StructuralStorageUse::Element { descriptor, path } => {
            let query = (|| {
                let (index, obligation) = match operation {
                    terminal_psi::OperationKind::ElementViewRead {
                        index, obligation, ..
                    }
                    | terminal_psi::OperationKind::ElementViewWrite {
                        index, obligation, ..
                    } => (*index, *obligation),
                    _ => return None,
                };
                let mut selected = descriptor.path.to_vec();
                if let Some(field) = descriptor.field {
                    let field = crate::projected_field_declaration(
                        types.iter(),
                        root_type?,
                        descriptor.path,
                        field,
                    )?;
                    selected.push(StructuralPathSegment::Field(field.identity));
                }
                selected.push(StructuralPathSegment::RuntimeIndex { index, obligation });
                selected.extend_from_slice(path);
                descriptor_contents_query_with(
                    types,
                    descriptor.root,
                    root_type?,
                    &selected,
                    None,
                    &select,
                )
            })();
            (descriptor.root, query)
        }
        StructuralStorageUse::Type(_) => unreachable!("a type is not an operation operand"),
    };
    // Byte instructions identify the displayed view here. Their permission
    // check traces its loan separately, so a header cannot stand in for its
    // backing. Other transfers still need their own exact access footprint.
    let query = query.filter(|query| {
        let Some(root_type) = root_type else {
            return false;
        };
        storage_use_keeps_query(
            operation,
            query,
            query.access_byte_carrier(types, root_type),
        )
    });
    DescriptorFlowSource::from_query(root, query)
}

pub(crate) fn descriptor_storage_use_source_indexed(
    types: &crate::descriptors::descriptor_lifetimes::StructuralTypeIndex<'_>,
    root_type: Option<StructuralTypeId>,
    operation: &terminal_psi::OperationKind,
    used: terminal_psi::StructuralStorageUse<'_>,
    select: impl Fn(semantic_vocabulary::ValueId) -> Option<semantic_vocabulary::ScalarTerm>,
) -> crate::descriptor_lifetimes::DescriptorFlowSource {
    use crate::descriptor_lifetimes::DescriptorFlowSource;
    use terminal_psi::StructuralStorageUse;

    let (root, query) = match used {
        StructuralStorageUse::Place(root) => (
            root,
            Some(DescriptorContentsQuery::from_location(
                &DescriptorLocation::whole(root),
            )),
        ),
        StructuralStorageUse::Projection(source) => (
            source.root,
            root_type.and_then(|ty| {
                descriptor_contents_query_with_indexed(
                    types,
                    source.root,
                    ty,
                    source.path,
                    source.field,
                    &select,
                )
                .or_else(|| {
                    if source.field.is_some() {
                        return None;
                    }
                    let prefix =
                        super::invocation::erased_argument_runtime_prefix(types, ty, source.path)?;
                    descriptor_contents_query_with_indexed(
                        types,
                        source.root,
                        ty,
                        prefix,
                        None,
                        &select,
                    )
                })
            }),
        ),
        StructuralStorageUse::Canonical { root, path } => (
            root,
            root_type.and_then(|ty| {
                let location = types.canonical_descriptor_location(root, ty, path)?;
                Some(DescriptorContentsQuery::from_location(&location))
            }),
        ),
        StructuralStorageUse::ObservedField { root, path, field } => (
            root,
            root_type.and_then(|ty| {
                let mut selected = path.to_vec();
                selected.push(semantic_vocabulary::CanonicalStructuralPathSegment::Field(
                    field,
                ));
                let location = types.canonical_descriptor_location(root, ty, &selected)?;
                Some(DescriptorContentsQuery::from_location(&location))
            }),
        ),
        StructuralStorageUse::Element { descriptor, path } => {
            let query = (|| {
                let (index, obligation) = match operation {
                    terminal_psi::OperationKind::ElementViewRead {
                        index, obligation, ..
                    }
                    | terminal_psi::OperationKind::ElementViewWrite {
                        index, obligation, ..
                    } => (*index, *obligation),
                    _ => return None,
                };
                let mut selected = descriptor.path.to_vec();
                if let Some(field) = descriptor.field {
                    let field = crate::projected_field_declaration(
                        types,
                        root_type?,
                        descriptor.path,
                        field,
                    )?;
                    selected.push(StructuralPathSegment::Field(field.identity));
                }
                selected.push(StructuralPathSegment::RuntimeIndex { index, obligation });
                selected.extend_from_slice(path);
                descriptor_contents_query_with_indexed(
                    types,
                    descriptor.root,
                    root_type?,
                    &selected,
                    None,
                    &select,
                )
            })();
            (descriptor.root, query)
        }
        StructuralStorageUse::Type(_) => unreachable!("a type is not an operation operand"),
    };
    let query = query.filter(|query| {
        let Some(root_type) = root_type else {
            return false;
        };
        storage_use_keeps_query(
            operation,
            query,
            query.access_byte_carrier_indexed(types, root_type),
        )
    });
    DescriptorFlowSource::from_query(root, query)
}

/// Capture a typed storage query and its already-selected index terms.
/// An unknown index remains an element query rather than a fixed cell.
pub fn descriptor_contents_query_with(
    types: &[StructuralTypeDeclaration],
    root: PlaceId,
    root_type: StructuralTypeId,
    path: &[StructuralPathSegment],
    final_field: Option<semantic_vocabulary::StructuralFieldId>,
    select: impl Fn(semantic_vocabulary::ValueId) -> Option<semantic_vocabulary::ScalarTerm>,
) -> Option<DescriptorContentsQuery> {
    let mut query = DescriptorContentsQuery {
        root,
        steps: Vec::new(),
    };
    let mut tip = root_type;
    let mut static_path = Vec::new();
    for segment in path {
        match segment {
            StructuralPathSegment::RuntimeIndex { index, .. } => {
                let prefix = descriptor_location(types, root, tip, &static_path, None)?;
                tip = descriptor_location_type(types, tip, &prefix.path)?;
                query
                    .steps
                    .extend(prefix.path.into_iter().map(DescriptorContentsStep::Address));
                let declaration = terminal_psi::find_structural_type(types, tip)?;
                let element = match declaration.shape {
                    StructuralTypeShape::FixedArray { element, .. }
                    | StructuralTypeShape::ElementView { element, .. } => element,
                    _ => return None,
                };
                let selector = select(*index);
                let fixed = inline_selected_index(&declaration.shape, selector.as_ref());
                query.steps.push(match fixed {
                    Some(index) => {
                        DescriptorContentsStep::Address(DescriptorPathSegment::FixedIndex(index))
                    }
                    None => DescriptorContentsStep::Element {
                        element,
                        selector: selector.map(std::sync::Arc::new),
                    },
                });
                tip = element;
                static_path.clear();
            }
            StructuralPathSegment::FixedIndex(idx) => {
                let prefix = descriptor_location(types, root, tip, &static_path, None)?;
                tip = descriptor_location_type(types, tip, &prefix.path)?;
                query
                    .steps
                    .extend(prefix.path.into_iter().map(DescriptorContentsStep::Address));
                let declaration = terminal_psi::find_structural_type(types, tip)?;
                let (step, element) = fixed_index_contents_step(&declaration.shape, *idx)?;
                query.steps.push(step);
                tip = element;
                static_path.clear();
            }
            _ => {
                static_path.push(segment.clone());
            }
        }
    }
    let suffix = descriptor_location(types, root, tip, &static_path, final_field)?;
    query
        .steps
        .extend(suffix.path.into_iter().map(DescriptorContentsStep::Address));
    query.validate(types, root_type)?;
    Some(query)
}

fn fixed_index_contents_step(
    shape: &StructuralTypeShape,
    idx: u64,
) -> Option<(DescriptorContentsStep, StructuralTypeId)> {
    match shape {
        StructuralTypeShape::FixedArray {
            element,
            length: terminal_psi::ArrayExtent::Literal(extent),
        } => {
            if idx >= *extent {
                return None;
            }
            Some((
                DescriptorContentsStep::Address(DescriptorPathSegment::FixedIndex(idx)),
                *element,
            ))
        }
        StructuralTypeShape::FixedArray { element, .. }
        | StructuralTypeShape::ElementView { element, .. } => Some((
            DescriptorContentsStep::Element {
                element: *element,
                selector: None,
            },
            *element,
        )),
        _ => None,
    }
}

fn descriptor_contents_query_for_origin_path(
    types: &[StructuralTypeDeclaration],
    root: PlaceId,
    root_type: StructuralTypeId,
    path: &[terminal_psi::ReferenceOriginProjection],
) -> Option<DescriptorContentsQuery> {
    let mut query = DescriptorContentsQuery {
        root,
        steps: Vec::new(),
    };
    let mut tip = root_type;
    let mut static_path = Vec::new();
    for segment in path {
        match segment {
            terminal_psi::ReferenceOriginProjection::Element => {
                let prefix = descriptor_location(types, root, tip, &static_path, None)?;
                tip = descriptor_location_type(types, tip, &prefix.path)?;
                query
                    .steps
                    .extend(prefix.path.into_iter().map(DescriptorContentsStep::Address));
                let declaration = terminal_psi::find_structural_type(types, tip)?;
                let element = match declaration.shape {
                    StructuralTypeShape::FixedArray { element, .. }
                    | StructuralTypeShape::ElementView { element, .. } => element,
                    _ => return None,
                };
                query.steps.push(DescriptorContentsStep::Element {
                    element,
                    selector: None,
                });
                tip = element;
                static_path.clear();
            }
            terminal_psi::ReferenceOriginProjection::Exact(StructuralPathSegment::FixedIndex(
                idx,
            )) => {
                let prefix = descriptor_location(types, root, tip, &static_path, None)?;
                tip = descriptor_location_type(types, tip, &prefix.path)?;
                query
                    .steps
                    .extend(prefix.path.into_iter().map(DescriptorContentsStep::Address));
                let declaration = terminal_psi::find_structural_type(types, tip)?;
                let (step, element) = fixed_index_contents_step(&declaration.shape, *idx)?;
                query.steps.push(step);
                tip = element;
                static_path.clear();
            }
            terminal_psi::ReferenceOriginProjection::Exact(segment) => {
                if matches!(
                    segment,
                    StructuralPathSegment::Referent
                        | StructuralPathSegment::FixedRange { .. }
                        | StructuralPathSegment::RepresentationView { .. }
                ) {
                    return None;
                }
                static_path.push(segment.clone());
            }
        }
    }
    let suffix = descriptor_location(types, root, tip, &static_path, None)?;
    query
        .steps
        .extend(suffix.path.into_iter().map(DescriptorContentsStep::Address));
    query.validate(types, root_type)?;
    Some(query)
}

pub fn descriptor_contents_query_indexed(
    index: &crate::descriptors::descriptor_lifetimes::StructuralTypeIndex<'_>,
    root: PlaceId,
    root_type: StructuralTypeId,
    path: &[StructuralPathSegment],
    final_field: Option<semantic_vocabulary::StructuralFieldId>,
) -> Option<DescriptorContentsQuery> {
    descriptor_contents_query_with_indexed(index, root, root_type, path, final_field, |_| None)
}

pub fn descriptor_contents_query_with_indexed(
    index: &crate::descriptors::descriptor_lifetimes::StructuralTypeIndex<'_>,
    root: PlaceId,
    root_type: StructuralTypeId,
    path: &[StructuralPathSegment],
    final_field: Option<semantic_vocabulary::StructuralFieldId>,
    select: impl Fn(semantic_vocabulary::ValueId) -> Option<semantic_vocabulary::ScalarTerm>,
) -> Option<DescriptorContentsQuery> {
    let mut query = DescriptorContentsQuery {
        root,
        steps: Vec::new(),
    };
    let mut tip = root_type;
    let mut static_path = Vec::new();
    for segment in path {
        match segment {
            StructuralPathSegment::RuntimeIndex { index: idx, .. } => {
                let prefix = index.descriptor_location(root, tip, &static_path, None)?;
                tip = index.descriptor_location_type(tip, &prefix.path)?;
                query
                    .steps
                    .extend(prefix.path.into_iter().map(DescriptorContentsStep::Address));
                let declaration = index.find(tip)?;
                let element = match declaration.shape {
                    StructuralTypeShape::FixedArray { element, .. }
                    | StructuralTypeShape::ElementView { element, .. } => element,
                    _ => return None,
                };
                let selector = select(*idx);
                let fixed = inline_selected_index(&declaration.shape, selector.as_ref());
                query.steps.push(match fixed {
                    Some(index) => {
                        DescriptorContentsStep::Address(DescriptorPathSegment::FixedIndex(index))
                    }
                    None => DescriptorContentsStep::Element {
                        element,
                        selector: selector.map(std::sync::Arc::new),
                    },
                });
                tip = element;
                static_path.clear();
            }
            StructuralPathSegment::FixedIndex(idx) => {
                let prefix = index.descriptor_location(root, tip, &static_path, None)?;
                tip = index.descriptor_location_type(tip, &prefix.path)?;
                query
                    .steps
                    .extend(prefix.path.into_iter().map(DescriptorContentsStep::Address));
                let declaration = index.find(tip)?;
                let (step, element) = fixed_index_contents_step(&declaration.shape, *idx)?;
                query.steps.push(step);
                tip = element;
                static_path.clear();
            }
            _ => {
                static_path.push(segment.clone());
            }
        }
    }
    let suffix = index.descriptor_location(root, tip, &static_path, final_field)?;
    query
        .steps
        .extend(suffix.path.into_iter().map(DescriptorContentsStep::Address));
    query.validate_indexed(index, root_type)?;
    Some(query)
}

pub(crate) fn inline_selected_index(
    shape: &StructuralTypeShape,
    selector: Option<&semantic_vocabulary::ScalarTerm>,
) -> Option<u64> {
    let StructuralTypeShape::FixedArray {
        length: terminal_psi::ArrayExtent::Literal(extent),
        ..
    } = shape
    else {
        return None;
    };
    crate::runtime_index_selects(selector?.integer_value()?.1, *extent)
}

// Effects cross machine boundaries only in terms of stable scalar
// inputs. A read of local storage or a renewed block argument cannot
// accompany the descriptor into the caller.
pub fn entry_selector(
    term: semantic_vocabulary::ScalarTerm,
    is_parameter: impl Fn(semantic_vocabulary::ValueId) -> bool,
) -> Option<semantic_vocabulary::ScalarTerm> {
    use semantic_vocabulary::ScalarTerm;
    let mut pending = vec![&term];
    while let Some(value) = pending.pop() {
        match value {
            ScalarTerm::Value { id, .. } if is_parameter(*id) => (),
            ScalarTerm::Value { .. }
            | ScalarTerm::Application { .. }
            | ScalarTerm::StructuralRead { .. }
            | ScalarTerm::BooleanField { .. }
            | ScalarTerm::IntegerField { .. }
            | ScalarTerm::IeeeFloatField { .. }
            | ScalarTerm::ViewExtent { .. } => return None,
            _ => pending.extend(value.operands()),
        }
    }
    Some(term)
}

pub fn descriptor_scalar_arguments(
    formals: impl ExactSizeIterator<Item = (ValueId, semantic_vocabulary::ScalarType)>,
    actuals: &[ValueId],
    expression: impl Fn(ValueId) -> Option<semantic_vocabulary::ScalarTerm>,
) -> Vec<(ValueId, semantic_vocabulary::ScalarTerm)> {
    if formals.len() != actuals.len() {
        return Vec::new();
    }
    let mut bindings = formals
        .zip(actuals)
        .filter_map(|((formal, scalar_type), actual)| {
            let term = expression(*actual)?;
            (term.scalar_type() == scalar_type).then_some((formal, term))
        })
        .collect::<Vec<_>>();
    bindings.sort_unstable_by_key(|(formal, _)| *formal);
    if bindings.windows(2).any(|pair| pair[0].0 == pair[1].0) {
        return Vec::new();
    }
    bindings
}

pub struct DescriptorStoreFlow<'a> {
    pub position: crate::descriptor_lifetimes::DescriptorPosition,
    pub transfers: &'a mut super::FlatIdSlices<
        crate::descriptor_lifetimes::DescriptorPosition,
        DescriptorContentsTransfer,
    >,
    pub unresolved: &'a mut super::FlatIdSet<crate::descriptor_lifetimes::DescriptorPosition>,
}

pub fn descriptor_leaf_store(
    DescriptorStoreFlow {
        position,
        transfers,
        unresolved,
    }: DescriptorStoreFlow<'_>,
    step: &mut crate::descriptor_lifetimes::DescriptorFlowStep,
    types: &[StructuralTypeDeclaration],
    slot_kind: DescriptorSlotKind,
    destination: DescriptorContentsOperand<'_>,
    source: PlaceId,
    select: impl Fn(semantic_vocabulary::ValueId) -> Option<semantic_vocabulary::ScalarTerm>,
) -> Option<()> {
    let from = DescriptorLocation::whole(source);
    let query = descriptor_contents_query_with(
        types,
        destination.root,
        destination.root_type,
        destination.path,
        destination.field,
        select,
    );
    let location = query
        .as_ref()
        .and_then(DescriptorContentsQuery::exact_location)
        .or_else(|| {
            descriptor_location(
                types,
                destination.root,
                destination.root_type,
                destination.path,
                destination.field,
            )
        });
    if let Some(location) = location {
        step.definitions.push(location.clone());
        step.derivations.push((from.clone(), location));
    } else {
        step.may_escape = true;
        if let Some(query) = query.filter(|query| {
            query.retains_selector()
                && query
                    .inline_layout(types, destination.root_type)
                    .is_some_and(InlineLayout::is_inline)
        }) {
            transfers.push(
                position,
                DescriptorContentsTransfer {
                    source: DescriptorContentsQuery::from_location(&from),
                    destination: query,
                    removes_source: false,
                },
            );
        } else {
            unresolved.insert(position);
            step.definitions.extend(slot_kind.overwritten_slots(
                types,
                destination.root,
                destination.root_type,
                destination.path,
                destination.field,
                &[],
            )?);
        }
    }
    step.replace_value_inputs([from]);
    Some(())
}

pub fn descriptor_leaf_store_indexed(
    DescriptorStoreFlow {
        position,
        transfers,
        unresolved,
    }: DescriptorStoreFlow<'_>,
    step: &mut crate::descriptor_lifetimes::DescriptorFlowStep,
    types: &crate::descriptor_lifetimes::locations::StructuralTypeIndex<'_>,
    slot_kind: DescriptorSlotKind,
    destination: DescriptorContentsOperand<'_>,
    source: PlaceId,
    select: impl Fn(semantic_vocabulary::ValueId) -> Option<semantic_vocabulary::ScalarTerm>,
) -> Option<()> {
    let from = DescriptorLocation::whole(source);
    let query = descriptor_contents_query_with_indexed(
        types,
        destination.root,
        destination.root_type,
        destination.path,
        destination.field,
        select,
    );
    let location = query
        .as_ref()
        .and_then(DescriptorContentsQuery::exact_location)
        .or_else(|| {
            types.descriptor_location(
                destination.root,
                destination.root_type,
                destination.path,
                destination.field,
            )
        });
    if let Some(location) = location {
        step.definitions.push(location.clone());
        step.derivations.push((from.clone(), location));
    } else {
        step.may_escape = true;
        if let Some(query) = query.filter(|query| {
            query.retains_selector()
                && query
                    .inline_layout_indexed(types, destination.root_type)
                    .is_some_and(InlineLayout::is_inline)
        }) {
            transfers.push(
                position,
                DescriptorContentsTransfer {
                    source: DescriptorContentsQuery::from_location(&from),
                    destination: query,
                    removes_source: false,
                },
            );
        } else {
            unresolved.insert(position);
            step.definitions.extend(slot_kind.overwritten_slots_indexed(
                types,
                destination.root,
                destination.root_type,
                destination.path,
                destination.field,
                &[],
            )?);
        }
    }
    step.replace_value_inputs([from]);
    Some(())
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum DescriptorPayloadTarget {
    Storage {
        location: DescriptorLocation,
        /// An immutable constructor keeps the value captured at its
        /// completed cut. This is not permission to write its current
        /// descriptor or to borrow a caller-selected result source.
        completed: Option<(MachineId, DescriptorPosition)>,
    },
    Incoming(DescriptorContentsQuery),
}

impl DescriptorPayloadTarget {
    pub fn current(location: DescriptorLocation) -> Self {
        Self::Storage {
            location,
            completed: None,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PayloadMembershipContract {
    pub scalar_observations: Vec<super::PayloadScalarObservation>, // Observed scalar fields on the payload value, relative to `carrier`.
    pub scalar_requirements: Vec<semantic_vocabulary::Proposition>, // Scalar propositions required to hold for the payload.
    pub carrier: StructuralTypeId, // Structural type that owns the qualifications below.
    pub qualifications: Vec<semantic_vocabulary::StructuralDomainId>, // Sorted, deduplicated whole-value domain memberships.
    pub projected_qualifications: Vec<StructuralPathQualification>, // Sorted, deduplicated sub-path domain memberships.
}

impl PayloadMembershipContract {
    /// A move transports the selected place's declared qualifications. Predicate
    /// facts available while checking a transfer do not add displayed domains.
    pub fn move_preserves_qualifications(
        &self,
        path: &[terminal_psi::StructuralPathSegment],
        result: &terminal_psi::StructuralOperationResult,
    ) -> bool {
        let (whole, projected) = StructuralPathQualification::select(
            &self.qualifications,
            &self.projected_qualifications,
            path,
        );
        whole
            .iter()
            .all(|domain| result.qualifications.contains(domain))
            && projected
                .iter()
                .all(|row| result.projected_qualifications.contains(row))
    }

    pub fn presented(
        self,
        types: &[StructuralTypeDeclaration],
        domains: &[terminal_psi::StructuralDomainDeclaration],
        destination: StructuralTypeId,
    ) -> Option<Self> {
        let type_index = crate::descriptors::descriptor_lifetimes::StructuralTypeIndex::new(types);
        self.presented_indexed(&type_index, domains, destination)
    }

    pub(crate) fn presented_indexed(
        mut self,
        types: &crate::descriptors::descriptor_lifetimes::StructuralTypeIndex<'_>,
        domains: &[terminal_psi::StructuralDomainDeclaration],
        destination: StructuralTypeId,
    ) -> Option<Self> {
        if self.carrier == destination {
            return Some(self);
        }
        if crate::borrowed_referent_presentation(types, self.carrier, destination)
            != Some(crate::BorrowedReferentPresentation::Unchanged)
        {
            return None;
        }
        crate::present_structural_memberships(
            types,
            domains.iter(),
            destination,
            &mut self.qualifications,
            &mut self.projected_qualifications,
        )
        .ok()?;
        self.carrier = destination;
        Some(self)
    }
}

pub(crate) fn select_payload_memberships(
    types: &[StructuralTypeDeclaration],
    domains: &[terminal_psi::StructuralDomainDeclaration],
    contract: &PayloadMembershipContract,
    address: &[crate::descriptors::descriptor_lifetimes::DescriptorPathSegment],
) -> Option<PayloadMembershipContract> {
    let type_index = crate::descriptors::descriptor_lifetimes::StructuralTypeIndex::new(types);
    let closable_domains = super::payload_predicates::closable_domains_index(domains);
    select_payload_memberships_indexed(&type_index, domains, &closable_domains, contract, address)
}

pub(crate) fn select_payload_memberships_indexed(
    types: &crate::descriptors::descriptor_lifetimes::StructuralTypeIndex<'_>,
    domains: &[terminal_psi::StructuralDomainDeclaration],
    closable_domains: &[(StructuralTypeId, usize)],
    contract: &PayloadMembershipContract,
    address: &[crate::descriptors::descriptor_lifetimes::DescriptorPathSegment],
) -> Option<PayloadMembershipContract> {
    select_payload_memberships_with_domain_index(
        types,
        domains,
        None,
        closable_domains,
        contract,
        address,
        true,
    )
}

pub(crate) fn select_payload_memberships_with_domain_index(
    types: &crate::descriptors::descriptor_lifetimes::StructuralTypeIndex<'_>,
    domains: &[terminal_psi::StructuralDomainDeclaration],
    domain_index: Option<&crate::module_analyses::StructuralDomainIndex<'_>>,
    closable_domains: &[(StructuralTypeId, usize)],
    contract: &PayloadMembershipContract,
    address: &[crate::descriptors::descriptor_lifetimes::DescriptorPathSegment],
    close_predicates: bool,
) -> Option<PayloadMembershipContract> {
    let path = types.descriptor_path(contract.carrier, address)?;
    let carrier = crate::qualification_path_carrier(types, contract.carrier, &path)?;
    let (mut qualifications, projected_qualifications) = StructuralPathQualification::select(
        &contract.qualifications,
        &contract.projected_qualifications,
        &path,
    );
    if let Some(predicates) =
        crate::shared_byte_field_copy_predicates(types, contract.carrier, &path)
    {
        match domain_index {
            Some(index) => index.byte_domains_matching(carrier, predicates, &mut qualifications),
            None => qualifications.extend(byte_predicate_memberships(domains, carrier, predicates)),
        }
        if qualifications.len() > 1 && !qualifications.windows(2).all(|pair| pair[0] < pair[1]) {
            if !qualifications.is_sorted() {
                qualifications.sort_unstable();
            }
            qualifications.dedup();
        }
    }
    let mut selected = PayloadMembershipContract {
        scalar_requirements: contract.scalar_requirements.clone(),
        scalar_observations: contract
            .scalar_observations
            .iter()
            .filter_map(|observation| {
                Some(super::PayloadScalarObservation {
                    path: observation.path.strip_prefix(address)?.to_vec(),
                    value: observation.value.clone(),
                    entry: observation.entry.clone(),
                })
            })
            .collect(),
        carrier,
        qualifications,
        projected_qualifications,
    };
    if close_predicates && !closable_domains.is_empty() {
        super::payload_predicates::close_with_shared_requirements_with_domain_index::<
            semantic_vocabulary::Proposition,
        >(
            types,
            domains,
            domain_index,
            closable_domains,
            &mut selected,
            &[],
            None,
        );
    }
    Some(selected)
}

pub(crate) fn payload_memberships(
    types: &[StructuralTypeDeclaration],
    domains: &[terminal_psi::StructuralDomainDeclaration],
    targets: impl IntoIterator<Item = DescriptorPayloadTarget>,
    source: impl FnMut(PlaceId) -> Option<PayloadMembershipContract>,
) -> Option<PayloadMembershipContract> {
    let type_index = crate::descriptors::descriptor_lifetimes::StructuralTypeIndex::new(types);
    let closable_domains = super::payload_predicates::closable_domains_index(domains);
    payload_memberships_indexed(&type_index, domains, &closable_domains, targets, source)
}

pub(crate) fn payload_memberships_indexed(
    type_index: &crate::descriptors::descriptor_lifetimes::StructuralTypeIndex<'_>,
    domains: &[terminal_psi::StructuralDomainDeclaration],
    closable_domains: &[(StructuralTypeId, usize)],
    targets: impl IntoIterator<Item = DescriptorPayloadTarget>,
    source: impl FnMut(PlaceId) -> Option<PayloadMembershipContract>,
) -> Option<PayloadMembershipContract> {
    payload_memberships_with_domain_index(
        type_index,
        domains,
        None,
        closable_domains,
        targets,
        source,
    )
}

pub(crate) fn payload_memberships_with_domain_index(
    type_index: &crate::descriptors::descriptor_lifetimes::StructuralTypeIndex<'_>,
    domains: &[terminal_psi::StructuralDomainDeclaration],
    domain_index: Option<&crate::module_analyses::StructuralDomainIndex<'_>>,
    closable_domains: &[(StructuralTypeId, usize)],
    targets: impl IntoIterator<Item = DescriptorPayloadTarget>,
    mut source: impl FnMut(PlaceId) -> Option<PayloadMembershipContract>,
) -> Option<PayloadMembershipContract> {
    let types = type_index.types();
    let mut common: Option<PayloadMembershipContract> = None;
    for target in targets {
        let mut selected = match target {
            DescriptorPayloadTarget::Storage {
                location,
                completed: None,
            } => select_payload_memberships_with_domain_index(
                type_index,
                domains,
                domain_index,
                closable_domains,
                &source(location.root)?,
                &location.path,
                // Closed once below inside `close_predicate_memberships_with_domain_index`.
                false,
            )?,
            DescriptorPayloadTarget::Storage {
                completed: Some(_), ..
            } => return None,
            DescriptorPayloadTarget::Incoming(query) => {
                let contract = source(query.root)?;
                query.validate_indexed(type_index, contract.carrier)?;
                incoming_memberships::select(types, domains, contract, &query.steps)?
            }
        };
        let carrier = selected.carrier;
        close_predicate_memberships_with_domain_index(
            type_index,
            domains,
            domain_index,
            closable_domains,
            &mut selected,
        );
        if let Some(common) = &mut common {
            if common.carrier != carrier {
                return None;
            }
            common
                .scalar_requirements
                .retain(|premise| selected.scalar_requirements.contains(premise));
            super::PayloadScalarObservation::intersect(
                &mut common.scalar_observations,
                &selected.scalar_observations,
            );
            common
                .qualifications
                .retain(|domain| selected.qualifications.contains(domain));
            common
                .projected_qualifications
                .retain(|row| selected.projected_qualifications.contains(row));
        } else {
            common = Some(selected);
        }
    }
    common
}

pub(crate) fn contents_membership_path(
    index: &crate::descriptors::descriptor_lifetimes::StructuralTypeIndex<'_>,
    mut carrier: StructuralTypeId,
    steps: &[DescriptorContentsStep],
) -> Option<Vec<StructuralPathSegment>> {
    let mut path = Vec::new();
    let mut address = Vec::new();
    for step in steps {
        match step {
            DescriptorContentsStep::Address(segment) => address.push(*segment),
            DescriptorContentsStep::Element { element, .. } => {
                let prefix = index.descriptor_path(carrier, &address)?;
                path.extend(prefix.iter().cloned());
                carrier = crate::qualification_path_carrier(index, carrier, &prefix)?;
                match index.find(carrier)?.shape {
                    StructuralTypeShape::FixedArray {
                        element: actual, ..
                    }
                    | StructuralTypeShape::ElementView {
                        element: actual, ..
                    } if actual == *element => {}
                    _ => return None,
                }
                path.push(StructuralPathSegment::AllElements);
                carrier = *element;
                address.clear();
            }
        }
    }
    path.extend(index.descriptor_path(carrier, &address)?);
    Some(path)
}

fn close_predicate_memberships(
    types: &[StructuralTypeDeclaration],
    domains: &[terminal_psi::StructuralDomainDeclaration],
    contract: &mut PayloadMembershipContract,
) {
    let type_index = crate::descriptors::descriptor_lifetimes::StructuralTypeIndex::new(types);
    let closable_domains = super::payload_predicates::closable_domains_index(domains);
    close_predicate_memberships_with_domain_index(
        &type_index,
        domains,
        None,
        &closable_domains,
        contract,
    );
}

fn close_predicate_memberships_with_domain_index(
    type_index: &crate::descriptors::descriptor_lifetimes::StructuralTypeIndex<'_>,
    domains: &[terminal_psi::StructuralDomainDeclaration],
    domain_index: Option<&crate::module_analyses::StructuralDomainIndex<'_>>,
    closable_domains: &[(StructuralTypeId, usize)],
    contract: &mut PayloadMembershipContract,
) {
    super::payload_predicates::close_with_shared_requirements_with_domain_index::<
        semantic_vocabulary::Proposition,
    >(
        type_index,
        domains,
        domain_index,
        closable_domains,
        contract,
        &[],
        None,
    );
    admit_declared_scalar_refinement_with_domain_index(
        type_index,
        domains,
        domain_index,
        closable_domains,
        contract,
    );
    let implied = implied_predicate_memberships_with_domain_index(
        type_index,
        domains,
        domain_index,
        contract.carrier,
        &contract.qualifications,
    );
    if !implied.is_empty() {
        contract.qualifications.extend(implied);
    }
    if contract.qualifications.len() > 1
        && contract
            .qualifications
            .windows(2)
            .any(|pair| pair[0] >= pair[1])
    {
        if !contract.qualifications.is_sorted() {
            contract.qualifications.sort_unstable();
        }
        contract.qualifications.dedup();
    }
    if contract.projected_qualifications.is_empty() {
        return;
    }
    let mut paths: Vec<_> = contract
        .projected_qualifications
        .iter()
        .map(|row| row.path.clone())
        .collect();
    if paths.len() > 1 && paths.windows(2).any(|pair| pair[0] >= pair[1]) {
        if !paths.is_sorted() {
            paths.sort_unstable();
        }
        paths.dedup();
    }
    let mut added_projected = false;
    for path in paths {
        let Some(carrier) = crate::qualification_path_carrier(type_index, contract.carrier, &path)
        else {
            continue;
        };
        let whole: Vec<_> = contract
            .projected_qualifications
            .iter()
            .filter(|row| row.path == path)
            .map(|row| row.domain)
            .collect();
        for domain in implied_predicate_memberships_with_domain_index(
            type_index,
            domains,
            domain_index,
            carrier,
            &whole,
        ) {
            contract
                .projected_qualifications
                .push(StructuralPathQualification {
                    path: path.clone(),
                    domain,
                });
            added_projected = true;
        }
    }
    if added_projected
        || (contract.projected_qualifications.len() > 1
            && contract
                .projected_qualifications
                .windows(2)
                .any(|pair| pair[0] >= pair[1]))
    {
        if !contract.projected_qualifications.is_sorted() {
            contract.projected_qualifications.sort_unstable();
        }
        contract.projected_qualifications.dedup();
    }
}

fn admit_declared_scalar_refinement_with_domain_index(
    type_index: &crate::descriptors::descriptor_lifetimes::StructuralTypeIndex<'_>,
    domains: &[terminal_psi::StructuralDomainDeclaration],
    domain_index: Option<&crate::module_analyses::StructuralDomainIndex<'_>>,
    closable_domains: &[(StructuralTypeId, usize)],
    contract: &mut PayloadMembershipContract,
) {
    if closable_domains.is_empty() {
        return;
    }
    let Some(refinement) =
        type_index
            .find(contract.carrier)
            .and_then(|row| match &row.scalar_restriction {
                Some(terminal_psi::StructuralFieldType::RefinedScalar(refinement)) => {
                    Some(refinement)
                }
                _ => None,
            })
    else {
        return;
    };
    let start = closable_domains.partition_point(|&(carrier, _)| carrier < contract.carrier);
    for &(carrier, domain_slot) in &closable_domains[start..] {
        if carrier != contract.carrier {
            break;
        }
        let domain = &domains[domain_slot];
        if contract.qualifications.contains(&domain.id) {
            continue;
        }
        let Some(predicate) = super::payload_predicates::introduction_predicate_with_domain_index(
            type_index,
            domains,
            domain_index,
            domain,
            &contract.qualifications,
        ) else {
            continue;
        };
        let mut proposition = predicate.proposition.clone();
        rewrite_subject_as_refinement_value(
            &mut proposition,
            predicate.subject,
            refinement.carrier(),
        );
        normalize_boolean_comparison(&mut proposition);
        if proposition.same_commutative_predicate(refinement.predicate()) {
            contract.qualifications.push(domain.id);
        }
    }
}

fn rewrite_subject_as_refinement_value(
    proposition: &mut semantic_vocabulary::Proposition,
    subject: semantic_vocabulary::PlaceId,
    carrier: ScalarType,
) {
    fn rewrite_term(
        term: &mut semantic_vocabulary::ScalarTerm,
        subject: semantic_vocabulary::PlaceId,
        carrier: ScalarType,
    ) {
        use semantic_vocabulary::ScalarTerm;
        let replacement = match term {
            ScalarTerm::IntegerField {
                version: semantic_vocabulary::ContentPlaceVersion::Current,
                root,
                path,
                scalar_type,
            } if *root == subject
                && path.is_empty()
                && ScalarType::Integer(*scalar_type) == carrier =>
            {
                Some(ScalarTerm::value(ScalarRefinement::SUBJECT, carrier))
            }
            ScalarTerm::BooleanField {
                version: semantic_vocabulary::ContentPlaceVersion::Current,
                root,
                path,
                width,
            } if *root == subject
                && path.is_empty()
                && carrier == ScalarType::BooleanBits(*width) =>
            {
                Some(ScalarTerm::value(ScalarRefinement::SUBJECT, carrier))
            }
            ScalarTerm::IeeeFloatField {
                version: semantic_vocabulary::ContentPlaceVersion::Current,
                root,
                path,
                format,
            } if *root == subject
                && path.is_empty()
                && carrier == ScalarType::IeeeFloat(*format) =>
            {
                Some(ScalarTerm::value(ScalarRefinement::SUBJECT, carrier))
            }
            ScalarTerm::StructuralRead {
                version: semantic_vocabulary::ContentPlaceVersion::Current,
                root,
                path,
                scalar_type,
            } if *root == subject && path.is_empty() && *scalar_type == carrier => {
                Some(ScalarTerm::value(ScalarRefinement::SUBJECT, carrier))
            }
            _ => None,
        };
        if let Some(replacement) = replacement {
            *term = replacement;
            return;
        }
        term.visit_operands_mut(|operand| {
            rewrite_term(operand, subject, carrier);
        });
    }
    fn rewrite_math(
        term: &mut semantic_vocabulary::IntegerMathTerm,
        subject: semantic_vocabulary::PlaceId,
        carrier: ScalarType,
    ) {
        if let semantic_vocabulary::IntegerMathTerm::Embed(inner) = term {
            rewrite_term(inner, subject, carrier);
        }
        term.visit_operands_mut(|operand| {
            rewrite_math(operand, subject, carrier);
        });
    }
    fn rewrite_proposition(
        proposition: &mut semantic_vocabulary::Proposition,
        subject: semantic_vocabulary::PlaceId,
        carrier: ScalarType,
    ) {
        use semantic_vocabulary::Proposition;
        match proposition {
            semantic_vocabulary::scalar_comparison_operands!(left, right) => {
                rewrite_term(left, subject, carrier);
                rewrite_term(right, subject, carrier);
            }
            semantic_vocabulary::integer_math_comparison_operands!(left, right) => {
                rewrite_math(left, subject, carrier);
                rewrite_math(right, subject, carrier);
            }
            Proposition::Conjunction(children) | Proposition::Disjunction(children) => {
                for child in children {
                    rewrite_proposition(child, subject, carrier);
                }
            }
            Proposition::Implication {
                premise,
                conclusion,
            } => {
                rewrite_proposition(premise, subject, carrier);
                rewrite_proposition(conclusion, subject, carrier);
            }
            semantic_vocabulary::Proposition::Truth
            | semantic_vocabulary::Proposition::Falsehood
            | semantic_vocabulary::Proposition::Atom(_)
            | semantic_vocabulary::Proposition::CpuSupports(_)
            | semantic_vocabulary::Proposition::IeeeFloatComparison { .. }
            | semantic_vocabulary::Proposition::StructuralCaseMembership { .. }
            | semantic_vocabulary::Proposition::ContentConservation(_)
            | semantic_vocabulary::Proposition::FloatIntegerConversion(_)
            | semantic_vocabulary::Proposition::IeeeFloatIntegerExact { .. }
            | semantic_vocabulary::Proposition::IntegerIeeeFloatExact { .. }
            | semantic_vocabulary::Proposition::DeclarationIdentity(_)
            | semantic_vocabulary::Proposition::IsMere(_)
            | semantic_vocabulary::Proposition::Squash(_)
            | semantic_vocabulary::Proposition::Boxed(_)
            | semantic_vocabulary::Proposition::Universal { .. }
            | semantic_vocabulary::Proposition::PortWritten { .. }
            | semantic_vocabulary::Proposition::ModelSpecificWritten { .. } => {}
        }
    }
    rewrite_proposition(proposition, subject, carrier);
}

fn normalize_boolean_comparison(proposition: &mut semantic_vocabulary::Proposition) {
    use semantic_vocabulary::{Proposition, ScalarTerm};
    match proposition {
        Proposition::Equal(left, right) => {
            let comparison = match (&*left, &*right) {
                (ScalarTerm::Boolean(true), comparison)
                | (comparison, ScalarTerm::Boolean(true)) => comparison.clone(),
                _ => return,
            };
            let Some(normalized) = (match &comparison {
                ScalarTerm::IntegerEqual { left, right, .. } => Some(Proposition::Equal(
                    left.as_ref().clone(),
                    right.as_ref().clone(),
                )),
                ScalarTerm::IntegerLessThan { left, right, .. } => Some(Proposition::LessThan(
                    left.as_ref().clone(),
                    right.as_ref().clone(),
                )),
                ScalarTerm::IntegerLessOrEqual { left, right, .. } => Some(
                    Proposition::LessOrEqual(left.as_ref().clone(), right.as_ref().clone()),
                ),
                _ => None,
            }) else {
                return;
            };
            *proposition = normalized;
        }
        Proposition::Conjunction(children) | Proposition::Disjunction(children) => {
            for child in children {
                normalize_boolean_comparison(child);
            }
        }
        Proposition::Implication {
            premise,
            conclusion,
        } => {
            normalize_boolean_comparison(premise);
            normalize_boolean_comparison(conclusion);
        }
        Proposition::Truth
        | Proposition::Falsehood
        | Proposition::Atom(_)
        | Proposition::CpuSupports(_)
        | Proposition::LessThan(..)
        | Proposition::LessOrEqual(..)
        | Proposition::IntegerMathEqual(..)
        | Proposition::IntegerMathLessThan(..)
        | Proposition::IntegerMathLessOrEqual(..)
        | Proposition::IeeeFloatComparison { .. }
        | Proposition::ScalarIeeeFloatComparison { .. }
        | Proposition::StructuralCaseMembership { .. }
        | Proposition::ContentConservation(_)
        | Proposition::FloatIntegerConversion(_)
        | Proposition::IeeeFloatIntegerExact { .. }
        | Proposition::IntegerIeeeFloatExact { .. }
        | Proposition::DeclarationIdentity(_)
        | Proposition::IsMere(_)
        | Proposition::Squash(_)
        | Proposition::Boxed(_)
        | Proposition::Universal { .. }
        | Proposition::PortWritten { .. }
        | Proposition::ModelSpecificWritten { .. } => {}
    }
}

fn implied_predicate_memberships_with_domain_index(
    type_index: &crate::descriptors::descriptor_lifetimes::StructuralTypeIndex<'_>,
    domains: &[terminal_psi::StructuralDomainDeclaration],
    domain_index: Option<&crate::module_analyses::StructuralDomainIndex<'_>>,
    carrier: StructuralTypeId,
    qualifications: &[semantic_vocabulary::StructuralDomainId],
) -> Vec<semantic_vocabulary::StructuralDomainId> {
    let mut implied = Vec::new();
    let mut missing_scratch = Vec::new();
    if let Some(index) = domain_index {
        for &(_, slot_u32) in index.for_carrier(carrier) {
            let domain = &domains[slot_u32 as usize];
            let missing_empty = index
                .missing_membership_requirements_indexed(
                    domain,
                    qualifications,
                    &mut missing_scratch,
                )
                .is_some()
                && missing_scratch.is_empty();
            let truth_intro = missing_empty
                || super::payload_predicates::introduction_predicate_with_domain_index(
                    type_index,
                    domains,
                    Some(index),
                    domain,
                    qualifications,
                )
                .is_some_and(|predicate| {
                    predicate.proposition == semantic_vocabulary::Proposition::Truth
                });
            if truth_intro {
                implied.push(domain.id);
            }
        }
    } else {
        for domain in domains {
            if domain.carrier == carrier
                && (domain
                    .missing_membership_requirements(domains, qualifications)
                    .is_some_and(|missing| missing.is_empty())
                    || super::payload_predicates::introduction_predicate_indexed(
                        type_index,
                        domains,
                        domain,
                        qualifications,
                    )
                    .is_some_and(|predicate| {
                        predicate.proposition == semantic_vocabulary::Proposition::Truth
                    }))
            {
                implied.push(domain.id);
            }
        }
    }
    if !crate::byte_predicate_carrier(type_index, carrier) {
        return implied;
    }
    let mut supplied = terminal_psi::ByteSequencePredicateSet::EMPTY;
    match domain_index {
        Some(index) => {
            for &domain in qualifications {
                if let Some(predicate) = index.primitive_byte_predicate(carrier, domain) {
                    supplied.insert(predicate);
                }
            }
            index.byte_domains_matching(carrier, supplied, &mut implied);
        }
        None => {
            for domain in qualifications {
                if let Some(predicates) =
                    crate::byte_qualification_predicates_in(domains.iter(), carrier, &[*domain])
                {
                    for predicate in predicates.predicates() {
                        supplied.insert(predicate);
                    }
                }
            }
            implied.extend(byte_predicate_memberships(domains, carrier, supplied));
        }
    }
    if implied.len() > 1 && implied.windows(2).any(|pair| pair[0] >= pair[1]) {
        if !implied.is_sorted() {
            implied.sort_unstable();
        }
        implied.dedup();
    }
    implied
}

fn byte_predicate_memberships(
    domains: &[terminal_psi::StructuralDomainDeclaration],
    carrier: StructuralTypeId,
    supplied: terminal_psi::ByteSequencePredicateSet,
) -> Vec<semantic_vocabulary::StructuralDomainId> {
    domains
        .iter()
        .filter(|domain| {
            crate::byte_qualification_predicates_in(domains.iter(), carrier, &[domain.id])
                .is_some_and(|required| supplied.implies(required))
        })
        .map(|domain| domain.id)
        .collect()
}

pub fn terminal_payload_contract(
    machine: &TerminalMachine,
    place: PlaceId,
) -> Option<PayloadMembershipContract> {
    if let Some(parameter) = crate::arrival_parameter(machine, place) {
        return Some(PayloadMembershipContract {
            scalar_observations: Vec::new(),
            scalar_requirements: Vec::new(),
            carrier: parameter.structural_type,
            qualifications: parameter.qualifications.to_vec(),
            projected_qualifications: parameter.projected_qualifications.to_vec(),
        });
    }
    if let Some(declaration) = machine.structural_place(place)
        && let semantic_vocabulary::StructuralPlaceKind::OperationResult { producer, .. } =
            declaration.kind
        && let Some(operation) = machine.operation(producer)
        && let Some(result) = operation.result.structural()
        && result.place == place
    {
        return Some(PayloadMembershipContract {
            scalar_observations: Vec::new(),
            scalar_requirements: Vec::new(),
            carrier: result.structural_type,
            qualifications: result.qualifications.to_vec(),
            projected_qualifications: result.projected_qualifications.to_vec(),
        });
    }
    for operation in machine.operations() {
        if let Some(result) = operation.result.structural()
            && result.place == place
        {
            return Some(PayloadMembershipContract {
                scalar_observations: Vec::new(),
                scalar_requirements: Vec::new(),
                carrier: result.structural_type,
                qualifications: result.qualifications.to_vec(),
                projected_qualifications: result.projected_qualifications.to_vec(),
            });
        }
        if let OperationKind::EstablishByteSequenceLiteral {
            destination,
            qualifications,
            ..
        } = &operation.kind
            && *destination == place
        {
            return Some(PayloadMembershipContract {
                scalar_observations: Vec::new(),
                scalar_requirements: Vec::new(),
                carrier: machine
                    .structural_place(place)?
                    .kind
                    .produced_structural_type()?,
                qualifications: qualifications.clone(),
                projected_qualifications: Vec::new(),
            });
        }
    }
    None
}

/// Fast path of [`terminal_payload_contract`] for machines whose
/// `structural_places`, `blocks`, and cross-block `operations` are strictly
/// sorted by identity and whose parameter places are verified unique.
pub fn terminal_payload_contract_canonical(
    machine: &TerminalMachine,
    place: PlaceId,
) -> Option<PayloadMembershipContract> {
    if let Some(parameter) = crate::arrival_parameter_canonical(machine, place) {
        return Some(PayloadMembershipContract {
            scalar_observations: Vec::new(),
            scalar_requirements: Vec::new(),
            carrier: parameter.structural_type,
            qualifications: parameter.qualifications.to_vec(),
            projected_qualifications: parameter.projected_qualifications.to_vec(),
        });
    }
    let declaration = machine.structural_place(place)?;
    match declaration.kind {
        semantic_vocabulary::StructuralPlaceKind::OperationResult { producer, .. } => {
            let result = machine.operation(producer)?.result.structural()?;
            (result.place == place).then(|| PayloadMembershipContract {
                scalar_observations: Vec::new(),
                scalar_requirements: Vec::new(),
                carrier: result.structural_type,
                qualifications: result.qualifications.to_vec(),
                projected_qualifications: result.projected_qualifications.to_vec(),
            })
        }
        semantic_vocabulary::StructuralPlaceKind::ByteSequenceLiteral {
            structural_type, ..
        } => {
            for operation in machine.operations() {
                if let OperationKind::EstablishByteSequenceLiteral {
                    destination,
                    qualifications,
                    ..
                } = &operation.kind
                    && *destination == place
                {
                    return Some(PayloadMembershipContract {
                        scalar_observations: Vec::new(),
                        scalar_requirements: Vec::new(),
                        carrier: structural_type,
                        qualifications: qualifications.clone(),
                        projected_qualifications: Vec::new(),
                    });
                }
            }
            None
        }
        semantic_vocabulary::StructuralPlaceKind::Parameter { .. }
        | semantic_vocabulary::StructuralPlaceKind::BlockParameter { .. }
        | semantic_vocabulary::StructuralPlaceKind::Result
        | semantic_vocabulary::StructuralPlaceKind::ProviderAttachment { .. }
        | semantic_vocabulary::StructuralPlaceKind::TrivialAffineLocal { .. } => None,
    }
}

#[derive(Clone, Debug)]
pub enum ElementPayloadMemberships {
    Empty,
    Present(PayloadMembershipContract),
}

pub fn element_payload_memberships(
    types: &[StructuralTypeDeclaration],
    domains: &[terminal_psi::StructuralDomainDeclaration],
    machine: &TerminalMachine,
    analysis: &mut DescriptorAnalysis<'_>,
    position: DescriptorPosition,
    source: &StructuralArgument,
    element: StructuralTypeId,
) -> Option<ElementPayloadMemberships> {
    element_payload_memberships_in(
        types,
        domains,
        machine.id,
        analysis,
        position,
        source,
        element,
        |place| terminal_payload_contract(machine, place),
    )
}

pub(crate) fn element_payload_memberships_in(
    types: &[StructuralTypeDeclaration],
    domains: &[terminal_psi::StructuralDomainDeclaration],
    machine: MachineId,
    analysis: &mut DescriptorAnalysis<'_>,
    position: DescriptorPosition,
    source: &StructuralArgument,
    element: StructuralTypeId,
    mut source_contract: impl FnMut(PlaceId) -> Option<PayloadMembershipContract>,
) -> Option<ElementPayloadMemberships> {
    let root = source_contract(source.place)?;
    let mut query =
        descriptor_contents_query(types, source.place, root.carrier, &source.path, None)?;
    query
        .steps
        .push(DescriptorContentsStep::any_element(element));
    query.validate(types, root.carrier)?;
    let targets = analysis.payload_targets(machine, position, &query)?;
    if targets.is_empty() {
        return Some(ElementPayloadMemberships::Empty);
    }
    let contract = payload_memberships(types, domains, targets, source_contract)?;
    (contract.carrier == element).then_some(ElementPayloadMemberships::Present(contract))
}

#[cfg(test)]
#[test]
fn inline_layout_treats_target_sum_direct_fields_as_inline_storage() {
    use semantic_vocabulary::{IntegerSign, IntegerType, StructuralFieldId};
    use terminal_psi::{
        BindingRelevance, LayoutApplicationId, StructuralFieldDeclaration, StructuralFieldType,
        StructuralMultiplicity, StructuralSumStorage, TerminalIdentityIndex,
    };

    let field_id = StructuralFieldId::new(1).unwrap();
    let field_identity = TerminalIdentityIndex(10);
    let scalar_id = StructuralTypeId::new(1).unwrap();
    let target_sum_id = StructuralTypeId::new(2).unwrap();
    let decl = |id, shape| StructuralTypeDeclaration {
        declaration_identity: Default::default(),
        id,
        identity: TerminalIdentityIndex(id.get() as u32),
        quotient_carrier: None,
        owns_linear_claim: false,
        multiplicity: StructuralMultiplicity::Unrestricted,
        no_code_affine_cleanup: true,
        descriptor_cleanup: false,
        has_erased_lifetimes: false,
        nominal_cleanup: None,
        shape,
        scalar_restriction: None,
        requires: Vec::new(),
    };
    let types = [
        decl(
            scalar_id,
            StructuralTypeShape::PrimitiveScalar(ScalarType::Integer(
                IntegerType::new(IntegerSign::Unsigned, 8).unwrap(),
            )),
        ),
        decl(
            target_sum_id,
            StructuralTypeShape::TargetSum {
                storage: StructuralSumStorage::Target(LayoutApplicationId(1)),
                fields: vec![StructuralFieldDeclaration {
                    declaration_identity: Default::default(),
                    inline_carrier: None,
                    id: field_id,
                    identity: field_identity,
                    relevance: BindingRelevance::Relevant,
                    field_type: StructuralFieldType::Structural(scalar_id),
                    storage: None,
                }],
                cases: Vec::new(),
            },
        ),
    ];
    let index = crate::descriptors::descriptor_lifetimes::StructuralTypeIndex::new(&types);
    let query = DescriptorContentsQuery {
        root: PlaceId::new(1).unwrap(),
        steps: vec![DescriptorContentsStep::Address(
            DescriptorPathSegment::Field(field_id),
        )],
    };
    let layout = query
        .inline_layout_indexed(&index, target_sum_id)
        .expect("TargetSum direct field layout resolves");
    assert_eq!(layout.tail_start, 0);
    assert!(!layout.crosses_other_address);
    assert!(!layout.crosses_referent);
}

#[cfg(test)]
#[test]
fn byte_sequence_element_index_access_bound_preserves_byte_carrier_and_rejects_non_byte_element() {
    use semantic_vocabulary::{
        BlockId, IntegerSign, IntegerType, ObligationId, StructuralFieldId, ValueId,
    };
    use terminal_psi::{
        BindingRelevance, ByteSequenceCarrier, OperationKind, StructuralAccess,
        StructuralFieldDeclaration, StructuralFieldType, StructuralMultiplicity,
        StructuralRecordStorage, TerminalIdentityIndex,
    };

    let bytes_field_id = StructuralFieldId::new(1).unwrap();
    let bytes_field_identity = TerminalIdentityIndex(10);
    let scalar_id = StructuralTypeId::new(1).unwrap();
    let byte_slice_id = StructuralTypeId::new(2).unwrap();
    let holder_record_id = StructuralTypeId::new(3).unwrap();
    let ref_id = StructuralTypeId::new(4).unwrap();
    let ref_array_id = StructuralTypeId::new(5).unwrap();
    let decl = |id, shape| StructuralTypeDeclaration {
        declaration_identity: Default::default(),
        id,
        identity: TerminalIdentityIndex(id.get() as u32),
        quotient_carrier: None,
        owns_linear_claim: false,
        multiplicity: StructuralMultiplicity::Unrestricted,
        no_code_affine_cleanup: true,
        descriptor_cleanup: false,
        has_erased_lifetimes: false,
        nominal_cleanup: None,
        shape,
        scalar_restriction: None,
        requires: Vec::new(),
    };
    let types = [
        decl(
            scalar_id,
            StructuralTypeShape::PrimitiveScalar(ScalarType::Integer(
                IntegerType::new(IntegerSign::Unsigned, 8).unwrap(),
            )),
        ),
        decl(
            byte_slice_id,
            StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView {
                access: Some(StructuralAccess::MutableBorrow),
            }),
        ),
        decl(
            holder_record_id,
            StructuralTypeShape::Record {
                fields: vec![StructuralFieldDeclaration {
                    declaration_identity: Default::default(),
                    inline_carrier: None,
                    id: bytes_field_id,
                    identity: bytes_field_identity,
                    relevance: BindingRelevance::Relevant,
                    field_type: StructuralFieldType::Structural(byte_slice_id),
                    storage: None,
                }],
                storage: StructuralRecordStorage::Packed,
            },
        ),
        decl(
            ref_id,
            StructuralTypeShape::Reference {
                referent: scalar_id,
                access: StructuralAccess::SharedBorrow,
            },
        ),
        decl(
            ref_array_id,
            StructuralTypeShape::FixedArray {
                element: ref_id,
                length: terminal_psi::ArrayExtent::Literal(4),
            },
        ),
    ];
    let index = crate::descriptors::descriptor_lifetimes::StructuralTypeIndex::new(&types);
    let root_place = PlaceId::new(1).unwrap();
    let block = BlockId::new(1).unwrap();
    let position = (block, 0);
    let runtime_index = StructuralPathSegment::RuntimeIndex {
        index: ValueId::new(1).unwrap(),
        obligation: ObligationId::new(1).unwrap(),
    };
    let runtime_index_projection =
        Projection::new(std::slice::from_ref(&runtime_index)).at(position);

    // Positive 1: indexing directly into a mutable ByteSequence keeps the
    // enclosing byte-carrier query instead of failing to project an element.
    let direct_bytes_query = DescriptorContentsQuery {
        root: root_place,
        steps: Vec::new(),
    };
    let bounded_direct = direct_bytes_query
        .access_bound(
            &index,
            byte_slice_id,
            &runtime_index_projection,
            false,
            |_| true,
        )
        .expect("ByteSequence runtime element index resolves to byte carrier");
    assert_eq!(bounded_direct, direct_bytes_query);

    // Positive 2: projecting a struct field followed by a runtime byte-element
    // index resolves to the struct's byte-slice field query.
    let field_and_element_projection = Projection::new(&[
        StructuralPathSegment::Field(bytes_field_identity),
        runtime_index,
    ])
    .at(position);
    let holder_query = DescriptorContentsQuery {
        root: root_place,
        steps: Vec::new(),
    };
    let bounded_field = holder_query
        .access_bound(
            &index,
            holder_record_id,
            &field_and_element_projection,
            false,
            |_| true,
        )
        .expect("record ByteSequence field runtime element index resolves to field carrier");
    assert_eq!(
        bounded_field.steps,
        vec![DescriptorContentsStep::Address(
            DescriptorPathSegment::Field(bytes_field_id)
        )]
    );

    // Positive 3: moving a borrowed byte-view struct field retains its query.
    let move_field_op = OperationKind::MoveStructuralField {
        source: root_place,
        path: vec![StructuralPathSegment::Field(bytes_field_identity)],
        field: None,
    };
    assert!(storage_use_keeps_query(
        &move_field_op,
        &bounded_field,
        Some(Some(ByteSequenceCarrier::BorrowedView {
            access: Some(StructuralAccess::MutableBorrow),
        })),
    ));

    // Negative twin: a non-byte fixed array of references never uses the
    // ByteSequence element collapse; it preserves the explicit Element step.
    let ref_array_query = DescriptorContentsQuery {
        root: root_place,
        steps: Vec::new(),
    };
    let bounded_non_byte = ref_array_query
        .access_bound(
            &index,
            ref_array_id,
            &runtime_index_projection,
            false,
            |_| true,
        )
        .expect("fixed array runtime index produces element step");
    assert_ne!(bounded_non_byte, ref_array_query);
    assert_eq!(
        bounded_non_byte.steps,
        vec![DescriptorContentsStep::any_element(ref_id)]
    );
}
