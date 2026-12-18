// Structural custody checks for `PackagePolicyCallingPlan`.
//
// `validate_structure` checks ABI identity, target profile (`target`), lifetime
// telescope bounds, semantic/native/physical parameter correspondence, shape
// graph and opaque-use validity (`shapes`), unique native parameter names, and
// callback binder/demand/materialization/layout geometry. `validate_for_service`
// adds service-method checks verifying static operand kinds and
// `result-dispatch(...)` agreement with `method.result_type_identity`.
// Duplicate native names use a monotonic fast path, linear scan up to 16
// parameters, and an FNV-1a open-addressed `FlatUniqueStrSet` above 16.

// Scope boundary: validates inert record consistency only, not compiler
// certification or runtime admission.

mod shapes;
mod target;

use super::{PackagePolicyCallingPlan, PackagePolicyNativeParameterOrigin};
use crate::record::public_policy::validation::scope;
use crate::record::validation::{ordered, ordered_by};
use crate::record::{
    PackagePolicyCallbackDestination as Destination, PackagePolicyServiceMethod,
    PackagePolicyTypeParameterKind, PackageReviewBoundaryShapeClass,
};
use application_identity::callback_declarations::BOUNDARY_CALLBACK_CAPACITY;
use application_identity::type_identity::encoding::CoordinateTag;
use application_identity::type_identity::vocabulary::Spelled;

impl PackagePolicyCallingPlan {
    pub(crate) fn lifetime_scope(&self) -> Result<(u32, u32), &'static str> {
        let application_scope = self
            .boundary_lifetime_parameter_count
            .checked_add(self.application_lifetime_parameter_count)
            .ok_or("calling lifetime telescope overflows")?;
        let lifetime_count = application_scope
            .checked_add(self.requirement_lifetime_parameter_count)
            .ok_or("calling lifetime telescope overflows")?;
        Ok((application_scope, lifetime_count))
    }

    pub(crate) fn validate_canonical_structure(&self) -> Result<(), &'static str> {
        if self.abi.requirement_identity != self.requirement.path
            && !self
                .requirement
                .matches_callable_declaration(&self.abi.requirement_identity)
        {
            return Err("calling ABI key changes its source-qualified requirement");
        }
        self.validate_structure()
    }

    pub(crate) fn validate_for_service(
        &self,
        method: &PackagePolicyServiceMethod,
    ) -> Result<(), &'static str> {
        // Earlier policy records have only the declaration path in the key.
        if self.abi.requirement_identity == self.requirement.path {
            return self.validate_canonical_structure();
        }
        self.validate_structure()?;
        // Closed uses keep their values in the ABI tuple and their original
        // binder kinds in this declaration telescope. Neither replaces the other.
        // Whole-parameter callback binders are retained in `self.callbacks.binders`
        // and share one target function-pointer ABI across concrete callback bodies.
        let operands_match =
            |statics: &mut dyn Iterator<Item = &crate::record::PackagePolicyTypeParameter>| {
                let mut operands = self.abi.operands.iter();
                loop {
                    match (statics.next(), operands.next()) {
                        (Some(parameter), Some(operand)) => {
                            use crate::record::PackagePolicyTypeParameterKind as Parameter;
                            use semantic_vocabulary::CallingOperandKind as Operand;
                            let kind = match parameter.kind {
                                Parameter::Type => Operand::Type,
                                Parameter::Implementation => Operand::Implementation,
                                Parameter::Const(_) => Operand::Const,
                                Parameter::Value(_) => Operand::Value,
                                Parameter::Machine(_) => Operand::Machine,
                                Parameter::Proposition(_) => Operand::Proposition,
                            };
                            if kind != operand.kind {
                                return false;
                            }
                        }
                        (None, None) => return true,
                        _ => return false,
                    }
                }
            };
        let statics_match =
            operands_match(&mut self.static_parameters.iter())
                || (!self.callbacks.binders.is_empty()
                    && operands_match(
                        &mut self
                            .static_parameters
                            .iter()
                            .enumerate()
                            .filter(|(ordinal, _)| {
                                !self.callbacks.binders.iter().any(|binder| {
                                    binder.static_parameter_ordinal as usize == *ordinal
                                })
                            })
                            .map(|(_, parameter)| parameter),
                    ));
        if !statics_match
            || !self.boundary_arguments.is_empty()
            || (!self.requirement_arguments.is_empty()
                && self.requirement_arguments != method.signature.requirement_arguments)
            || !self.requirement_lifetime_arguments.is_empty()
            || self.boundary_lifetime_parameter_count != 0
            || self.application_lifetime_parameter_count != 0
            || self.requirement_lifetime_parameter_count
                != method.signature.requirement_lifetime_parameter_count
            || !self
                .boundary_trait
                .matches_unapplied_trait_declaration(&self.abi.declaring_application)
        {
            return Err("calling ABI key changes its closed declaring application");
        }
        // Dispatch uses the ordinary type identities in the method census.
        // The exact-owner semantic signature is checked separately.
        let parameter_count = method
            .signature
            .parameters
            .len()
            .min(method.parameter_type_identities.len());
        let parameter_tag = CoordinateTag::Parameter.spelling();
        let mutable_tag = CoordinateTag::Mutable.spelling();
        let const_tag = CoordinateTag::Const.spelling();
        let per_parameter_overhead = parameter_tag.len() + mutable_tag.len() + const_tag.len() + 14;
        let capacity = method
            .parameter_type_identities
            .iter()
            .take(parameter_count)
            .map(|type_identity| type_identity.len() + per_parameter_overhead)
            .sum();
        let mut parameters = String::with_capacity(capacity);
        for (parameter_index, (parameter, type_identity)) in method
            .signature
            .parameters
            .iter()
            .zip(&method.parameter_type_identities)
            .enumerate()
        {
            if parameter_index > 0 {
                parameters.push(',');
            }
            parameters.push_str(parameter_tag);
            parameters.push('(');
            parameters.push_str(mutable_tag);
            parameters.push('(');
            parameters.push_str(if parameter.is_mutable { "yes" } else { "no" });
            parameters.push_str("),");
            parameters.push_str(const_tag);
            parameters.push('(');
            parameters.push_str(if parameter.is_const { "yes" } else { "no" });
            parameters.push_str("),");
            parameters.push_str(type_identity);
            parameters.push(')');
        }
        let Some(result_dispatch) = self
            .requirement
            .extract_named_callable_result_dispatch(&self.abi.requirement_identity, &parameters)
        else {
            return Err("calling ABI key changes its source-qualified requirement");
        };
        if !result_dispatch_matches_result_type(
            &result_dispatch,
            method.result_type_identity.as_deref(),
        ) {
            return Err("calling ABI key changes its source-qualified requirement");
        }
        Ok(())
    }

    fn validate_structure(&self) -> Result<(), &'static str> {
        self.abi.validate()?;
        target::validate(self.target)?;
        let (application_scope, lifetime_count) = self.lifetime_scope()?;
        let scope = scope(&self.static_parameters, lifetime_count as usize);
        crate::record::public_policy::validation::signatures::parameters(&scope, 0)?;
        self.boundary_trait.validate_resolved()?;
        self.requirement.validate_resolved()?;
        self.requirement_trait.validate_resolved()?;
        if self.native_parameters.len() > 256 || self.semantic_parameters.len() > 256 {
            return Err("calling parameter catalog exceeds normalized capacity");
        }
        if self.boundary_lifetime_arguments.len() != self.boundary_lifetime_parameter_count as usize
            || self
                .boundary_lifetime_arguments
                .iter()
                .any(|ordinal| *ordinal >= application_scope)
            || self.requirement.owner != self.requirement_trait.owner
            || self
                .requirement_lifetime_arguments
                .iter()
                .any(|ordinal| *ordinal >= application_scope)
        {
            return Err("calling requirement owner or lifetime application is inconsistent");
        }
        if self.native_parameters.len() != self.physical.parameters.len()
            || self.semantic_parameters.len() != self.shape_graph.parameters.len()
            || self.semantic_result.is_some() != self.shape_graph.result.is_some()
            || self.semantic_result.is_some() != self.physical.result.is_some()
        {
            return Err("calling semantic, native, and physical telescopes disagree");
        }
        shapes::validate(self)?;
        let mut semantic_native_counts = [0u16; 256];
        let mut names_strictly_ascending = true;
        let mut seen_native_names: Option<FlatUniqueStrSet<'_>> = None;
        for (ordinal, parameter) in self.native_parameters.iter().enumerate() {
            if parameter.name.is_empty() {
                return Err("calling native names are empty or repeated");
            }
            if is_duplicate_native_name(
                &self.native_parameters,
                ordinal,
                &mut names_strictly_ascending,
                &mut seen_native_names,
            ) {
                return Err("calling native names are empty or repeated");
            }
            let placement = &self.physical.parameters[ordinal];
            let (byte_size, alignment) = match parameter.origin {
                PackagePolicyNativeParameterOrigin::SemanticFormal {
                    formal_ordinal,
                    shape_root,
                } => {
                    let formal = self
                        .semantic_parameters
                        .get(formal_ordinal as usize)
                        .ok_or("calling native formal is out of bounds")?;
                    if formal.shape_root != shape_root || formal.name != parameter.name {
                        return Err("calling native formal changed its semantic origin");
                    }
                    semantic_native_counts[formal_ordinal as usize] += 1;
                    let shape = self
                        .shape_graph
                        .shapes
                        .get(usize::from(shape_root))
                        .ok_or("calling native shape is out of bounds")?;
                    (shape.byte_size, shape.alignment)
                }
                PackagePolicyNativeParameterOrigin::PrivateCallback {
                    binder_index,
                    byte_size,
                    alignment,
                } => {
                    if self.callbacks.binders.get(binder_index as usize).is_none()
                        || byte_size != self.target.pointer_size
                        || alignment != self.target.pointer_alignment
                    {
                        return Err(
                            "calling private callback has no matching binder or pointer shape",
                        );
                    }
                    (byte_size, alignment)
                }
            };
            if placement.shape.byte_size != u32::from(byte_size)
                || placement.shape.alignment != alignment
            {
                return Err("calling native origin differs from its physical placement");
            }
        }
        if self
            .dispatch_only_formal
            .is_some_and(|ordinal| ordinal as usize >= self.semantic_parameters.len())
        {
            return Err("calling table dispatch names an absent semantic formal");
        }
        for (ordinal, formal) in self.semantic_parameters.iter().enumerate() {
            if self.shape_graph.parameters[ordinal] != formal.shape_root
                || semantic_native_counts[ordinal]
                    != u16::from(self.dispatch_only_formal != Some(ordinal as u32))
            {
                return Err("calling semantic formal has no unique native placement");
            }
        }
        if let (Some(root), Some(placement)) = (self.shape_graph.result, &self.physical.result) {
            let shape = &self.shape_graph.shapes[usize::from(root)];
            if u32::from(shape.byte_size) != placement.shape.byte_size
                || shape.alignment != placement.shape.alignment
            {
                return Err("calling result shape differs from its physical placement");
            }
        }
        validate(self)?;
        shapes::validate_opaque(self)
    }
}

// Open-addressed FNV-1a string set at <=50% load used only when >16 native parameter names are not strictly ascending.
struct FlatUniqueStrSet<'a> {
    entries: Vec<&'a str>,
    buckets: Vec<usize>, // Entry indices, or `Self::EMPTY`.
}

impl<'a> FlatUniqueStrSet<'a> {
    const EMPTY: usize = usize::MAX;

    fn hash_str(text: &str) -> usize {
        let mut state: u64 = 0xcbf2_9ce4_8422_2325;
        for &byte in text.as_bytes() {
            state ^= u64::from(byte);
            state = state.wrapping_mul(0x0000_0100_0000_01b3);
        }
        (state ^ (state >> 33)) as usize
    }

    fn from_prefix(prefix: &'a [super::PackagePolicyNativeParameter], total_len: usize) -> Self {
        let mut set = Self {
            entries: Vec::with_capacity(total_len),
            buckets: Vec::new(),
        };
        set.rebuild_buckets(total_len.saturating_mul(2));
        for parameter in prefix {
            let _ = set.insert(parameter.name.as_str());
        }
        set
    }

    fn rebuild_buckets(&mut self, min_buckets: usize) {
        let bucket_count = min_buckets.next_power_of_two().max(16);
        let mask = bucket_count - 1;
        self.buckets.clear();
        self.buckets.resize(bucket_count, Self::EMPTY);
        for (entry_index, &entry) in self.entries.iter().enumerate() {
            let mut slot = Self::hash_str(entry) & mask;
            while self.buckets[slot] != Self::EMPTY {
                slot = (slot + 1) & mask;
            }
            self.buckets[slot] = entry_index;
        }
    }

    fn insert(&mut self, name: &'a str) -> bool {
        if (self.entries.len() + 1).saturating_mul(2) > self.buckets.len() {
            self.rebuild_buckets(self.buckets.len().saturating_mul(2));
        }
        let mask = self.buckets.len() - 1;
        let mut slot = Self::hash_str(name) & mask;
        loop {
            let existing_index = self.buckets[slot];
            if existing_index == Self::EMPTY {
                let entry_index = self.entries.len();
                self.entries.push(name);
                self.buckets[slot] = entry_index;
                return true;
            }
            if self.entries[existing_index] == name {
                return false;
            }
            slot = (slot + 1) & mask;
        }
    }
}

fn is_duplicate_native_name<'a>(
    parameters: &'a [super::PackagePolicyNativeParameter],
    ordinal: usize,
    strictly_ascending: &mut bool,
    seen: &mut Option<FlatUniqueStrSet<'a>>,
) -> bool {
    if ordinal == 0 {
        return false;
    }
    let previous_name = parameters[ordinal - 1].name.as_str();
    let current_name = parameters[ordinal].name.as_str();
    if *strictly_ascending && previous_name < current_name {
        return false;
    }
    if previous_name == current_name {
        return true;
    }
    *strictly_ascending = false;
    if parameters.len() > 16 {
        let name_set = seen.get_or_insert_with(|| {
            FlatUniqueStrSet::from_prefix(&parameters[..ordinal], parameters.len())
        });
        !name_set.insert(current_name)
    } else {
        parameters[..ordinal]
            .iter()
            .any(|prior| prior.name == current_name)
    }
}

fn validate_application_lifetimes(
    policy: &PackagePolicyCallingPlan,
    application: &crate::record::PackagePolicyClosedConformanceApplication,
) -> Result<(), &'static str> {
    let (_, count) = policy.lifetime_scope()?;
    if application
        .lifetime_arguments
        .iter()
        .chain(&application.trait_lifetime_arguments)
        .any(|ordinal| *ordinal >= count)
    {
        return Err("calling conformance lifetime is outside its containing telescope");
    }
    Ok(())
}

// Validates callback binders, demands, materializations, and disjoint layout
// geometry for `PackagePolicyCallingPlan`.
//
// Recovered catalogs are bounded by `BOUNDARY_CALLBACK_CAPACITY` before
// checking callback correspondences.

fn validate(policy: &PackagePolicyCallingPlan) -> Result<(), &'static str> {
    let callbacks = &policy.callbacks;
    if callbacks.binders.len() > BOUNDARY_CALLBACK_CAPACITY
        || callbacks.demands.len() > BOUNDARY_CALLBACK_CAPACITY
        || callbacks.materializations.len() > BOUNDARY_CALLBACK_CAPACITY
        || callbacks.layouts.len() > BOUNDARY_CALLBACK_CAPACITY
    {
        return Err("calling callback catalog exceeds normalized capacity");
    }
    ordered(&callbacks.demands)?;
    ordered(&callbacks.materializations)?;
    ordered(&callbacks.layouts)?;
    ordered_by(&callbacks.binders, |a, b| {
        a.static_machine_ordinal.cmp(&b.static_machine_ordinal)
    })?;
    let mut scanned_static_end = 0usize;
    let mut machine_count_before_cursor = 0usize;
    for binder in &callbacks.binders {
        binder.parameter.validate_resolved()?;
        binder.requirement.validate_resolved()?;
        let ordinal = binder.static_parameter_ordinal as usize;
        if !matches!(
            policy
                .static_parameters
                .get(ordinal)
                .map(|parameter| &parameter.kind),
            Some(PackagePolicyTypeParameterKind::Machine(_))
        ) {
            return Err(
                "internal compiler error: callback binder changed its static parameter position",
            );
        }
        let prior_machines = if ordinal >= scanned_static_end {
            for parameter in &policy.static_parameters[scanned_static_end..ordinal] {
                if matches!(parameter.kind, PackagePolicyTypeParameterKind::Machine(_)) {
                    machine_count_before_cursor += 1;
                }
            }
            scanned_static_end = ordinal;
            machine_count_before_cursor
        } else {
            policy.static_parameters[..ordinal]
                .iter()
                .filter(|parameter| {
                    matches!(parameter.kind, PackagePolicyTypeParameterKind::Machine(_))
                })
                .count()
        };
        if prior_machines != binder.static_machine_ordinal as usize {
            return Err(
                "internal compiler error: callback binder changed its static parameter position",
            );
        }
    }
    // Scan linearly up to 8 materializations; above that, binary-search directly if already sorted by destination or build a sorted indirect index.
    enum MaterializationIndex<'a> {
        Linear,
        SortedDirect,
        SortedIndirect(Vec<(&'a Destination, usize)>),
    }

    let materializations_by_destination = if callbacks.materializations.len() > 8 {
        if callbacks
            .materializations
            .windows(2)
            .all(|pair| pair[0].destination <= pair[1].destination)
        {
            MaterializationIndex::SortedDirect
        } else {
            let mut entries: Vec<(&Destination, usize)> = callbacks
                .materializations
                .iter()
                .enumerate()
                .map(|(row_index, row)| (&row.destination, row_index))
                .collect();
            entries.sort_unstable();
            MaterializationIndex::SortedIndirect(entries)
        }
    } else {
        MaterializationIndex::Linear
    };
    let mut param_demand_counts = [0u16; 256];
    let mut layout_demand_counts = vec![0u16; callbacks.layouts.len()];
    for (index, demand) in callbacks.demands.iter().enumerate() {
        demand.requirement.validate_resolved()?;
        if index > 0 && callbacks.demands[index - 1].destination == demand.destination {
            return Err("calling callback demand destination is repeated");
        }
        match demand.destination {
            Destination::Parameter { native_ordinal } => {
                if let Some(slot) = param_demand_counts.get_mut(native_ordinal as usize) {
                    *slot = slot.saturating_add(1);
                }
            }
            Destination::Field { layout_index, .. } => {
                if let Some(slot) = layout_demand_counts.get_mut(layout_index as usize) {
                    *slot = slot.saturating_add(1);
                }
            }
        }
        let check_row = |row: &crate::record::PackagePolicyCallbackMaterialization| -> Result<(), &'static str> {
            let binder = callbacks
                .binders
                .get(row.binder_index as usize)
                .ok_or("calling callback materialization binder is out of bounds")?;
            if binder.requirement != demand.requirement {
                return Err("calling callback materialization supplies a different requirement");
            }
            match demand.destination {
                Destination::Parameter { native_ordinal } => {
                    let native = policy
                        .native_parameters
                        .get(native_ordinal as usize)
                        .ok_or("calling callback native destination is out of bounds")?;
                    if !matches!(native.origin, PackagePolicyNativeParameterOrigin::PrivateCallback { binder_index, .. } if binder_index == row.binder_index)
                    {
                        return Err("calling direct callback changed its exact native binder");
                    }
                }
                Destination::Field {
                    native_ordinal,
                    layout_index,
                } => {
                    let layout = callbacks
                        .layouts
                        .get(layout_index as usize)
                        .ok_or("calling callback layout index is out of bounds")?;
                    if layout.native_ordinal != native_ordinal {
                        return Err("calling callback field changed its native ordinal");
                    }
                }
            }
            Ok(())
        };
        let mut count = 0usize;
        match &materializations_by_destination {
            MaterializationIndex::SortedDirect => {
                let start = first_sorted_index_by(&callbacks.materializations, |row| {
                    row.destination < demand.destination
                });
                for row in &callbacks.materializations[start..] {
                    if row.destination != demand.destination {
                        break;
                    }
                    check_row(row)?;
                    count += 1;
                }
            }
            MaterializationIndex::SortedIndirect(indexed) => {
                let start = first_sorted_index_by(indexed, |(destination, _)| {
                    *destination < &demand.destination
                });
                for (destination, row_index) in &indexed[start..] {
                    if *destination != &demand.destination {
                        break;
                    }
                    check_row(&callbacks.materializations[*row_index])?;
                    count += 1;
                }
            }
            MaterializationIndex::Linear => {
                for row in callbacks
                    .materializations
                    .iter()
                    .filter(|row| row.destination == demand.destination)
                {
                    check_row(row)?;
                    count += 1;
                }
            }
        }
        if count != 1 {
            return Err("calling callback demand has no unique materialization");
        }
    }
    if callbacks.materializations.len() != callbacks.demands.len() {
        return Err("calling callback materializations contain extra destinations");
    }
    for (index, native) in policy.native_parameters.iter().enumerate() {
        if matches!(
            native.origin,
            PackagePolicyNativeParameterOrigin::PrivateCallback { .. }
        ) && param_demand_counts[index] != 1
        {
            return Err("calling private native parameter has no unique callback demand");
        }
    }
    let mut all_ranges: Vec<(u32, u64, u64)> = Vec::new();
    let mut all_ranges_in_order = true;
    let mut previous_range: Option<(u32, u64)> = None;
    for (index, layout) in callbacks.layouts.iter().enumerate() {
        self::validate_application_lifetimes(policy, &layout.terminal_slot)?;
        if let Some(policy) = &layout.root_layout.policy {
            policy.validate_resolved()?;
        }
        layout.terminal_slot.declaration.validate_resolved()?;
        layout.terminal_slot.trait_identity.validate_resolved()?;
        let native = policy
            .native_parameters
            .get(layout.native_ordinal as usize)
            .ok_or("calling layout native parameter is out of bounds")?;
        if !matches!(native.origin, PackagePolicyNativeParameterOrigin::SemanticFormal { formal_ordinal, .. } if formal_ordinal == layout.formal_ordinal)
            || layout_demand_counts[index] != 1
        {
            return Err("calling callback layout has no unique semantic destination");
        }
        let placement = &policy.physical.parameters[layout.native_ordinal as usize];
        let formal = &policy.semantic_parameters[layout.formal_ordinal as usize];
        let by_reference = matches!(
            policy.shape_graph.shapes[usize::from(formal.shape_root)].class,
            PackageReviewBoundaryShapeClass::Reference
        );
        if (!by_reference
            && (layout.root_layout.byte_size != u64::from(placement.shape.byte_size)
                || layout.root_layout.alignment != u64::from(placement.shape.alignment)))
            || !layout.root_layout.alignment.is_power_of_two()
            || layout.terminal_byte_size != u64::from(policy.target.pointer_size)
            || layout.terminal_alignment != u64::from(policy.target.pointer_alignment)
        {
            return Err("calling callback layout differs from its target-closed shape");
        }
        let mut base = 0u64;
        let mut terminal_owner = &layout.root_layout;
        for field in &layout.inline_fields {
            field.field.validate_resolved()?;
            if let Some(policy) = &field.child_layout.policy {
                policy.validate_resolved()?;
            }
            if field.extent != field.child_layout.byte_size
                || field.alignment != field.child_layout.alignment
                || !contained(
                    field.offset,
                    field.extent,
                    field.alignment,
                    terminal_owner.byte_size,
                )
            {
                return Err("calling inline callback field has inconsistent geometry");
            }
            base = base
                .checked_add(field.offset)
                .ok_or("calling inline callback path overflows")?;
            terminal_owner = &field.child_layout;
        }
        if terminal_owner.policy.is_none() {
            return Err("calling terminal callback slot has no selected layout policy");
        }
        layout_plans::validate_private_callback_placements(
            &layout.terminal_placements,
            layout.terminal_byte_size,
            layout.terminal_alignment,
            terminal_owner.byte_size,
            terminal_owner.alignment,
        )
        .map_err(|_| "calling terminal callback slot has invalid geometry")?;
        let composed =
            layout_plans::compose_private_callback_placements(&layout.terminal_placements, base)
                .map_err(|_| "calling terminal callback path overflows")?;
        if composed != layout.composed_placements {
            return Err("calling terminal callback field has inconsistent composed geometry");
        }
        for (start, end) in callback_ranges(layout)? {
            if start < end {
                if let Some((previous_ordinal, previous_end)) = previous_range
                    && (layout.native_ordinal < previous_ordinal
                        || (layout.native_ordinal == previous_ordinal && start < previous_end))
                {
                    all_ranges_in_order = false;
                }
                previous_range = Some((layout.native_ordinal, end));
                all_ranges.push((layout.native_ordinal, start, end));
            }
        }
    }
    // Only sort `all_ranges` to check for overlaps when callback intervals did not arrive monotonically per native ordinal.
    if !all_ranges_in_order && all_ranges.len() > 1 {
        all_ranges.sort_unstable();
        if all_ranges
            .windows(2)
            .any(|pair| pair[0].0 == pair[1].0 && pair[1].1 < pair[0].2)
        {
            return Err("calling callback destinations overlap within one native parameter");
        }
    }
    Ok(())
}

pub(in crate::record::calling::application::validation) fn contained(
    offset: u64,
    extent: u64,
    alignment: u64,
    parent: u64,
) -> bool {
    alignment.is_power_of_two()
        && offset.is_multiple_of(alignment)
        && offset.checked_add(extent).is_some_and(|end| end <= parent)
}

pub(in crate::record::calling::application::validation) fn callback_ranges(
    layout: &crate::record::PackagePolicyCallbackLayout,
) -> Result<Vec<(u64, u64)>, &'static str> {
    layout_plans::validate_private_callback_placements(
        &layout.composed_placements,
        layout.terminal_byte_size,
        layout.terminal_alignment,
        layout.root_layout.byte_size,
        layout.root_layout.alignment,
    )
    .map_err(|_| "calling callback destination has invalid composed geometry")
}

/// Validates that the `result-dispatch(...)` atom of a calling ABI requirement
/// key agrees with the normalized constraints on `method.result_type_identity`.
/// Unconstrained results must carry an empty `result-dispatch()`; constrained
/// results must carry sorted, deduplicated `NormalizedDomainTerm` entries whose
/// arithmetic and compiler constraints match the result type verbatim and whose
/// declared terms appear iff the result type carries a `declared-domain(...)`
/// constraint (covering refinements and domain aliases).
fn result_dispatch_matches_result_type(result_dispatch: &str, result_type: Option<&str>) -> bool {
    let mut expected_arithmetic: Vec<std::borrow::Cow<'_, str>> = Vec::new();
    let mut expected_compiler: Vec<&str> = Vec::new();
    let mut has_declared = false;
    if let Some(result_type) = result_type {
        collect_result_type_constraints(
            result_type,
            &mut expected_arithmetic,
            &mut expected_compiler,
            &mut has_declared,
        );
    }
    sort_and_dedup(&mut expected_arithmetic);
    sort_and_dedup(&mut expected_compiler);
    if expected_arithmetic.is_empty() && expected_compiler.is_empty() && !has_declared {
        return result_dispatch.is_empty();
    }
    if result_dispatch.is_empty() {
        return false;
    }
    let mut prev: Option<(u8, &str)> = None;
    let mut arithmetic_index = 0usize;
    let mut compiler_index = 0usize;
    let mut has_actual_declared = false;
    for term in result_dispatch.split('&') {
        let entry = if let Some(name) = term.strip_prefix("arithmetic:")
            && !name.is_empty()
        {
            (0u8, name)
        } else if let Some(identity) = term.strip_prefix("compiler:")
            && !identity.is_empty()
        {
            (1u8, identity)
        } else if let Some(name) = term.strip_prefix("declared:")
            && !name.is_empty()
        {
            (2u8, name)
        } else {
            return false;
        };
        if let Some(previous) = prev
            && previous >= entry
        {
            return false;
        }
        prev = Some(entry);
        match entry.0 {
            0 => {
                if expected_arithmetic
                    .get(arithmetic_index)
                    .map(std::borrow::Cow::as_ref)
                    != Some(entry.1)
                {
                    return false;
                }
                arithmetic_index += 1;
            }
            1 => {
                if expected_compiler.get(compiler_index).copied() != Some(entry.1) {
                    return false;
                }
                compiler_index += 1;
            }
            2 => has_actual_declared = true,
            _ => unreachable!(),
        }
    }
    arithmetic_index == expected_arithmetic.len()
        && compiler_index == expected_compiler.len()
        && has_actual_declared == has_declared
}

fn sort_and_dedup<T: Ord>(values: &mut Vec<T>) {
    if values.len() <= 1 || values.windows(2).all(|pair| pair[0] < pair[1]) {
        return;
    }
    values.sort_unstable();
    values.dedup();
}

fn collect_result_type_constraints<'a>(
    mut current: &'a str,
    arithmetic: &mut Vec<std::borrow::Cow<'a, str>>,
    compiler: &mut Vec<&'a str>,
    has_declared: &mut bool,
) {
    loop {
        if let Some(inner) = strip_compound(current, "ref")
            .or_else(|| strip_compound(current, "mut-ref"))
            .or_else(|| strip_compound(current, "write-ref"))
        {
            let Some(referee) = TopLevelArgs::new(inner).next() else {
                return;
            };
            current = referee;
            continue;
        }
        if let Some(inner) = strip_compound(current, "constrained") {
            let mut args = TopLevelArgs::new(inner);
            let Some(base) = args.next() else {
                return;
            };
            for constraint in args {
                if let Some(inner) = strip_compound(constraint, "arithmetic-domain")
                    && let Some(name) = strip_atom(inner, "name")
                {
                    arithmetic.push(name);
                } else if strip_compound(constraint, "compiler-domain").is_some() {
                    compiler.push(constraint);
                } else if strip_compound(constraint, "declared-domain").is_some() {
                    *has_declared = true;
                }
            }
            current = base;
            continue;
        }
        return;
    }
}

fn strip_compound<'a>(input: &'a str, tag: &str) -> Option<&'a str> {
    let rest = input.strip_prefix(tag)?.strip_prefix('(')?;
    rest.strip_suffix(')')
}

fn strip_atom<'a>(input: &'a str, tag: &str) -> Option<std::borrow::Cow<'a, str>> {
    let body = strip_compound(input, tag)?;
    let bytes = body.as_bytes();
    if let Some(first_special) = bytes
        .iter()
        .position(|&byte| matches!(byte, b'\\' | b'(' | b')' | b','))
    {
        if bytes[first_special] != b'\\' {
            return None;
        }
        let mut output = String::with_capacity(body.len());
        output.push_str(&body[..first_special]);
        let mut chars = body[first_special..].chars();
        while let Some(character) = chars.next() {
            if character == '\\' {
                let escaped = chars.next()?;
                if !matches!(escaped, '\\' | '(' | ')' | ',') {
                    return None;
                }
                output.push(escaped);
            } else if matches!(character, '(' | ')' | ',') {
                return None;
            } else {
                output.push(character);
            }
        }
        Some(std::borrow::Cow::Owned(output))
    } else {
        Some(std::borrow::Cow::Borrowed(body))
    }
}

struct TopLevelArgs<'a> {
    input: &'a str,
    position: usize,
}

impl<'a> TopLevelArgs<'a> {
    fn new(input: &'a str) -> Self {
        Self { input, position: 0 }
    }
}

impl<'a> Iterator for TopLevelArgs<'a> {
    type Item = &'a str;

    fn next(&mut self) -> Option<Self::Item> {
        if self.position >= self.input.len() {
            return None;
        }
        let start = self.position;
        let bytes = self.input.as_bytes();
        let mut depth = 0usize;
        let mut index = start;
        while index < bytes.len() {
            match bytes[index] {
                b'\\' => {
                    index += 1;
                    if index < bytes.len() {
                        // Advance past one full UTF-8 character after '\'.
                        let ch_len = self.input[index..].chars().next().map_or(1, char::len_utf8);
                        index += ch_len;
                    }
                    continue;
                }
                b'(' => depth += 1,
                b')' => depth = depth.saturating_sub(1),
                b',' if depth == 0 => {
                    self.position = index + 1;
                    return Some(&self.input[start..index]);
                }
                _ => {}
            }
            index += 1;
        }
        self.position = self.input.len();
        Some(&self.input[start..])
    }
}

fn first_sorted_index_by<T>(slice: &[T], mut is_less: impl FnMut(&T) -> bool) -> usize {
    let Some(first) = slice.first() else {
        return 0;
    };
    if !is_less(first) {
        return 0;
    }
    let last_index = slice.len() - 1;
    if last_index == 0 {
        return 1;
    }
    if is_less(&slice[last_index]) {
        return slice.len();
    }
    if last_index == 1 || is_less(&slice[last_index - 1]) {
        return last_index;
    }
    1 + slice[1..last_index].partition_point(is_less)
}

#[cfg(test)]
mod result_dispatch_tests {
    use super::result_dispatch_matches_result_type;

    #[test]
    fn result_dispatch_requires_empty_on_unconstrained_and_matches_constrained_results() {
        assert!(result_dispatch_matches_result_type("", None));
        assert!(result_dispatch_matches_result_type(
            "",
            Some("named(name(InternetAddress))")
        ));
        assert!(!result_dispatch_matches_result_type(
            "declared:InternetAddress::Classified",
            Some("named(name(InternetAddress))")
        ));

        let single_declared = "constrained(named(name(InternetAddress)),declared-domain(name(InternetAddress::Classified)))";
        assert!(result_dispatch_matches_result_type(
            "declared:InternetAddress::Classified",
            Some(single_declared)
        ));
        assert!(result_dispatch_matches_result_type(
            "declared:InternetAddress::Classified&declared:InternetAddress::Classified::Ready",
            Some(
                "constrained(named(name(InternetAddress)),declared-domain(name(InternetAddress::Classified::Ready)))"
            )
        ));
        assert!(!result_dispatch_matches_result_type(
            "",
            Some(single_declared)
        ));
        assert!(!result_dispatch_matches_result_type(
            "declared:InternetAddress::Classified::Ready&declared:InternetAddress::Classified",
            Some(single_declared)
        ));
        assert!(!result_dispatch_matches_result_type(
            "declared:InternetAddress::Classified&declared:InternetAddress::Classified",
            Some(single_declared)
        ));
        assert!(!result_dispatch_matches_result_type(
            "arithmetic:Wrapping&declared:InternetAddress::Classified",
            Some(single_declared)
        ));

        let ref_arithmetic =
            "ref(constrained(named(name(u32)),arithmetic-domain(name(Wrapping))),region(0))";
        assert!(result_dispatch_matches_result_type(
            "arithmetic:Wrapping",
            Some(ref_arithmetic)
        ));
        assert!(!result_dispatch_matches_result_type(
            "arithmetic:Saturating",
            Some(ref_arithmetic)
        ));
        assert!(!result_dispatch_matches_result_type(
            "declared:Wrapping",
            Some(ref_arithmetic)
        ));

        let multi_constrained = "mut-ref(constrained(named(name(u64)),arithmetic-domain(name(Wrapping)),arithmetic-domain(name(Saturating)),arithmetic-domain(name(Wrapping)),compiler-domain(name(Finite)),declared-domain(name(Custom))),region(0))";
        assert!(result_dispatch_matches_result_type(
            "arithmetic:Saturating&arithmetic:Wrapping&compiler:compiler-domain(name(Finite))&declared:Custom",
            Some(multi_constrained)
        ));
        assert!(!result_dispatch_matches_result_type(
            "arithmetic:Saturating&compiler:compiler-domain(name(Finite))&declared:Custom",
            Some(multi_constrained)
        ));
        assert!(!result_dispatch_matches_result_type(
            "arithmetic:Saturating&arithmetic:Wrapping&declared:Custom",
            Some(multi_constrained)
        ));

        let escaped_arithmetic =
            "constrained(named(name(u64)),arithmetic-domain(name(Wrap\\(1\\))))";
        assert!(result_dispatch_matches_result_type(
            "arithmetic:Wrap(1)",
            Some(escaped_arithmetic)
        ));
    }

    #[test]
    fn duplicate_native_name_check_handles_sorted_and_large_unsorted_slices() {
        use super::{PackagePolicyNativeParameterOrigin, is_duplicate_native_name};
        use crate::record::calling::application::PackagePolicyNativeParameter;

        let make = |names: &[String]| -> Vec<PackagePolicyNativeParameter> {
            names
                .iter()
                .map(|name| PackagePolicyNativeParameter {
                    name: name.clone(),
                    origin: PackagePolicyNativeParameterOrigin::SemanticFormal {
                        formal_ordinal: 0,
                        shape_root: 0,
                    },
                })
                .collect()
        };
        let first_dup = |params: &[PackagePolicyNativeParameter]| {
            let mut asc = true;
            let mut seen = None;
            (0..params.len())
                .find(|&ordinal| is_duplicate_native_name(params, ordinal, &mut asc, &mut seen))
        };

        let sorted_names: Vec<String> = (0..24).map(|i| format!("p{i:02}")).collect();
        assert_eq!(first_dup(&make(&sorted_names)), None);

        let mut unsorted_unique = sorted_names.clone();
        unsorted_unique.swap(2, 20);
        assert_eq!(first_dup(&make(&unsorted_unique)), None);

        let mut unsorted_dup = sorted_names;
        unsorted_dup[22] = unsorted_dup[5].clone();
        assert_eq!(first_dup(&make(&unsorted_dup)), Some(22));

        let small_dup = ["z".into(), "a".into(), "m".into(), "a".into()];
        assert_eq!(first_dup(&make(&small_dup)), Some(3));
    }
}
