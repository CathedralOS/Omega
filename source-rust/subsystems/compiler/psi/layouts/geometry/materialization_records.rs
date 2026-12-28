// Field-identity indexing, scalar/aggregate field value schemas, and bit-fragment window validation for layout materialization.

pub mod field_identities {
    use crate::layout_reports::{LayoutFieldEntryReport, LayoutPlanReport};
    use crate::materialization_records::MaterializationDiagnostic;

    use std::cmp::Ordering;

    #[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
    pub enum MaterializationFieldKey {
        Numbered(u64),
        Positional(std::sync::Arc<str>),
    }

    pub fn materialization_field_key(
        field: &str,
        member_identity: Option<u64>,
    ) -> MaterializationFieldKey {
        match member_identity {
            Some(identity) => MaterializationFieldKey::Numbered(identity),
            None => MaterializationFieldKey::Positional(std::sync::Arc::from(field)),
        }
    }

    fn cmp_field_key_parts(
        key: &MaterializationFieldKey,
        field: &str,
        member_identity: Option<u64>,
    ) -> Ordering {
        match (key, member_identity) {
            (MaterializationFieldKey::Numbered(lhs), Some(rhs)) => lhs.cmp(&rhs),
            (MaterializationFieldKey::Numbered(_), None) => Ordering::Less,
            (MaterializationFieldKey::Positional(_), Some(_)) => Ordering::Greater,
            (MaterializationFieldKey::Positional(lhs), None) => lhs.as_ref().cmp(field),
        }
    }

    fn cmp_entry_keys(
        left_operand: &LayoutFieldEntryReport,
        right_operand: &LayoutFieldEntryReport,
    ) -> Ordering {
        match (left_operand.member_identity, right_operand.member_identity) {
            (Some(left), Some(right)) => left.cmp(&right),
            (Some(_), None) => Ordering::Less,
            (None, Some(_)) => Ordering::Greater,
            (None, None) => left_operand.field.cmp(&right_operand.field),
        }
    }

    /// Flat sorted view of `LayoutPlanReport::entries` grouped by canonical
    /// `MaterializationFieldKey` without allocating per-field maps, keys, or vectors.
    pub struct PlannedFieldEntries<'layout> {
        entries: Vec<&'layout LayoutFieldEntryReport>,
    }

    impl<'layout> PlannedFieldEntries<'layout> {
        fn range(&self, key: &MaterializationFieldKey) -> std::ops::Range<usize> {
            let Some(first) = self.entries.first() else {
                return 0..0;
            };
            match cmp_field_key_parts(key, &first.field, first.member_identity) {
                Ordering::Less => return 0..0,
                Ordering::Equal => {
                    if self.entries.get(1).is_none_or(|next| {
                        cmp_field_key_parts(key, &next.field, next.member_identity)
                            != Ordering::Equal
                    }) {
                        return 0..1;
                    }
                    let end = 1 + self.entries[1..].partition_point(|entry| {
                        cmp_field_key_parts(key, &entry.field, entry.member_identity)
                            == Ordering::Equal
                    });
                    return 0..end;
                }
                Ordering::Greater => {}
            }
            let last_index = self.entries.len() - 1;
            let last = self.entries[last_index];
            if cmp_field_key_parts(key, &last.field, last.member_identity) == Ordering::Greater {
                let entry_count = self.entries.len();
                return entry_count..entry_count;
            }
            let start = if last_index == 1 {
                1
            } else {
                1 + self.entries[1..].partition_point(|entry| {
                    cmp_field_key_parts(key, &entry.field, entry.member_identity)
                        == Ordering::Greater
                })
            };
            if self.entries.get(start).is_none_or(|entry| {
                cmp_field_key_parts(key, &entry.field, entry.member_identity) != Ordering::Equal
            }) {
                return start..start;
            }
            if self.entries.get(start + 1).is_none_or(|entry| {
                cmp_field_key_parts(key, &entry.field, entry.member_identity) != Ordering::Equal
            }) {
                return start..start + 1;
            }
            let end = start
                + 1
                + self.entries[start + 1..].partition_point(|entry| {
                    cmp_field_key_parts(key, &entry.field, entry.member_identity) == Ordering::Equal
                });
            start..end
        }

        pub fn get(
            &self,
            key: &MaterializationFieldKey,
        ) -> Option<&[&'layout LayoutFieldEntryReport]> {
            let range = self.range(key);
            (!range.is_empty()).then_some(&self.entries[range])
        }

        pub fn get_mut(
            &mut self,
            key: &MaterializationFieldKey,
        ) -> Option<&mut [&'layout LayoutFieldEntryReport]> {
            let range = self.range(key);
            (!range.is_empty()).then_some(&mut self.entries[range])
        }
    }

    pub fn planned_entries_by_key(layout: &LayoutPlanReport) -> PlannedFieldEntries<'_> {
        let mut entries: Vec<&LayoutFieldEntryReport> = layout.entries.iter().collect();
        if entries.len() > 1
            && !entries.is_sorted_by(|lhs, rhs| cmp_entry_keys(lhs, rhs) != Ordering::Greater)
        {
            entries.sort_by(|lhs, rhs| cmp_entry_keys(lhs, rhs));
        }
        PlannedFieldEntries { entries }
    }

    struct SuppliedField<'fields, Field> {
        value: &'fields Field,
        name: &'fields str,
        member_identity: Option<u64>,
    }

    pub struct SuppliedFields<'fields, Field> {
        by_key: Vec<(MaterializationFieldKey, SuppliedField<'fields, Field>)>,
        by_name: Vec<(&'fields str, &'fields Field)>,
    }

    impl<'fields, Field> SuppliedFields<'fields, Field> {
        pub fn value(&self, key: &MaterializationFieldKey) -> Option<&'fields Field> {
            let first = self.by_key.first()?;
            match key.cmp(&first.0) {
                Ordering::Less => return None,
                Ordering::Equal => return Some(first.1.value),
                Ordering::Greater => {}
            }
            let last_index = self.by_key.len() - 1;
            let last = &self.by_key[last_index];
            match key.cmp(&last.0) {
                Ordering::Greater => return None,
                Ordering::Equal => return Some(last.1.value),
                Ordering::Less => {}
            }
            if last_index <= 1 {
                return None;
            }
            self.by_key[1..last_index]
                .binary_search_by(|(existing, _)| existing.cmp(key))
                .ok()
                .map(|offset| self.by_key[1 + offset].1.value)
        }

        pub fn named(&self, name: &str) -> Option<&'fields Field> {
            let first = self.by_name.first()?;
            match name.cmp(first.0) {
                Ordering::Less => return None,
                Ordering::Equal => return Some(first.1),
                Ordering::Greater => {}
            }
            let last_index = self.by_name.len() - 1;
            let last = &self.by_name[last_index];
            match name.cmp(last.0) {
                Ordering::Greater => return None,
                Ordering::Equal => return Some(last.1),
                Ordering::Less => {}
            }
            if last_index <= 1 {
                return None;
            }
            self.by_name[1..last_index]
                .binary_search_by_key(&name, |&(existing, _)| existing)
                .ok()
                .map(|offset| self.by_name[1 + offset].1)
        }

        pub fn fields_by_key(
            &self,
        ) -> impl Iterator<Item = (&MaterializationFieldKey, &'fields Field)> {
            self.by_key
                .iter()
                .map(|(key, supplied)| (key, supplied.value))
        }

        pub fn names(&self) -> impl Iterator<Item = &'fields str> {
            self.by_name.iter().map(|&(name, _)| name)
        }
    }

    pub fn index_supplied_fields<'fields, Field>(
        fields: &'fields [Field],
        kind: &str,
        duplicate_verb: &str,
        supplied: impl Fn(&'fields Field) -> (&'fields str, Option<u64>),
    ) -> Result<SuppliedFields<'fields, Field>, MaterializationDiagnostic> {
        let mut indexed = SuppliedFields {
            by_key: Vec::with_capacity(fields.len()),
            by_name: Vec::with_capacity(fields.len()),
        };
        for field in fields {
            let (name, member_identity) = supplied(field);
            indexed.by_name.push((name, field));
            let key = materialization_field_key(name, member_identity);
            indexed.by_key.push((
                key,
                SuppliedField {
                    value: field,
                    name,
                    member_identity,
                },
            ));
        }
        if indexed.by_name.len() > 1 {
            if !indexed.by_name.windows(2).all(|pair| pair[0].0 < pair[1].0) {
                if !indexed
                    .by_name
                    .is_sorted_by(|left, right| left.0 <= right.0)
                {
                    indexed.by_name.sort_by(|left, right| left.0.cmp(right.0));
                }
                for pair in indexed.by_name.windows(2) {
                    if pair[0].0 == pair[1].0 {
                        let name = pair[1].0;
                        return Err(MaterializationDiagnostic(
                            format!("{kind} field `{name}` is {duplicate_verb} more than once")
                                .into(),
                        ));
                    }
                }
            }
            if !indexed.by_key.windows(2).all(|pair| pair[0].0 < pair[1].0) {
                if !indexed.by_key.is_sorted_by(|left, right| left.0 <= right.0) {
                    indexed.by_key.sort_by(|left, right| left.0.cmp(&right.0));
                }
                for pair in indexed.by_key.windows(2) {
                    if pair[0].0 == pair[1].0 {
                        let field = &pair[1].1;
                        return Err(MaterializationDiagnostic(
                            format!(
                                "{kind} field `{}` repeats stable member identity #{}",
                                field.name,
                                field.member_identity.expect(
                                    "only numbered fields can collide after name validation"
                                )
                            )
                            .into(),
                        ));
                    }
                }
            }
        }
        Ok(indexed)
    }

    fn find_supplied_field_index<Field>(
        by_key: &[(MaterializationFieldKey, SuppliedField<'_, Field>)],
        hint: usize,
        field: &str,
        member_identity: Option<u64>,
    ) -> Option<usize> {
        if let Some((existing, _)) = by_key.get(hint)
            && cmp_field_key_parts(existing, field, member_identity) == Ordering::Equal
        {
            return Some(hint);
        }
        let first = by_key.first()?;
        match cmp_field_key_parts(&first.0, field, member_identity) {
            Ordering::Greater => return None,
            Ordering::Equal => return Some(0),
            Ordering::Less => {}
        }
        let last_index = by_key.len() - 1;
        match cmp_field_key_parts(&by_key[last_index].0, field, member_identity) {
            Ordering::Less => return None,
            Ordering::Equal => return Some(last_index),
            Ordering::Greater => {}
        }
        if last_index <= 1 {
            return None;
        }
        by_key[1..last_index]
            .binary_search_by(|(existing, _)| cmp_field_key_parts(existing, field, member_identity))
            .ok()
            .map(|offset| 1 + offset)
    }

    pub fn validate_supplied_field_coverage<Field>(
        layout: &LayoutPlanReport,
        supplied: &SuppliedFields<'_, Field>,
        missing_noun: &str,
        extra_noun: &str,
    ) -> Result<(), MaterializationDiagnostic> {
        let supplied_count = supplied.by_key.len();
        // Up to 64 supplied fields fit in a single `u64` bitmask, avoiding a `Vec<bool>`
        // allocation and locating the first uncovered field via `trailing_zeros()`.
        if supplied_count <= 64 {
            let mut covered_mask = 0u64;
            for (entry_index, entry) in layout.entries.iter().enumerate() {
                let Some(field_index) = find_supplied_field_index(
                    &supplied.by_key,
                    entry_index,
                    &entry.field,
                    entry.member_identity,
                ) else {
                    let suffix = stable_identity_suffix(entry.member_identity);
                    return Err(MaterializationDiagnostic(
                        format!(
                            "layout field `{}` has no {missing_noun}{suffix}",
                            entry.field
                        )
                        .into(),
                    ));
                };
                covered_mask |= 1u64 << field_index;
            }
            let full_mask = if supplied_count == 64 {
                u64::MAX
            } else {
                (1u64 << supplied_count) - 1
            };
            let uncovered_mask = full_mask & !covered_mask;
            if uncovered_mask != 0 {
                let first_uncovered_index = uncovered_mask.trailing_zeros() as usize;
                let field = &supplied.by_key[first_uncovered_index].1;
                let suffix = stable_identity_suffix(field.member_identity);
                return Err(MaterializationDiagnostic(
                    format!(
                        "{extra_noun} `{}` has no entry in the validated layout plan{suffix}",
                        field.name
                    )
                    .into(),
                ));
            }
            return Ok(());
        }
        let mut covered = vec![false; supplied_count];
        for (entry_index, entry) in layout.entries.iter().enumerate() {
            let Some(field_index) = find_supplied_field_index(
                &supplied.by_key,
                entry_index,
                &entry.field,
                entry.member_identity,
            ) else {
                let suffix = stable_identity_suffix(entry.member_identity);
                return Err(MaterializationDiagnostic(
                    format!(
                        "layout field `{}` has no {missing_noun}{suffix}",
                        entry.field
                    )
                    .into(),
                ));
            };
            covered[field_index] = true;
        }
        if let Some((_, (_, field))) = covered
            .iter()
            .zip(supplied.by_key.iter())
            .find(|&(&is_covered, _)| !is_covered)
        {
            let suffix = stable_identity_suffix(field.member_identity);
            return Err(MaterializationDiagnostic(
                format!(
                    "{extra_noun} `{}` has no entry in the validated layout plan{suffix}",
                    field.name
                )
                .into(),
            ));
        }
        Ok(())
    }

    pub fn validate_materialization_field_identities(
        layout: &LayoutPlanReport,
    ) -> Result<(), MaterializationDiagnostic> {
        let entries = &layout.entries;
        if entries.len() <= 1 {
            return Ok(());
        }
        // Enforce a bijection between `Some(member_identity)` and `field` name across
        // all fragments: no identity may name two fields, and all fragments of one
        // field name must carry the same `member_identity`. Use a quadratic scan up to
        // 16 entries and pre-sorted fast paths above that to avoid allocation.
        if entries.len() <= 16 {
            for (entry_index, entry) in entries.iter().enumerate() {
                if let Some(member_identity) = entry.member_identity {
                    for prior in &entries[..entry_index] {
                        if prior.member_identity == Some(member_identity)
                            && prior.field != entry.field
                        {
                            return Err(MaterializationDiagnostic(
                                format!(
                                    "layout field identity names both `{}` and `{}`",
                                    prior.field, entry.field
                                )
                                .into(),
                            ));
                        }
                    }
                }
            }
            for (entry_index, entry) in entries.iter().enumerate() {
                for prior in &entries[..entry_index] {
                    if prior.field == entry.field && prior.member_identity != entry.member_identity
                    {
                        return Err(MaterializationDiagnostic(
                            format!(
                                "layout field `{}` fragments do not retain the same stable identity",
                                entry.field
                            )
                            .into(),
                        ));
                    }
                }
            }
            return Ok(());
        }
        let identities_sorted = entries
            .windows(2)
            .all(|pair| pair[0].member_identity <= pair[1].member_identity);
        if identities_sorted {
            for pair in entries.windows(2) {
                if pair[0].member_identity.is_some()
                    && pair[0].member_identity == pair[1].member_identity
                    && pair[0].field != pair[1].field
                {
                    return Err(MaterializationDiagnostic(
                        format!(
                            "layout field identity names both `{}` and `{}`",
                            pair[0].field, pair[1].field
                        )
                        .into(),
                    ));
                }
            }
        }
        let names_sorted = entries
            .windows(2)
            .all(|pair| pair[0].field <= pair[1].field);
        if identities_sorted && names_sorted {
            for pair in entries.windows(2) {
                if pair[0].field == pair[1].field
                    && pair[0].member_identity != pair[1].member_identity
                {
                    return Err(MaterializationDiagnostic(
                        format!(
                            "layout field `{}` fragments do not retain the same stable identity",
                            pair[1].field
                        )
                        .into(),
                    ));
                }
            }
            return Ok(());
        }
        let mut members: Vec<(&str, Option<u64>)> = entries
            .iter()
            .map(|entry| (entry.field.as_ref(), entry.member_identity))
            .collect();
        if !identities_sorted {
            members.sort_by_key(|member| member.1);
            for pair in members.windows(2) {
                if pair[0].1.is_some() && pair[0].1 == pair[1].1 && pair[0].0 != pair[1].0 {
                    return Err(MaterializationDiagnostic(
                        format!(
                            "layout field identity names both `{}` and `{}`",
                            pair[0].0, pair[1].0
                        )
                        .into(),
                    ));
                }
            }
        }
        if !names_sorted {
            if !members.is_sorted_by_key(|member| member.0) {
                members.sort_by_key(|member| member.0);
            }
            for pair in members.windows(2) {
                if pair[0].0 == pair[1].0 && pair[0].1 != pair[1].1 {
                    return Err(MaterializationDiagnostic(
                        format!(
                            "layout field `{}` fragments do not retain the same stable identity",
                            pair[1].0
                        )
                        .into(),
                    ));
                }
            }
        } else {
            for pair in entries.windows(2) {
                if pair[0].field == pair[1].field
                    && pair[0].member_identity != pair[1].member_identity
                {
                    return Err(MaterializationDiagnostic(
                        format!(
                            "layout field `{}` fragments do not retain the same stable identity",
                            pair[1].field
                        )
                        .into(),
                    ));
                }
            }
        }
        Ok(())
    }

    pub const fn stable_identity_suffix(member_identity: Option<u64>) -> &'static str {
        if member_identity.is_some() {
            " with the same stable identity"
        } else {
            ""
        }
    }
}

pub mod field_values {
    use crate::materialization_records::MaterializationDiagnostic;
    use crate::materialization_records::scalar_fragments::low_mask;

    pub fn validate_authored_width(
        kind: &str,
        width_bits: u16,
    ) -> Result<(), MaterializationDiagnostic> {
        if width_bits == 0 || width_bits > 64 {
            return Err(MaterializationDiagnostic(
                format!("{kind} field width {width_bits} is outside 1..=64 bits").into(),
            ));
        }
        Ok(())
    }

    #[derive(Debug, Clone, PartialEq, Eq)]
    pub struct ScalarFieldValue {
        pub field: std::sync::Arc<str>,
        pub member_identity: Option<u64>,
        pub width_bits: u16,
        pub value: u64,
    }

    impl ScalarFieldValue {
        pub fn new(
            field: impl Into<std::sync::Arc<str>>,
            width_bits: u16,
            value: u64,
        ) -> Result<Self, MaterializationDiagnostic> {
            validate_authored_width("scalar", width_bits)?;
            if width_bits < 64 && value > low_mask(width_bits) {
                return Err(MaterializationDiagnostic(
                    format!("scalar value {value:#x} does not fit its {width_bits}-bit field")
                        .into(),
                ));
            }
            Ok(Self {
                field: field.into(),
                member_identity: None,
                width_bits,
                value,
            })
        }

        numbered_constructor!(new_numbered(field, width_bits: u16, value: u64) -> new);
    }

    #[derive(Debug, Clone, PartialEq, Eq)]
    pub struct AggregateFieldValue<Bytes = Vec<u8>> {
        pub field: std::sync::Arc<str>,
        pub bytes: Bytes,
    }

    #[derive(Debug, Clone, PartialEq, Eq)]
    pub struct AggregateFieldSchema {
        pub field: std::sync::Arc<str>,
        pub member_identity: Option<u64>,
        pub byte_size: u64,
        pub shape: AggregateFieldShape,
    }

    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub enum AggregateFieldShape {
        Whole,
        Repeated {
            element_byte_size: u64,
            element_align: u64,
            element_count: u64,
        },
    }

    impl AggregateFieldSchema {
        pub fn new(
            field: impl Into<std::sync::Arc<str>>,
            byte_size: u64,
        ) -> Result<Self, MaterializationDiagnostic> {
            if byte_size == 0 {
                return Err(MaterializationDiagnostic(
                    "aggregate field schema requires a nonzero physical extent".into(),
                ));
            }
            Ok(Self {
                field: field.into(),
                member_identity: None,
                byte_size,
                shape: AggregateFieldShape::Whole,
            })
        }

        numbered_constructor!(new_numbered(field, byte_size: u64) -> new);

        pub fn new_repeated(
            field: impl Into<std::sync::Arc<str>>,
            element_byte_size: u64,
            element_align: u64,
            element_count: u64,
        ) -> Result<Self, MaterializationDiagnostic> {
            if element_byte_size == 0 || element_count == 0 {
                return Err(MaterializationDiagnostic(
                    "repeated aggregate schema requires nonzero element extent and count".into(),
                ));
            }
            if element_align == 0 || !element_align.is_power_of_two() {
                return Err(MaterializationDiagnostic(
                    format!(
                        "repeated aggregate element alignment {element_align} is not a positive power of two"
                    )
                    .into(),
                ));
            }
            let byte_size = element_byte_size
                .checked_mul(element_count)
                .ok_or_else(|| {
                    MaterializationDiagnostic(
                        "repeated aggregate compiler-derived physical extent overflows".into(),
                    )
                })?;
            Ok(Self {
                field: field.into(),
                member_identity: None,
                byte_size,
                shape: AggregateFieldShape::Repeated {
                    element_byte_size,
                    element_align,
                    element_count,
                },
            })
        }

        numbered_constructor!(
            new_repeated_numbered(
                field,
                element_byte_size: u64,
                element_align: u64,
                element_count: u64,
            ) -> new_repeated
        );
    }

    impl AggregateFieldValue {
        pub fn new(
            field: impl Into<std::sync::Arc<str>>,
            bytes: impl Into<Vec<u8>>,
        ) -> Result<Self, MaterializationDiagnostic> {
            Self::from_storage(field, bytes.into())
        }
    }

    impl<Bytes: AsRef<[u8]>> AggregateFieldValue<Bytes> {
        pub fn from_storage(
            field: impl Into<std::sync::Arc<str>>,
            bytes: Bytes,
        ) -> Result<Self, MaterializationDiagnostic> {
            if bytes.as_ref().is_empty() {
                return Err(MaterializationDiagnostic(
                    "aggregate field materialization requires a nonempty complete value".into(),
                ));
            }
            Ok(Self {
                field: field.into(),
                bytes,
            })
        }
    }

    #[derive(Debug, Clone, PartialEq, Eq)]
    pub struct ScalarFieldSchema {
        pub field: std::sync::Arc<str>,
        pub member_identity: Option<u64>,
        pub width_bits: u16,
    }

    impl ScalarFieldSchema {
        pub fn new(
            field: impl Into<std::sync::Arc<str>>,
            width_bits: u16,
        ) -> Result<Self, MaterializationDiagnostic> {
            validate_authored_width("scalar", width_bits)?;
            Ok(Self {
                field: field.into(),
                member_identity: None,
                width_bits,
            })
        }

        numbered_constructor!(new_numbered(field, width_bits: u16) -> new);
    }
}

pub mod scalar_fragments {
    use crate::layout_reports::{LayoutFieldEntryReport, LayoutPlacementReport};
    use crate::materialization_records::MaterializationDiagnostic;

    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub struct ScalarFragment {
        pub container_byte_offset: u64,
        pub container_width_bits: u16,
        pub destination_lsb: u16,
        pub source_lsb: u16,
        pub width: u16,
    }

    pub fn scalar_fragment(
        entry: &LayoutFieldEntryReport,
        source_width_bits: u16,
    ) -> Result<ScalarFragment, MaterializationDiagnostic> {
        let (container, container_width, destination_lsb, source_lsb, width) =
            materializer_scalar_window(entry.placement, source_width_bits, "scalar", &entry.field)?;
        Ok(ScalarFragment {
            container_byte_offset: container,
            container_width_bits: container_width,
            destination_lsb,
            source_lsb,
            width,
        })
    }

    pub fn materializer_scalar_window(
        placement: LayoutPlacementReport,
        access_width_bits: u16,
        field_kind: &str,
        field_display: &str,
    ) -> Result<(u64, u16, u16, u16, u16), MaterializationDiagnostic> {
        let (container, container_width, destination_lsb, source_lsb, width) = match placement {
            LayoutPlacementReport::At { offset } => (
                offset,
                u64::from(access_width_bits),
                0,
                0,
                u64::from(access_width_bits),
            ),
            LayoutPlacementReport::Bits {
                container,
                container_width,
                destination_lsb,
                source_lsb,
                width,
            } => (
                container,
                container_width,
                destination_lsb,
                source_lsb,
                width,
            ),
        };
        if container_width == 0
            || container_width > 64
            || !container_width.is_multiple_of(8)
            || width == 0
        {
            return Err(MaterializationDiagnostic(
                format!(
                    "{field_kind} field `{field_display}` uses a materializer-incompatible placement"
                )
                .into(),
            ));
        }
        let source_end = source_lsb.checked_add(width).ok_or_else(|| {
            MaterializationDiagnostic(format!("{field_kind} source bit range overflows").into())
        })?;
        if source_end > u64::from(access_width_bits) {
            return Err(MaterializationDiagnostic(
                format!(
                    "{field_kind} field `{field_display}` placement reads through bit {source_end}, past its {access_width_bits}-bit source"
                )
                .into(),
            ));
        }
        let destination_end = destination_lsb.checked_add(width).ok_or_else(|| {
            MaterializationDiagnostic(
                format!("{field_kind} destination bit range overflows").into(),
            )
        })?;
        if destination_end > container_width {
            return Err(MaterializationDiagnostic(
                format!(
                    "{field_kind} field `{field_display}` placement writes through bit {destination_end}, past its {container_width}-bit container"
                )
                .into(),
            ));
        }
        Ok((
            container,
            u16::try_from(container_width).expect("validated materializer container width"),
            u16::try_from(destination_lsb).expect("validated destination bit index"),
            u16::try_from(source_lsb).expect("validated source bit index"),
            u16::try_from(width).map_err(|_| {
                MaterializationDiagnostic(
                    format!(
                        "{field_kind} field `{field_display}` fragment width {width} is too large"
                    )
                    .into(),
                )
            })?,
        ))
    }

    pub fn validate_fragment(
        materialization_len: usize,
        field: &str,
        container_byte_offset: u64,
        container_width_bits: u16,
        destination_lsb: u16,
        source_lsb: u16,
        width: u16,
    ) -> Result<(), MaterializationDiagnostic> {
        if container_width_bits == 0
            || container_width_bits > 64
            || !container_width_bits.is_multiple_of(8)
        {
            return Err(MaterializationDiagnostic(
                format!(
                    "symbolic field `{}` has invalid {}-bit container",
                    field, container_width_bits
                )
                .into(),
            ));
        }
        if width == 0
            || width > 64
            || source_lsb.checked_add(width).is_none_or(|end| end > 64)
            || destination_lsb
                .checked_add(width)
                .is_none_or(|end| end > container_width_bits)
        {
            return Err(MaterializationDiagnostic(
                format!(
                    "symbolic field `{}` has an invalid source or destination bit range",
                    field
                )
                .into(),
            ));
        }
        let start = usize::try_from(container_byte_offset).map_err(|_| {
            MaterializationDiagnostic("container offset cannot be represented on this host".into())
        })?;
        let end = start
            .checked_add(usize::from(container_width_bits / 8))
            .ok_or_else(|| MaterializationDiagnostic("container byte range overflows".into()))?;
        if end > materialization_len {
            return Err(MaterializationDiagnostic(
                format!(
                    "symbolic field `{}` writes outside the {}-byte materialization",
                    field, materialization_len
                )
                .into(),
            ));
        }
        Ok(())
    }

    pub const fn low_mask(width: u16) -> u64 {
        // Guard `width >= 64` explicitly because `1_u64 << width` overflows.
        if width >= 64 {
            u64::MAX
        } else {
            (1_u64 << width) - 1
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MaterializationDiagnostic(pub std::sync::Arc<str>);

impl std::fmt::Display for MaterializationDiagnostic {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.write_str(&self.0)
    }
}

impl std::error::Error for MaterializationDiagnostic {}

#[cfg(test)]
mod tests {
    use super::field_identities::{
        MaterializationFieldKey, index_supplied_fields, validate_materialization_field_identities,
        validate_supplied_field_coverage,
    };
    use super::field_values::{AggregateFieldSchema, ScalarFieldValue};
    use super::scalar_fragments::{materializer_scalar_window, validate_fragment};
    use crate::layout_reports::{LayoutFieldEntryReport, LayoutPlacementReport, LayoutPlanReport};

    fn entry(field: &str, member_identity: Option<u64>) -> LayoutFieldEntryReport {
        LayoutFieldEntryReport {
            field: field.into(),
            member_identity,
            placement: LayoutPlacementReport::At { offset: 0 },
        }
    }

    fn report(entries: Vec<LayoutFieldEntryReport>) -> LayoutPlanReport {
        LayoutPlanReport {
            schema_report_fingerprint: 0,
            offsets: None,
            entries,
            size: Some(16),
            align: 8,
        }
    }

    #[test]
    fn supplied_field_indexing_coverage_and_identity_checks() {
        let fields = [("b", Some(2u64)), ("pos", None), ("a", Some(1u64))];
        let indexed = index_supplied_fields(&fields, "scalar", "supplied", |&(n, id)| (n, id))
            .expect("unique fields index cleanly");
        assert_eq!(
            indexed.value(&MaterializationFieldKey::Numbered(1)),
            Some(&("a", Some(1)))
        );
        assert_eq!(indexed.named("pos"), Some(&("pos", None)));
        let keys: Vec<_> = indexed.fields_by_key().map(|(k, _)| k.clone()).collect();
        assert_eq!(
            keys,
            vec![
                MaterializationFieldKey::Numbered(1),
                MaterializationFieldKey::Numbered(2),
                MaterializationFieldKey::Positional("pos".into()),
            ]
        );

        let full = report(vec![
            entry("a", Some(1)),
            entry("a", Some(1)),
            entry("b", Some(2)),
            entry("pos", None),
        ]);
        validate_supplied_field_coverage(&full, &indexed, "value", "extra").unwrap();
        validate_materialization_field_identities(&full).unwrap();

        let missing_supplied = report(vec![entry("a", Some(1)), entry("b", Some(2))]);
        let error = validate_supplied_field_coverage(&missing_supplied, &indexed, "value", "extra")
            .unwrap_err();
        assert!(error.0.contains("pos"));

        let missing_layout = report(vec![
            entry("a", Some(1)),
            entry("b", Some(2)),
            entry("pos", None),
            entry("z", Some(9)),
        ]);
        let error = validate_supplied_field_coverage(&missing_layout, &indexed, "value", "extra")
            .unwrap_err();
        assert!(error.0.contains("z"));

        let renamed = report(vec![entry("a", Some(1)), entry("a_alt", Some(1))]);
        assert!(validate_materialization_field_identities(&renamed).is_err());

        let refragmented = report(vec![entry("a", Some(1)), entry("a", Some(2))]);
        assert!(validate_materialization_field_identities(&refragmented).is_err());
    }

    #[test]
    fn scalar_values_repeated_aggregates_and_windows() {
        assert!(ScalarFieldValue::new("byte", 8, 255).is_ok());
        assert!(ScalarFieldValue::new("wide", 64, u64::MAX).is_ok());
        assert!(ScalarFieldValue::new("zero", 0, 0).is_err());
        assert!(ScalarFieldValue::new("overflow", 8, 256).is_err());

        let repeated = AggregateFieldSchema::new_repeated("items", 12, 4, 5).unwrap();
        assert_eq!(repeated.byte_size, 60);
        assert!(AggregateFieldSchema::new_repeated("empty", 0, 4, 5).is_err());
        assert!(AggregateFieldSchema::new_repeated("bad_align", 8, 6, 2).is_err());
        assert!(AggregateFieldSchema::new_repeated("overflow", 1 << 32, 8, 1 << 32).is_err());

        assert_eq!(
            materializer_scalar_window(
                LayoutPlacementReport::At { offset: 8 },
                32,
                "scalar",
                "whole"
            )
            .unwrap(),
            (8, 32, 0, 0, 32)
        );
        assert_eq!(
            materializer_scalar_window(
                LayoutPlacementReport::Bits {
                    container: 4,
                    container_width: 32,
                    destination_lsb: 8,
                    source_lsb: 16,
                    width: 12,
                },
                32,
                "scalar",
                "split"
            )
            .unwrap(),
            (4, 32, 8, 16, 12)
        );
        assert!(
            materializer_scalar_window(
                LayoutPlacementReport::At { offset: 0 },
                12,
                "scalar",
                "bad"
            )
            .is_err()
        );
        assert!(
            materializer_scalar_window(
                LayoutPlacementReport::Bits {
                    container: 0,
                    container_width: 32,
                    destination_lsb: 0,
                    source_lsb: 24,
                    width: 16,
                },
                32,
                "scalar",
                "src_oob"
            )
            .is_err()
        );
        assert!(
            materializer_scalar_window(
                LayoutPlacementReport::Bits {
                    container: 0,
                    container_width: 16,
                    destination_lsb: 12,
                    source_lsb: 0,
                    width: 8,
                },
                32,
                "scalar",
                "dst_oob"
            )
            .is_err()
        );

        assert!(validate_fragment(16, "ok", 8, 32, 4, 0, 12).is_ok());
        assert!(validate_fragment(16, "dst_oob", 8, 24, 20, 0, 8).is_err());
        assert!(validate_fragment(16, "buf_oob", 14, 32, 0, 0, 32).is_err());
        assert!(validate_fragment(16, "bad_width", 0, 12, 0, 0, 4).is_err());
        assert_eq!(super::scalar_fragments::low_mask(0), 0);
        assert_eq!(super::scalar_fragments::low_mask(64), u64::MAX);
        assert_eq!(super::scalar_fragments::low_mask(128), u64::MAX);
    }

    #[test]
    fn large_field_identities_and_wide_coverage_validate_cleanly() {
        let entries: Vec<_> = (0u64..70)
            .map(|field_index| LayoutFieldEntryReport {
                field: format!("field_{field_index:02}").into(),
                member_identity: Some(field_index + 1),
                placement: LayoutPlacementReport::At {
                    offset: field_index * 8,
                },
            })
            .collect();
        let plan = LayoutPlanReport {
            schema_report_fingerprint: 11,
            entries,
            offsets: None,
            size: Some(70 * 8),
            align: 8,
        };
        validate_materialization_field_identities(&plan).unwrap();

        let supplied_rows: Vec<(std::sync::Arc<str>, Option<u64>)> = plan
            .entries
            .iter()
            .map(|entry| (std::sync::Arc::clone(&entry.field), entry.member_identity))
            .collect();
        let indexed = index_supplied_fields(&supplied_rows, "record", "supplied", |row| {
            (row.0.as_ref(), row.1)
        })
        .unwrap();
        validate_supplied_field_coverage(&plan, &indexed, "value", "field").unwrap();

        let mut renamed = plan.clone();
        renamed.entries[65].field = "renamed_field".into();
        renamed.entries[65].member_identity = Some(1);
        assert!(validate_materialization_field_identities(&renamed).is_err());

        let mut refragmented = plan.clone();
        refragmented.entries[65].field = "field_00".into();
        refragmented.entries[65].member_identity = Some(999);
        assert!(validate_materialization_field_identities(&refragmented).is_err());

        let mut plan_missing_one = plan;
        plan_missing_one.entries.pop();
        assert!(
            validate_supplied_field_coverage(&plan_missing_one, &indexed, "value", "field")
                .is_err()
        );
    }

    #[test]
    fn planned_entries_by_key_groups_fragments_in_canonical_order() {
        let plan = LayoutPlanReport {
            schema_report_fingerprint: 7,
            entries: vec![
                LayoutFieldEntryReport {
                    field: "pos_b".into(),
                    member_identity: None,
                    placement: LayoutPlacementReport::At { offset: 16 },
                },
                LayoutFieldEntryReport {
                    field: "id_2".into(),
                    member_identity: Some(2),
                    placement: LayoutPlacementReport::At { offset: 8 },
                },
                LayoutFieldEntryReport {
                    field: "pos_a".into(),
                    member_identity: None,
                    placement: LayoutPlacementReport::At { offset: 0 },
                },
                LayoutFieldEntryReport {
                    field: "id_2".into(),
                    member_identity: Some(2),
                    placement: LayoutPlacementReport::At { offset: 12 },
                },
            ],
            offsets: None,
            size: Some(24),
            align: 8,
        };
        let mut planned = super::field_identities::planned_entries_by_key(&plan);
        let id2 = planned
            .get_mut(&MaterializationFieldKey::Numbered(2))
            .expect("numbered field #2");
        assert_eq!(id2.len(), 2);
        assert_eq!(id2[0].placement, LayoutPlacementReport::At { offset: 8 });
        assert_eq!(id2[1].placement, LayoutPlacementReport::At { offset: 12 });

        let pos_a = planned
            .get(&MaterializationFieldKey::Positional("pos_a".into()))
            .expect("positional field pos_a");
        assert_eq!(pos_a.len(), 1);
        assert_eq!(pos_a[0].placement, LayoutPlacementReport::At { offset: 0 });

        assert!(
            planned
                .get(&MaterializationFieldKey::Numbered(99))
                .is_none()
        );
        assert!(
            planned
                .get(&MaterializationFieldKey::Positional("absent".into()))
                .is_none()
        );
    }
}
