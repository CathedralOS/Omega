pub mod field_identities {
    use crate::layout_reports::{LayoutFieldEntryReport, LayoutPlanReport};
    use crate::materialization_records::MaterializationDiagnostic;

    use std::cmp::Ordering;
    use std::collections::BTreeMap;

    #[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
    pub enum MaterializationFieldKey {
        Numbered(u64),
        Positional(String),
    }

    pub fn materialization_field_key(
        field: &str,
        member_identity: Option<u64>,
    ) -> MaterializationFieldKey {
        match member_identity {
            Some(identity) => MaterializationFieldKey::Numbered(identity),
            None => MaterializationFieldKey::Positional(field.to_owned()),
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
            (MaterializationFieldKey::Positional(lhs), None) => lhs.as_str().cmp(field),
        }
    }

    pub fn planned_entries_by_key(
        layout: &LayoutPlanReport,
    ) -> BTreeMap<MaterializationFieldKey, Vec<&LayoutFieldEntryReport>> {
        let mut planned: BTreeMap<MaterializationFieldKey, Vec<&LayoutFieldEntryReport>> =
            BTreeMap::new();
        for entry in &layout.entries {
            planned
                .entry(materialization_field_key(
                    &entry.field,
                    entry.member_identity,
                ))
                .or_default()
                .push(entry);
        }
        planned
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
            self.by_key
                .binary_search_by(|(existing, _)| existing.cmp(key))
                .ok()
                .map(|index| self.by_key[index].1.value)
        }

        pub fn named(&self, name: &str) -> Option<&'fields Field> {
            self.by_name
                .binary_search_by_key(&name, |&(existing, _)| existing)
                .ok()
                .map(|index| self.by_name[index].1)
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
            match indexed
                .by_name
                .binary_search_by_key(&name, |&(existing, _)| existing)
            {
                Ok(_) => {
                    return Err(MaterializationDiagnostic(format!(
                        "{kind} field `{name}` is {duplicate_verb} more than once"
                    )));
                }
                Err(slot) => indexed.by_name.insert(slot, (name, field)),
            }
            let key = materialization_field_key(name, member_identity);
            let indexed_field = SuppliedField {
                value: field,
                name,
                member_identity,
            };
            match indexed
                .by_key
                .binary_search_by(|(existing, _)| existing.cmp(&key))
            {
                Ok(_) => {
                    return Err(MaterializationDiagnostic(format!(
                        "{kind} field `{name}` repeats stable member identity #{}",
                        member_identity
                            .expect("only numbered fields can collide after name validation")
                    )));
                }
                Err(slot) => indexed.by_key.insert(slot, (key, indexed_field)),
            }
        }
        Ok(indexed)
    }

    pub fn validate_supplied_field_coverage<Field>(
        layout: &LayoutPlanReport,
        supplied: &SuppliedFields<'_, Field>,
        missing_noun: &str,
        extra_noun: &str,
    ) -> Result<(), MaterializationDiagnostic> {
        let mut covered = vec![false; supplied.by_key.len()];
        for entry in &layout.entries {
            let Ok(index) = supplied.by_key.binary_search_by(|(existing, _)| {
                cmp_field_key_parts(existing, &entry.field, entry.member_identity)
            }) else {
                let suffix = stable_identity_suffix(entry.member_identity);
                return Err(MaterializationDiagnostic(format!(
                    "layout field `{}` has no {missing_noun}{suffix}",
                    entry.field
                )));
            };
            covered[index] = true;
        }
        if let Some((_, (_, field))) = covered
            .iter()
            .zip(supplied.by_key.iter())
            .find(|&(&is_covered, _)| !is_covered)
        {
            let suffix = stable_identity_suffix(field.member_identity);
            return Err(MaterializationDiagnostic(format!(
                "{extra_noun} `{}` has no entry in the validated layout plan{suffix}",
                field.name
            )));
        }
        Ok(())
    }

    pub fn validate_materialization_field_identities(
        layout: &LayoutPlanReport,
    ) -> Result<(), MaterializationDiagnostic> {
        validate_member_identities(
            layout
                .entries
                .iter()
                .map(|entry| (entry.field.as_str(), entry.member_identity)),
            |prior, field| format!("layout field identity names both `{prior}` and `{field}`"),
            |field| {
                format!("layout field `{field}` fragments do not retain the same stable identity")
            },
        )
    }

    /// Each stable identity names one member, and each member name keeps one
    /// stable identity across all of its fragments.
    fn validate_member_identities<'a>(
        members: impl Iterator<Item = (&'a str, Option<u64>)>,
        renamed: impl Fn(&str, &str) -> String,
        refragmented: impl Fn(&str) -> String,
    ) -> Result<(), MaterializationDiagnostic> {
        let mut identity_names: Vec<((Option<u64>, Option<&'a str>), &'a str)> = Vec::new();
        let mut name_identities: Vec<(&'a str, (Option<u64>, Option<&'a str>))> = Vec::new();
        for (field, member_identity) in members {
            let key = (member_identity, member_identity.is_none().then_some(field));
            match identity_names.binary_search_by_key(&key, |&(existing, _)| existing) {
                Ok(slot) => {
                    let prior_name = identity_names[slot].1;
                    if prior_name != field {
                        return Err(MaterializationDiagnostic(renamed(prior_name, field)));
                    }
                }
                Err(slot) => identity_names.insert(slot, (key, field)),
            }
            match name_identities.binary_search_by_key(&field, |&(existing, _)| existing) {
                Ok(slot) => {
                    let prior_identity = name_identities[slot].1;
                    if prior_identity != key {
                        return Err(MaterializationDiagnostic(refragmented(field)));
                    }
                }
                Err(slot) => name_identities.insert(slot, (field, key)),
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
            return Err(MaterializationDiagnostic(format!(
                "{kind} field width {width_bits} is outside 1..=64 bits"
            )));
        }
        Ok(())
    }

    #[derive(Debug, Clone, PartialEq, Eq)]
    pub struct ScalarFieldValue {
        pub field: String,
        pub member_identity: Option<u64>,
        pub width_bits: u16,
        pub value: u64,
    }

    impl ScalarFieldValue {
        pub fn new(
            field: impl Into<String>,
            width_bits: u16,
            value: u64,
        ) -> Result<Self, MaterializationDiagnostic> {
            validate_authored_width("scalar", width_bits)?;
            if width_bits < 64 && value > low_mask(width_bits) {
                return Err(MaterializationDiagnostic(format!(
                    "scalar value {value:#x} does not fit its {width_bits}-bit field"
                )));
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
        pub field: String,
        pub bytes: Bytes,
    }

    #[derive(Debug, Clone, PartialEq, Eq)]
    pub struct AggregateFieldSchema {
        pub field: String,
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
            field: impl Into<String>,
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
            field: impl Into<String>,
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
                return Err(MaterializationDiagnostic(format!(
                    "repeated aggregate element alignment {element_align} is not a positive power of two"
                )));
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
            field: impl Into<String>,
            bytes: impl Into<Vec<u8>>,
        ) -> Result<Self, MaterializationDiagnostic> {
            Self::from_storage(field, bytes.into())
        }
    }

    impl<Bytes: AsRef<[u8]>> AggregateFieldValue<Bytes> {
        pub fn from_storage(
            field: impl Into<String>,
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
        pub field: String,
        pub member_identity: Option<u64>,
        pub width_bits: u16,
    }

    impl ScalarFieldSchema {
        pub fn new(
            field: impl Into<String>,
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
        if container_width == 0 || container_width > 64 || container_width % 8 != 0 || width == 0 {
            return Err(MaterializationDiagnostic(format!(
                "{field_kind} field `{field_display}` uses a materializer-incompatible placement"
            )));
        }
        let source_end = source_lsb.checked_add(width).ok_or_else(|| {
            MaterializationDiagnostic(format!("{field_kind} source bit range overflows"))
        })?;
        if source_end > u64::from(access_width_bits) {
            return Err(MaterializationDiagnostic(format!(
                "{field_kind} field `{field_display}` placement reads through bit {source_end}, past its {access_width_bits}-bit source"
            )));
        }
        let destination_end = destination_lsb.checked_add(width).ok_or_else(|| {
            MaterializationDiagnostic(format!("{field_kind} destination bit range overflows"))
        })?;
        if destination_end > container_width {
            return Err(MaterializationDiagnostic(format!(
                "{field_kind} field `{field_display}` placement writes through bit {destination_end}, past its {container_width}-bit container"
            )));
        }
        Ok((
            container,
            u16::try_from(container_width).expect("validated materializer container width"),
            u16::try_from(destination_lsb).expect("validated destination bit index"),
            u16::try_from(source_lsb).expect("validated source bit index"),
            u16::try_from(width).map_err(|_| {
                MaterializationDiagnostic(format!(
                    "{field_kind} field `{field_display}` fragment width {width} is too large"
                ))
            })?,
        ))
    }

    #[allow(clippy::too_many_arguments)]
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
            return Err(MaterializationDiagnostic(format!(
                "symbolic field `{}` has invalid {}-bit container",
                field, container_width_bits
            )));
        }
        if width == 0
            || width > 64
            || source_lsb.checked_add(width).is_none_or(|end| end > 64)
            || destination_lsb
                .checked_add(width)
                .is_none_or(|end| end > container_width_bits)
        {
            return Err(MaterializationDiagnostic(format!(
                "symbolic field `{}` has an invalid source or destination bit range",
                field
            )));
        }
        let start = usize::try_from(container_byte_offset).map_err(|_| {
            MaterializationDiagnostic("container offset cannot be represented on this host".into())
        })?;
        let end = start
            .checked_add(usize::from(container_width_bits / 8))
            .ok_or_else(|| MaterializationDiagnostic("container byte range overflows".into()))?;
        if end > materialization_len {
            return Err(MaterializationDiagnostic(format!(
                "symbolic field `{}` writes outside the {}-byte materialization",
                field, materialization_len
            )));
        }
        Ok(())
    }

    pub const fn low_mask(width: u16) -> u64 {
        if width == 64 {
            u64::MAX
        } else {
            (1_u64 << width) - 1
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MaterializationDiagnostic(pub String);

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
    use crate::layout_reports::{LayoutFieldEntryReport, LayoutPlacementReport, LayoutPlanReport};

    fn entry(field: &str, member_identity: Option<u64>) -> LayoutFieldEntryReport {
        LayoutFieldEntryReport {
            field: field.to_owned(),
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
                MaterializationFieldKey::Positional("pos".to_owned()),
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
        let err = validate_supplied_field_coverage(&missing_supplied, &indexed, "value", "extra")
            .unwrap_err();
        assert!(err.0.contains("pos"));

        let missing_layout = report(vec![
            entry("a", Some(1)),
            entry("b", Some(2)),
            entry("pos", None),
            entry("z", Some(9)),
        ]);
        let err = validate_supplied_field_coverage(&missing_layout, &indexed, "value", "extra")
            .unwrap_err();
        assert!(err.0.contains("z"));

        let renamed = report(vec![entry("a", Some(1)), entry("a_alt", Some(1))]);
        assert!(validate_materialization_field_identities(&renamed).is_err());

        let refragmented = report(vec![entry("a", Some(1)), entry("a", Some(2))]);
        assert!(validate_materialization_field_identities(&refragmented).is_err());
    }
}
