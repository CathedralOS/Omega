pub mod identity {
    use crate::source_state::TypedTrees;
    use crate::source_state::data::DataMember;

    pub fn normalized_schema_report_fingerprint(
        typed: &TypedTrees,
        data: &crate::source_state::data::DataDefinition,
    ) -> u64 {
        fn member_name(
            hash: &mut wire::fnv1a::Fnv1a,
            identity: Option<u64>,
            name: &str,
            position: usize,
        ) {
            match identity {
                Some(identity) => {
                    hash.byte(1);
                    hash.u64(identity);
                }
                None => {
                    hash.byte(0);
                    hash.u64(position as u64);
                    hash.string_framed(name);
                }
            }
        }

        fn hash_retired_identities(hash: &mut wire::fnv1a::Fnv1a, retired: &[u64]) {
            hash.u64(retired.len() as u64);
            if retired.len() <= 1 || retired.is_sorted() {
                for &identity in retired {
                    hash.u64(identity);
                }
            } else {
                let mut sorted = retired.to_vec();
                sorted.sort_unstable();
                for identity in sorted {
                    hash.u64(identity);
                }
            }
        }

        let mut hash = wire::fnv1a::Fnv1a::new();
        hash.bytes(b"omega.schema.v2");
        let members = typed.data_members(data);
        let mut fields = Vec::new();
        let mut cases = Vec::new();
        let mut all_fields_identified = true;
        let mut all_cases_identified = true;
        for member in members {
            match member {
                DataMember::Field(field) => {
                    all_fields_identified &= field.identity.is_some();
                    fields.push(field);
                }
                DataMember::Variant(variant) => {
                    all_cases_identified &= variant.identity.is_some();
                    cases.push(variant);
                }
            }
        }
        if all_fields_identified
            && fields.len() > 1
            && !fields.is_sorted_by_key(|field| field.identity)
        {
            fields.sort_by_key(|field| field.identity);
        }
        if all_cases_identified && cases.len() > 1 && !cases.is_sorted_by_key(|case| case.identity)
        {
            cases.sort_by_key(|case| case.identity);
        }
        hash.u64(fields.len() as u64);
        for (position, field) in fields.iter().enumerate() {
            member_name(&mut hash, field.identity, field.name.as_str(), position);
            hash.byte(match field.relevance {
                language_core::BindingRelevance::Relevant => 0,
                language_core::BindingRelevance::Erased => 1,
            });
            hash.string_framed(typed.display_type_reference(field.type_reference).as_str());
        }
        hash.u64(cases.len() as u64);
        for (position, case) in cases.iter().enumerate() {
            member_name(&mut hash, case.identity, case.name.as_str(), position);
            let payload_rows = typed.data_payload_fields(case);
            let mut payload = Vec::with_capacity(payload_rows.len());
            let mut all_payload_identified = true;
            for field in payload_rows {
                all_payload_identified &= field.identity.is_some();
                payload.push(field);
            }
            if all_payload_identified
                && payload.len() > 1
                && !payload.is_sorted_by_key(|field| field.identity)
            {
                payload.sort_by_key(|field| field.identity);
            }
            hash.u64(payload.len() as u64);
            for (payload_position, field) in payload.iter().enumerate() {
                member_name(
                    &mut hash,
                    field.identity,
                    field.name.as_str(),
                    payload_position,
                );
                hash.byte(match field.relevance {
                    language_core::BindingRelevance::Relevant => 0,
                    language_core::BindingRelevance::Erased => 1,
                });
                hash.string_framed(typed.display_type_reference(field.type_reference).as_str());
            }
            hash_retired_identities(&mut hash, &case.retired_payload_identities);
        }
        hash_retired_identities(&mut hash, &data.retired_identities);
        hash.finish().max(1)
    }
}
pub mod name {
    use std::fmt;
    use std::ops::Deref;
    use std::sync::Arc;

    #[derive(Clone, Default, Eq, record_storage::Record)]
    pub struct Identifier {
        text: IdentifierText,
    }

    #[derive(Clone, Default, PartialEq, Eq)]
    enum IdentifierText {
        #[default]
        Missing,
        Static(&'static str),
        Generated(Arc<str>),
    }

    impl record_storage::Record for IdentifierText {
        fn write(
            &self,
            output: &mut record_storage::RecordWriter,
        ) -> Result<(), record_storage::RecordError> {
            match self {
                Self::Missing => 0u8.write(output),
                Self::Static(text) => {
                    1u8.write(output)?;
                    output.sequence(text.len())?;
                    output.extend(text.as_bytes())
                }
                Self::Generated(text) => {
                    2u8.write(output)?;
                    text.write(output)
                }
            }
        }

        fn read<Context>(
            input: &mut record_storage::RecordReader<'_, Context>,
        ) -> Result<Self, record_storage::RecordError> {
            match u8::read(input)? {
                0 => Ok(Self::Missing),
                1 => {
                    let text = String::read(input)?;
                    if text.is_empty() {
                        Ok(Self::Missing)
                    } else {
                        let layout = std::alloc::Layout::array::<u8>(text.len())
                            .ok()
                            .and_then(record_storage::shared_allocation_bytes)
                            .ok_or_else(|| input.error("shared text allocation layout overflow"))?;
                        input.allocate(layout)?;
                        Ok(Self::Generated(Arc::from(text)))
                    }
                }
                2 => Ok(Self::Generated(Arc::<str>::read(input)?)),
                tag => Err(input.error(format!("invalid identifier text tag {tag}"))),
            }
        }
    }

    impl Identifier {
        pub fn generated(text: impl Into<String>) -> Self {
            let text = text.into();
            let text = if text.is_empty() {
                IdentifierText::Missing
            } else {
                IdentifierText::Generated(Arc::from(text))
            };
            Self { text }
        }

        pub fn generated_static(text: &'static str) -> Self {
            let text = if text.is_empty() {
                IdentifierText::Missing
            } else {
                IdentifierText::Static(text)
            };
            Self { text }
        }

        pub fn from_shared(text: Arc<str>) -> Self {
            let text = if text.is_empty() {
                IdentifierText::Missing
            } else {
                IdentifierText::Generated(text)
            };
            Self { text }
        }

        #[inline]
        pub fn as_str(&self) -> &str {
            match &self.text {
                IdentifierText::Missing => "",
                IdentifierText::Static(text) => text,
                IdentifierText::Generated(text) => text.as_ref(),
            }
        }

        pub fn is_self_receiver(&self) -> bool {
            language_core::is_self_receiver(self.as_str())
        }

        pub fn is_reserved_result(&self) -> bool {
            language_core::is_reserved_result(self.as_str())
        }
    }

    impl From<&str> for Identifier {
        fn from(text: &str) -> Self {
            let text = if text.is_empty() {
                IdentifierText::Missing
            } else {
                IdentifierText::Generated(Arc::from(text))
            };
            Self { text }
        }
    }

    impl Deref for Identifier {
        type Target = str;

        fn deref(&self) -> &Self::Target {
            self.as_str()
        }
    }

    impl fmt::Display for Identifier {
        fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
            formatter.write_str(self.as_str())
        }
    }

    impl fmt::Debug for Identifier {
        fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
            fmt::Debug::fmt(self.as_str(), formatter)
        }
    }

    impl PartialEq for Identifier {
        #[inline]
        fn eq(&self, other: &Self) -> bool {
            let lhs = self.as_str();
            let rhs = other.as_str();
            (lhs.len() == rhs.len() && std::ptr::eq(lhs.as_ptr(), rhs.as_ptr())) || lhs == rhs
        }
    }

    #[cfg(test)]
    mod tests {
        use super::Identifier;

        #[test]
        fn record_round_trip_preserves_missing_static_and_generated_identifiers() {
            let samples = [
                Identifier::default(),
                Identifier::generated_static(""),
                Identifier::from(""),
                Identifier::generated_static("static_ident"),
                Identifier::from("borrowed_ident"),
                Identifier::generated("generated_ident"),
            ];
            for sample in samples {
                let encoded =
                    record_storage::encode(&sample, record_storage::RecordLimits::default())
                        .unwrap();
                let decoded: Identifier =
                    record_storage::decode(&encoded, record_storage::RecordLimits::default())
                        .unwrap();
                assert_eq!(decoded, sample);
                assert_eq!(decoded.as_str(), sample.as_str());
            }
        }
    }
}
