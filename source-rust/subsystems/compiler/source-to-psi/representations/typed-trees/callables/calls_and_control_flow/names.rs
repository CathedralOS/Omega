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

        let mut hash = wire::fnv1a::Fnv1a::new();
        hash.bytes(b"omega.schema.v2");
        let members = typed.data_members(data);
        let mut fields = members
            .iter()
            .filter_map(|member| match member {
                DataMember::Field(field) => Some(field),
                DataMember::Variant(_) => None,
            })
            .collect::<Vec<_>>();
        let mut cases = members
            .iter()
            .filter_map(|member| match member {
                DataMember::Variant(variant) => Some(variant),
                DataMember::Field(_) => None,
            })
            .collect::<Vec<_>>();
        if fields.iter().all(|field| field.identity.is_some()) {
            fields.sort_by_key(|field| field.identity);
        }
        if cases.iter().all(|case| case.identity.is_some()) {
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
            let mut payload = typed.data_payload_fields(case).iter().collect::<Vec<_>>();
            if payload.iter().all(|field| field.identity.is_some()) {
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
            let mut retired = case.retired_payload_identities.clone();
            retired.sort_unstable();
            hash.u64(retired.len() as u64);
            for identity in retired {
                hash.u64(identity);
            }
        }
        let mut retired = data.retired_identities.clone();
        retired.sort_unstable();
        hash.u64(retired.len() as u64);
        for identity in retired {
            hash.u64(identity);
        }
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
            self.as_str() == other.as_str()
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
