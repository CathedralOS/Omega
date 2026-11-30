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
    use std::borrow::Cow;
    use std::fmt;
    use std::ops::Deref;
    use std::sync::Arc;

    #[derive(Clone, Default, Eq, record_storage::Record)]
    pub struct Identifier {
        text: IdentifierText,
    }

    #[derive(Clone, Default, PartialEq, Eq, record_storage::Record)]
    enum IdentifierText {
        #[default]
        Missing,
        Static(Cow<'static, str>),
        Generated(Arc<str>),
    }

    impl Identifier {
        pub fn generated(text: impl Into<String>) -> Self {
            Self {
                text: IdentifierText::Generated(Arc::from(text.into().into_boxed_str())),
            }
        }

        pub fn generated_static(text: &'static str) -> Self {
            Self {
                text: IdentifierText::Static(Cow::Borrowed(text)),
            }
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
            Self::generated(text)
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
}
