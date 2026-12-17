//! Decode a qualified source declaration at the text input boundary.
//! Lookup joins the alias to the importer's selected source. It must retain
//! the complete declaration unless the requested operation has a member.

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SourceLocator<'source> {
    pub alias: Option<&'source str>,
    pub declaration: &'source str,
}

impl<'source> SourceLocator<'source> {
    /// Decode a standalone file qualifier token from a segmented syntax path.
    pub fn alias_component(component: &'source str) -> Option<&'source str> {
        let alias = component.strip_prefix('|')?.strip_suffix('|')?;
        (!alias.is_empty() && !alias.contains([':', '|'])).then_some(alias)
    }

    pub fn parse(text: &'source str) -> Option<Self> {
        let valid = |component: &str| !component.is_empty() && !component.contains([':', '|']);
        let (alias, declaration) = if let Some(qualified) = text.strip_prefix('|') {
            let (alias, declaration) = qualified.split_once("|::")?;
            if !valid(alias) {
                return None;
            }
            (Some(alias), declaration)
        } else {
            (None, text)
        };
        declaration
            .split("::")
            .all(valid)
            .then_some(Self { alias, declaration })
    }

    /// Visit every owner and member in source order after validating the locator.
    pub fn components(self) -> impl Iterator<Item = &'source str> {
        self.declaration.split("::")
    }

    /// The first component in a namespace reference selects the import.
    /// All remaining components belong to the selected module.
    pub fn namespace(self) -> Option<(&'source str, &'source str)> {
        self.declaration.split_once("::")
    }

    pub fn terminal(self) -> &'source str {
        self.member().map_or(self.declaration, |(_, member)| member)
    }

    /// Keep the import on the owner when resolving a member through its
    /// declaring trait, including for file-qualified references.
    pub fn qualified_member(text: &'source str) -> Option<(&'source str, &'source str)> {
        Self::parse(text)?.member()?;
        text.rsplit_once("::")
    }

    pub fn member(self) -> Option<(Self, &'source str)> {
        let (declaration, member) = self.declaration.rsplit_once("::")?;
        Some((
            Self {
                declaration,
                ..self
            },
            member,
        ))
    }

    pub fn direct_member(self) -> Option<(&'source str, &'source str)> {
        let (owner, member) = self.member()?;
        owner
            .member()
            .is_none()
            .then_some((owner.declaration, member))
    }
}

/// A catalog requirement may have a namespace-qualified owner. Its entire
/// owner participates in the identity even if another service has the same name.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct RequirementName<'source> {
    pub owner: &'source str,
    pub method: &'source str,
}

impl<'source> RequirementName<'source> {
    pub fn parse(spelling: &'source str) -> Option<Self> {
        let path = SourceLocator::parse(spelling)?;
        if path.alias.is_some() {
            return None;
        }
        let (owner, method) = path.member()?;
        Some(Self {
            owner: owner.declaration,
            method,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::SourceLocator;

    #[test]
    fn qualified_names_retain_each_owner_and_reject_empty_components() {
        let path = SourceLocator::parse("|api|::Query::invoke::table").unwrap();
        assert_eq!(path.alias, Some("api"));
        assert_eq!(path.namespace(), Some(("Query", "invoke::table")));
        assert_eq!(path.terminal(), "table");
        assert_eq!(SourceLocator::qualified_member("|api|::Query"), None);
        assert_eq!(
            SourceLocator::qualified_member("|api|::Query::invoke"),
            Some(("|api|::Query", "invoke"))
        );
        assert_eq!(path.direct_member(), None);
        let (method, formal) = path.member().unwrap();
        assert_eq!(formal, "table");
        assert_eq!(method.direct_member(), Some(("Query", "invoke")));
        for invalid in [
            "",
            "||::T",
            "|api|::",
            "|a|::|b|::T",
            "T::::member",
            "T:",
            "::T",
        ] {
            assert!(SourceLocator::parse(invalid).is_none(), "{invalid}");
        }
    }
}
