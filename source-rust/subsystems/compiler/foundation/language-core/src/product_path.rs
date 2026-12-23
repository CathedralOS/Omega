// We decode qualified source declarations at the text input boundary into a
// validated, zero-copy `SourceLocator` (`|alias|::Owner::member` or
// `Owner::member`) or an unaliased `RequirementName` (`owner::method`).
// Parsing splits off an optional `|alias|::` file qualifier first, then checks
// that every `::`-separated component is non-empty and free of `:` and `|`.
// Lookup joins the alias to the importer's selected source while retaining the
// complete declaration path unless a caller explicitly peels a trailing member.

// We only validate lexical path structure and slice components here; resolving
// aliases against an importer's module table or checking declaration existence
// belongs to symbol resolution.

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SourceLocator<'source> {
    pub alias: Option<&'source str>, // File qualifier stripped of enclosing `|...|`; non-empty and free of `:`/`|`.
    pub declaration: &'source str, // One or more `::`-separated valid components, never starting or ending with `::`.
}

impl<'source> SourceLocator<'source> {
    /// Decode a standalone file qualifier token from a segmented syntax path.
    pub fn alias_component(component: &'source str) -> Option<&'source str> {
        let alias = component.strip_prefix('|')?.strip_suffix('|')?;
        (!alias.is_empty() && !alias.contains([':', '|'])).then_some(alias)
    }

    #[inline]
    pub fn has_colon_or_pipe(bytes: &[u8]) -> bool {
        const COLON_MASK: u64 = 0x3a3a_3a3a_3a3a_3a3a;
        const PIPE_MASK: u64 = 0x7c7c_7c7c_7c7c_7c7c;
        const LO_ONES: u64 = 0x0101_0101_0101_0101;
        const HI_BITS: u64 = 0x8080_8080_8080_8080;

        let mut rest = bytes;
        while rest.len() >= 8 {
            let word = u64::from_ne_bytes([
                rest[0], rest[1], rest[2], rest[3], rest[4], rest[5], rest[6], rest[7],
            ]);
            let colons = word ^ COLON_MASK;
            let pipes = word ^ PIPE_MASK;
            let hit = ((colons.wrapping_sub(LO_ONES) & !colons)
                | (pipes.wrapping_sub(LO_ONES) & !pipes))
                & HI_BITS;
            if hit != 0 {
                return true;
            }
            rest = &rest[8..];
        }
        for &byte in rest {
            if byte == b':' || byte == b'|' {
                return true;
            }
        }
        false
    }

    #[inline]
    pub fn parse(text: &'source str) -> Option<Self> {
        let bytes = text.as_bytes();
        if bytes.is_empty() {
            return None;
        }
        if !Self::has_colon_or_pipe(bytes) {
            return Some(Self {
                alias: None,
                declaration: text,
            });
        }
        Self::parse_qualified(text)
    }

    #[inline(never)]
    fn parse_qualified(text: &'source str) -> Option<Self> {
        let valid = |component: &str| {
            !component.is_empty() && !Self::has_colon_or_pipe(component.as_bytes())
        };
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
    pub owner: &'source str, // Full namespace-qualified owner before the final `::` (no file alias).
    pub method: &'source str, // Terminal member component after the final `::`.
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
