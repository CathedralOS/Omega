// `CompilerCheckSite`: `#[track_caller]` source location of an internal
// compiler custody or shape check.
//
// We store `&'static std::panic::Location<'static>` as data on stage refusal
// variants so two distinct internal checks compare unequal and callers
// inspecting an error value can read `site.location()`, `file()`, `line()`,
// and `column()` directly. `Debug` and `Display` delegate to
// `fmt_with_policy`, withholding the Rust source path unless
// `OMEGA_COMPILER_CHECK_SITES` is set in the environment.

// Unit tests for the withheld/revealed formatting contract live in
// `refusal_site_tests.rs`.

#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct CompilerCheckSite {
    location: &'static std::panic::Location<'static>, // Rust source location of the refusing check.
}

impl CompilerCheckSite {
    #[must_use]
    #[track_caller]
    pub const fn caller() -> Self {
        Self {
            location: std::panic::Location::caller(),
        }
    }

    #[must_use]
    pub const fn location(self) -> &'static std::panic::Location<'static> {
        self.location
    }

    #[must_use]
    pub const fn file(self) -> &'static str {
        self.location.file()
    }

    #[must_use]
    pub const fn line(self) -> u32 {
        self.location.line()
    }

    #[must_use]
    pub const fn column(self) -> u32 {
        self.location.column()
    }

    pub fn fmt_with_policy(
        self,
        reveal_sites: bool,
        formatter: &mut std::fmt::Formatter<'_>,
    ) -> std::fmt::Result {
        if reveal_sites {
            return write!(
                formatter,
                "{}:{}",
                self.location.file(),
                self.location.line()
            );
        }
        formatter.write_str("withheld; set OMEGA_COMPILER_CHECK_SITES to reveal it")
    }
}

fn sites_requested() -> bool {
    std::env::var_os("OMEGA_COMPILER_CHECK_SITES").is_some()
}

impl std::fmt::Debug for CompilerCheckSite {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.fmt_with_policy(sites_requested(), formatter)
    }
}

impl std::fmt::Display for CompilerCheckSite {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        std::fmt::Debug::fmt(self, formatter)
    }
}

#[cfg(test)]
#[path = "refusal_site_tests.rs"]
mod tests;
