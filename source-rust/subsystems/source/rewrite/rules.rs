//! Registered exact rewrite rules for `omega source rewrite`.

use std::fmt;

/// Exact semantic rewrite rule supported by `omega source rewrite`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum RewriteRule {
    /// Remove redundant `suspends`/`suspends?` and `blocks`/`blocks?` call-site
    /// acknowledgements when absent from the call occurrence's checked envelope.
    RedundantCallMarkers,
    /// Remove unnecessary `terminates?` clauses on private checked machine bodies
    /// that are acyclic and whose callees/binders all guarantee termination.
    RedundantTerminates,
    /// Remove unnecessary `crashes?`, `blocks?`, and `suspends?` opt-out clauses
    /// on private checked machine bodies when absent from the checked envelope.
    RedundantEffectClauses,
    /// Remove unnecessary `invokes <handler>` clauses on private checked machine
    /// bodies when `<handler>` is never synchronously invoked.
    RedundantInvokes,
}

impl RewriteRule {
    pub const ALL: &'static [Self] = &[
        Self::RedundantCallMarkers,
        Self::RedundantTerminates,
        Self::RedundantEffectClauses,
        Self::RedundantInvokes,
    ];

    pub const fn name(self) -> &'static str {
        match self {
            Self::RedundantCallMarkers => "redundant-call-markers",
            Self::RedundantTerminates => "redundant-terminates",
            Self::RedundantEffectClauses => "redundant-effect-clauses",
            Self::RedundantInvokes => "redundant-invokes",
        }
    }

    pub const fn description(self) -> &'static str {
        match self {
            Self::RedundantCallMarkers => {
                "remove redundant suspends/blocks call-site acknowledgements"
            }
            Self::RedundantTerminates => {
                "remove unnecessary terminates? clauses on private terminating machines"
            }
            Self::RedundantEffectClauses => {
                "remove unnecessary crashes?/blocks?/suspends? clauses on private machines"
            }
            Self::RedundantInvokes => "remove unnecessary invokes clauses on private machines",
        }
    }

    pub fn from_name(name: &str) -> Option<Self> {
        match name {
            "redundant-call-markers" => Some(Self::RedundantCallMarkers),
            "redundant-terminates" => Some(Self::RedundantTerminates),
            "redundant-effect-clauses" => Some(Self::RedundantEffectClauses),
            "redundant-invokes" => Some(Self::RedundantInvokes),
            _ => None,
        }
    }

    pub fn roster_help() -> String {
        let mut rule_listing = String::from("Registered rules:");
        for &rule in Self::ALL {
            rule_listing.push_str("\n  ");
            rule_listing.push_str(rule.name());
            rule_listing.push_str(" - ");
            rule_listing.push_str(rule.description());
        }
        rule_listing
    }
}

impl fmt::Display for RewriteRule {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name())
    }
}
