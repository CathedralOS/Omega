//! Canonical per-axis ceiling state for callable contracts
//! (`wiki/spec/language/effects.md#open-callable-contracts`).
//!
//! Requirements, trait members, callable types, and machine-shaped logical
//! hypotheses all share this single representation. Omitted `reaches` and
//! omitted `crashes` are `Open`; an explicit clause (including `reaches none`
//! or `crashes none`) is `Closed`. Closed positions (runtime callable types
//! and boundary requirements) reject any open axis using one check.

/// Whether a callable contract authored an explicit `reaches` ceiling
/// (`reaches none`, `reaches Service + ...`, or `reaches <= Bound`) or left
/// service reach open for a compile-time selection.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default, Hash, record_storage::Record)]
pub enum ReachAxis {
    #[default]
    Open,
    Closed,
}

impl ReachAxis {
    pub const fn is_open(self) -> bool {
        matches!(self, Self::Open)
    }

    pub const fn is_closed(self) -> bool {
        matches!(self, Self::Closed)
    }
}

/// The explicit crash ceiling authored on a closed crash axis.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, record_storage::Record)]
pub enum CrashClauseBound {
    /// Explicit `crashes none`: promises no crash route of any cause.
    None,
    /// One or more explicit `crashes Cause` route clauses in the contract list.
    Routes,
}

/// Whether a callable contract authored an explicit `crashes` ceiling
/// (`crashes none` or one or more `crashes Cause` routes) or left crashes open
/// for a compile-time selection.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default, Hash, record_storage::Record)]
pub enum CrashAxis {
    #[default]
    Open,
    Closed(CrashClauseBound),
}

impl CrashAxis {
    pub const fn is_open(self) -> bool {
        matches!(self, Self::Open)
    }

    pub const fn is_closed(self) -> bool {
        matches!(self, Self::Closed(_))
    }

    pub const fn declares_no_crash_route(self) -> bool {
        matches!(self, Self::Closed(CrashClauseBound::None))
    }

    pub const fn has_crash_routes(self) -> bool {
        matches!(self, Self::Closed(CrashClauseBound::Routes))
    }
}

/// Which open axis prevented a callable contract from occupying a closed
/// position (a runtime callable type or a boundary requirement).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum OpenContractAxis {
    Reaches,
    Crashes,
}

impl OpenContractAxis {
    pub const fn clause_name(self) -> &'static str {
        match self {
            Self::Reaches => "reaches",
            Self::Crashes => "crashes",
        }
    }

    pub const fn empty_clause(self) -> &'static str {
        match self {
            Self::Reaches => "reaches none",
            Self::Crashes => "crashes none",
        }
    }

    /// Standard refusal message for a closed position (`"runtime callable"` or
    /// `"boundary requirement"`).
    pub fn closed_position_message(self, position: &str) -> String {
        match self {
            Self::Reaches => format!(
                "{position} has an open service ceiling; write `reaches none` for empty reach or name the permitted services"
            ),
            Self::Crashes => format!(
                "{position} has an open crash ceiling; write `crashes none` when it has no crash route or name each `crashes Cause` route"
            ),
        }
    }
}

/// Unified per-axis openness for the `reaches` and `crashes` clauses of a
/// callable contract.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default, Hash, record_storage::Record)]
pub struct CallableContractAxes {
    pub reaches: ReachAxis,
    pub crashes: CrashAxis,
}

impl CallableContractAxes {
    pub const OPEN: Self = Self {
        reaches: ReachAxis::Open,
        crashes: CrashAxis::Open,
    };

    pub const CLOSED_NONE: Self = Self {
        reaches: ReachAxis::Closed,
        crashes: CrashAxis::Closed(CrashClauseBound::None),
    };

    /// Construct canonical axes from the authored header clauses, rejecting
    /// headers that mix `crashes none` with a `crashes Cause` route.
    pub const fn from_clauses(
        has_reaches_clause: bool,
        declares_no_crash_route: bool,
        has_crash_routes: bool,
    ) -> Result<Self, &'static str> {
        if declares_no_crash_route && has_crash_routes {
            return Err("`crashes none` cannot share a header with a `crashes Cause` route");
        }
        let reaches = if has_reaches_clause {
            ReachAxis::Closed
        } else {
            ReachAxis::Open
        };
        let crashes = if declares_no_crash_route {
            CrashAxis::Closed(CrashClauseBound::None)
        } else if has_crash_routes {
            CrashAxis::Closed(CrashClauseBound::Routes)
        } else {
            CrashAxis::Open
        };
        Ok(Self { reaches, crashes })
    }

    /// Require both `reaches` and `crashes` to be explicitly closed.
    pub const fn require_closed(self) -> Result<(), OpenContractAxis> {
        if self.reaches.is_open() {
            return Err(OpenContractAxis::Reaches);
        }
        if self.crashes.is_open() {
            return Err(OpenContractAxis::Crashes);
        }
        Ok(())
    }

    pub const fn is_closed(self) -> bool {
        self.reaches.is_closed() && self.crashes.is_closed()
    }

    pub const fn declares_no_crash_route(self) -> bool {
        self.crashes.declares_no_crash_route()
    }

    pub const fn has_crash_routes(self) -> bool {
        self.crashes.has_crash_routes()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn default_axes_are_open_and_require_closed_reports_each_missing_clause() {
        assert_eq!(CallableContractAxes::default(), CallableContractAxes::OPEN);
        assert_eq!(
            CallableContractAxes::OPEN.require_closed(),
            Err(OpenContractAxis::Reaches)
        );
        let reach_only = CallableContractAxes::from_clauses(true, false, false).unwrap();
        assert_eq!(reach_only.require_closed(), Err(OpenContractAxis::Crashes));
        let crash_only = CallableContractAxes::from_clauses(false, true, false).unwrap();
        assert_eq!(crash_only.require_closed(), Err(OpenContractAxis::Reaches));
        assert!(CallableContractAxes::CLOSED_NONE.require_closed().is_ok());
        assert!(
            CallableContractAxes::from_clauses(true, false, true)
                .unwrap()
                .require_closed()
                .is_ok()
        );
        assert!(CallableContractAxes::from_clauses(true, true, true).is_err());
    }

    #[test]
    fn closed_position_messages_name_the_empty_clause_suggestion() {
        let reach = OpenContractAxis::Reaches.closed_position_message("runtime callable");
        assert!(reach.contains("open service ceiling") && reach.contains("reaches none"));
        let crash = OpenContractAxis::Crashes.closed_position_message("boundary requirement");
        assert!(crash.contains("open crash ceiling") && crash.contains("crashes none"));
    }
}
