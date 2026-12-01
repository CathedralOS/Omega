//! Lowering refusal vocabulary and deferred polymorphic callback witnesses.

use crate::publication::SourceOrigin;
use semantic_vocabulary::MachineId;
use symbols::SymbolHandle;
use terminal_check_tables::{Construct, Refusal, RefusalReason};

/// A polymorphic callback supplied to a closed specialization, deferred to its
/// own rigid witness form so type-parameter storage stays out of closed
/// executable closures.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct CallbackWitness {
    pub parameter: SymbolHandle,
    pub application: crate::source_state::static_applications::StaticMachineApplicationHandle,
    pub lexical_owner: SymbolHandle,
    pub requirement_target: Option<SymbolHandle>,
}

/// What the subset does not serve, named for the refusal. Closed: a new
/// refusal names one of these.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Unserved {
    /// A machine declaration the reader cannot lower in the requested context.
    Machine(&'static str),
    Parameter(&'static str),
    /// A type or type requirement that lowering cannot represent here.
    Type(&'static str),
    Contract(&'static str),
    Statement(&'static str),
    Expression(&'static str),
    Call(&'static str),
    Transition(&'static str),
    /// Operand or result types that do not agree.
    Typing(&'static str),
    /// A name or type the typed trees hold only as a spelling.
    Spelling(&'static str),
    /// A completion or control-flow form the route cannot judge yet.
    Completion(&'static str),
    /// A declaration the check claims and the route does not judge: a
    /// subject declaration or a Build selection of any kind other than a
    /// machine or a plain data type, or one it cannot place in a package.
    Declaration(&'static str),
}

impl Unserved {
    pub fn family(self) -> &'static str {
        match self {
            Self::Machine(_) => "machine",
            Self::Parameter(_) => "parameter",
            Self::Type(_) => "type",
            Self::Contract(_) => "contract",
            Self::Statement(_) => "statement",
            Self::Expression(_) => "expression",
            Self::Call(_) => "call",
            Self::Transition(_) => "transition",
            Self::Typing(_) => "typing",
            Self::Spelling(_) => "spelling",
            Self::Completion(_) => "completion",
            Self::Declaration(_) => "declaration",
        }
    }

    pub fn construct(self) -> &'static str {
        match self {
            Self::Machine(name)
            | Self::Parameter(name)
            | Self::Type(name)
            | Self::Contract(name)
            | Self::Statement(name)
            | Self::Expression(name)
            | Self::Call(name)
            | Self::Transition(name)
            | Self::Typing(name)
            | Self::Spelling(name)
            | Self::Completion(name)
            | Self::Declaration(name) => name,
        }
    }
}

/// An `Unsupported` refusal naming the construct. `detail` starts with
/// `<family> <construct>` so a report can count refusals by construct; that
/// is diagnostic text only and nothing in the compiler reads it back.
pub(crate) fn refuse(machine: MachineId, concerns: Construct, unserved: Unserved) -> Refusal {
    Refusal {
        reason: RefusalReason::Unsupported,
        site: terminal_check_tables::RefusalSite::Machine(machine, concerns),
        source_span: None,
        detail: format!("{} {}", unserved.family(), unserved.construct()),
        obligation: None,
    }
}

/// A `Violation` refusal: the program breaks a rule of the language at `at`,
/// and `rule` states the rule and how. The route publishes it as a rejection
/// of the program. Only for a form the specification makes an error in every
/// program: one the reader merely cannot judge is `refuse`, because a
/// rejection must never be said of a valid program.
pub(crate) fn reject(machine: MachineId, at: SourceOrigin, rule: impl Into<String>) -> Refusal {
    Refusal {
        reason: RefusalReason::Violation,
        site: terminal_check_tables::RefusalSite::Machine(machine, Construct::Machine),
        source_span: at.span(),
        detail: rule.into(),
        obligation: None,
    }
}
