// Closed refusal vocabulary (`Unserved`) and `refuse`/`reject` constructors
// distinguishing unsupported constructs from language-rule violations in Stage 05.

use crate::publication::SourceOrigin;
use semantic_vocabulary::MachineId;
use terminal_check_tables::{Construct, Refusal, RefusalReason};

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
    /// A completion or control-flow form the route cannot judge yet.
    Completion(&'static str),
    /// A declaration the check claims and the route does not judge: a
    /// subject declaration or a Build selection of any kind other than a
    /// machine or a plain data type, or one it cannot place in a package.
    Declaration(&'static str),
}

impl Unserved {
    pub(crate) fn at_machine(self, machine: MachineId) -> Refusal {
        refuse(machine, Construct::Machine, self)
    }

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
        detail: format!("{} {}", unserved.family(), unserved.construct()).into_boxed_str(),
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
        detail: rule.into().into_boxed_str(),
        obligation: None,
    }
}
