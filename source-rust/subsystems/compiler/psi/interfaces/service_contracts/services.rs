// Service declaration records and module-root concrete and installation-bound service reach summaries.

use crate::TerminalIdentityIndex;
use semantic_vocabulary::ServiceId;

#[derive(Debug, Clone, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct TerminalRootServiceReach {
    pub concrete: Vec<ServiceId>,
    pub installation_dependencies: Vec<InstallationReachDependency>,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct InstallationReachDependency {
    pub requirement_identity: TerminalIdentityIndex,
    pub upper_bound: Vec<ServiceId>,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ServiceDeclaration {
    pub id: ServiceId, // Module-local 1-based service identifier; rosters are sorted by this ID.
    pub identity: TerminalIdentityIndex,
    pub parents: Vec<ServiceId>,
}
