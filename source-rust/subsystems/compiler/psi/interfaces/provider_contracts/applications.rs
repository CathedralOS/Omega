// Boundary operator requirements, ordered type/const applications, and per-machine operation demand queries.

use crate::TerminalIdentityIndex;
use crate::{CheckedMachineDeclaration, NominalDeclarationIdentity};
use semantic_vocabulary::OperationId;

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct BoundaryTypeIdentity(TerminalIdentityIndex);

impl BoundaryTypeIdentity {
    pub const fn new(identity: TerminalIdentityIndex) -> Self {
        Self(identity)
    }

    pub const fn identity(&self) -> TerminalIdentityIndex {
        self.0
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct BoundaryOperatorRequirement {
    declaration: NominalDeclarationIdentity,
    overload: std::sync::Arc<str>, // Always non-empty; enforced by `new`.
    package: Option<semantic_vocabulary::PackageKeyIdentity>,
}

impl BoundaryOperatorRequirement {
    pub fn new(
        declaration: NominalDeclarationIdentity,
        overload: std::sync::Arc<str>,
        package: Option<semantic_vocabulary::PackageKeyIdentity>,
    ) -> Result<Self, &'static str> {
        if overload.is_empty() {
            return Err("boundary operator overload identity is empty");
        }
        Ok(Self {
            declaration,
            overload,
            package,
        })
    }

    pub const fn declaration(&self) -> &NominalDeclarationIdentity {
        &self.declaration
    }

    pub fn overload(&self) -> &str {
        &self.overload
    }

    pub const fn package(&self) -> Option<semantic_vocabulary::PackageKeyIdentity> {
        self.package
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct BoundaryApplicationCandidate {
    pub requirement: BoundaryOperatorRequirement,
    pub application: BoundaryApplication,
    pub selection_identity: TerminalIdentityIndex,
    pub selection_package: Option<semantic_vocabulary::PackageKeyIdentity>,
    pub target: Option<std::sync::Arc<str>>,
    pub body: CheckedMachineDeclaration,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum BoundaryApplication {
    Empty,
    // Non-empty and strictly ordered with `binder_ordinal() == 0..len`; enforced by `exact`.
    Exact(Vec<BoundaryApplicationArgument>),
}

impl BoundaryApplication {
    pub fn exact(arguments: Vec<BoundaryApplicationArgument>) -> Result<Self, &'static str> {
        if arguments.is_empty() {
            return Err("nonempty boundary application has no arguments");
        }
        for (ordinal, argument) in arguments.iter().enumerate() {
            let expected = u32::try_from(ordinal)
                .map_err(|_| "boundary application exceeds the supported ordinal range")?;
            if argument.binder_ordinal() != expected {
                return Err("boundary application arguments are not in exact binder order");
            }
        }
        Ok(Self::Exact(arguments))
    }

    pub const fn arguments(&self) -> &[BoundaryApplicationArgument] {
        match self {
            Self::Empty => &[],
            Self::Exact(arguments) => arguments.as_slice(),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum BoundaryApplicationArgument {
    Type {
        binder_ordinal: u32,
        type_identity: BoundaryTypeIdentity,
    },
    Const {
        binder_ordinal: u32,
        declared_carrier: BoundaryTypeIdentity,
        value_type: std::sync::Arc<str>, // Non-empty canonical type identity; enforced by `const_argument`.
        value_encoding: std::sync::Arc<str>, // Non-empty canonical value encoding; enforced by `const_argument`.
    },
}

impl BoundaryApplicationArgument {
    pub const fn type_argument(binder_ordinal: u32, type_identity: BoundaryTypeIdentity) -> Self {
        Self::Type {
            binder_ordinal,
            type_identity,
        }
    }

    pub fn const_argument(
        binder_ordinal: u32,
        declared_carrier: BoundaryTypeIdentity,
        value_type: std::sync::Arc<str>,
        value_encoding: std::sync::Arc<str>,
    ) -> Result<Self, &'static str> {
        if value_type.is_empty() || value_encoding.is_empty() {
            return Err("boundary const application has an empty canonical value identity");
        }
        Ok(Self::Const {
            binder_ordinal,
            declared_carrier,
            value_type,
            value_encoding,
        })
    }

    pub const fn binder_ordinal(&self) -> u32 {
        match self {
            Self::Type { binder_ordinal, .. } | Self::Const { binder_ordinal, .. } => {
                *binder_ordinal
            }
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct TerminalBoundaryApplicationDemand {
    terminal_operation: OperationId,
    requirement: BoundaryOperatorRequirement,
    application: BoundaryApplication,
}

impl TerminalBoundaryApplicationDemand {
    pub const fn new(
        terminal_operation: OperationId,
        requirement: BoundaryOperatorRequirement,
        application: BoundaryApplication,
    ) -> Self {
        Self {
            terminal_operation,
            requirement,
            application,
        }
    }

    pub const fn terminal_operation(&self) -> OperationId {
        self.terminal_operation
    }

    pub const fn requirement(&self) -> &BoundaryOperatorRequirement {
        &self.requirement
    }

    pub const fn application(&self) -> &BoundaryApplication {
        &self.application
    }
}

impl crate::TerminalModule {
    /// Select the demands of the given machines. An operation in dormant code
    /// still counts when checking that each demand has exactly one owner.
    pub fn boundary_application_demands_for_machines(
        &self,
        machines: &[semantic_vocabulary::MachineId],
    ) -> Result<Vec<TerminalBoundaryApplicationDemand>, &'static str> {
        if !machines.is_sorted() {
            return Err("boundary demand machine roster is not ordered");
        }
        if self
            .interfaces
            .boundary_application_demands
            .windows(2)
            .any(|rows| rows[0].terminal_operation().get() >= rows[1].terminal_operation().get())
        {
            return Err("Terminal boundary demand catalog is not strictly ordered");
        }
        let catalog = &self.interfaces.boundary_application_demands;
        if catalog.is_empty() {
            return Ok(Vec::new());
        }
        let last_index = catalog.len() - 1;
        let min_op = catalog[0].terminal_operation().get();
        let max_op = catalog[last_index].terminal_operation().get();
        // Only operations named by a demand need an owner. Still visit every
        // machine so a duplicate in dormant code cannot satisfy the check.
        let mut owners = vec![None; catalog.len()];
        for machine in &self.machines {
            for operation in machine.operations() {
                let op_id = operation.id.get();
                if op_id < min_op || op_id > max_op {
                    continue;
                }
                let position = if op_id == min_op {
                    Some(0)
                } else if op_id == max_op {
                    Some(last_index)
                } else if last_index <= 1 {
                    None
                } else {
                    // Dense operation IDs starting at `min_op` hit directly in O(1);
                    // fall back to binary search over the interior when IDs are sparse.
                    usize::try_from(op_id - min_op)
                        .ok()
                        .filter(|&slot| {
                            catalog
                                .get(slot)
                                .is_some_and(|demand| demand.terminal_operation().get() == op_id)
                        })
                        .or_else(|| {
                            catalog[1..last_index]
                                .binary_search_by_key(&op_id, |demand| {
                                    demand.terminal_operation().get()
                                })
                                .ok()
                                .map(|offset| 1 + offset)
                        })
                };
                if let Some(position) = position
                    && owners[position].replace(machine.id).is_some()
                {
                    return Err("Terminal boundary demand has no unique operation owner");
                }
            }
        }
        let first_machine = machines.first().copied();
        let last_machine_index = machines.len().saturating_sub(1);
        let last_machine = machines.last().copied();
        let mut demands = Vec::new();
        for (demand, owner) in catalog.iter().zip(owners) {
            let owner = owner.ok_or("Terminal boundary demand has no operation owner")?;
            let in_machines = match (first_machine, last_machine) {
                (Some(first), Some(last)) => {
                    if owner < first || owner > last {
                        false
                    } else if owner == first || owner == last {
                        true
                    } else if last_machine_index <= 1 {
                        false
                    } else {
                        // MachineId is 1-based; probe its direct 0-based slot before binary search.
                        owner
                            .get()
                            .checked_sub(1)
                            .and_then(|slot| usize::try_from(slot).ok())
                            .is_some_and(|slot| machines.get(slot) == Some(&owner))
                            || machines[1..last_machine_index]
                                .binary_search(&owner)
                                .is_ok()
                    }
                }
                _ => false,
            };
            if in_machines {
                demands.push(demand.clone());
            }
        }
        Ok(demands)
    }
}
