#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PolicyRegion {
    Subject,
    Field { owner: String, field: String },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AccessPolicyPlan<Operand> {
    pub issuance: Issuance<Operand>,
    pub readers: Vec<(PolicyRegion, Vec<Operand>)>,
    pub writers: Vec<(PolicyRegion, Vec<Operand>)>,
    pub observations: Vec<(
        PolicyRegion,
        Option<(
            access_vocabulary::ObservationDemand,
            access_vocabulary::AccessExposure,
        )>,
    )>,
    pub has_field_entries: bool,
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Issuance<Operand> {
    Unrestricted,
    Only(Vec<Operand>),
}

/// A closed policy retains only dense operand slots for route lowering.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PreparedPolicy {
    pub symbol: u32,
    pub plan: AccessPolicyPlan<u32>,
    /// Fresh unrestricted plan followed solely by explicit field observations.
    pub placed: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PreparedViewLayout {
    pub symbol: u32,
    pub schema_symbol: u32,
    pub report: layout_plans::LayoutPlanReport,
}

impl<Operand> AccessPolicyPlan<Operand> {
    pub fn map_operands<Output>(
        &self,
        convert: impl Fn(&Operand) -> Option<Output>,
    ) -> Option<AccessPolicyPlan<Output>> {
        let operands = |items: &[Operand]| items.iter().map(&convert).collect::<Option<Vec<_>>>();
        let rules = |items: &[(PolicyRegion, Vec<Operand>)]| {
            items
                .iter()
                .map(|(region, values)| Some((region.clone(), operands(values)?)))
                .collect::<Option<Vec<_>>>()
        };
        Some(AccessPolicyPlan {
            issuance: match &self.issuance {
                Issuance::Unrestricted => Issuance::Unrestricted,
                Issuance::Only(items) => Issuance::Only(operands(items)?),
            },
            readers: rules(&self.readers)?,
            writers: rules(&self.writers)?,
            observations: self.observations.clone(),
            has_field_entries: self.has_field_entries,
        })
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PreparedViewAccess {
    pub domain_symbol: u32,
    pub schema_symbol: u32,
    pub observations: Vec<PreparedObservation>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PreparedObservation {
    pub slot: u32,
    pub demand: Option<(
        access_vocabulary::ObservationDemand,
        access_vocabulary::AccessExposure,
    )>,
}
