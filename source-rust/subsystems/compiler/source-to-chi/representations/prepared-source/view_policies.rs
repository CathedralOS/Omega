#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PolicyRegion {
    Subject,
    Field { owner: u32, field: Box<str> },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AccessPolicyPlan<Operand> {
    pub issuance: Issuance<Operand>,
    pub readers: Vec<(PolicyRegion, Vec<Operand>)>,
    pub writers: Vec<(PolicyRegion, Vec<Operand>)>,
    pub consumers: Vec<Vec<Operand>>,
    pub auto_cleanup: Option<Operand>,
    pub observations: Vec<(
        PolicyRegion,
        Option<(
            access_vocabulary::ObservationDemand,
            access_vocabulary::AccessExposure,
        )>,
    )>,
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
            consumers: self
                .consumers
                .iter()
                .map(|values| operands(values))
                .collect::<Option<Vec<_>>>()?,
            auto_cleanup: match &self.auto_cleanup {
                Some(value) => Some(convert(value)?),
                None => None,
            },
            observations: self.observations.clone(),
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
