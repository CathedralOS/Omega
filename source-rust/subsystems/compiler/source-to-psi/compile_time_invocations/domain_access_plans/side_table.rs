//! Side-table domain access-plan discovery and returned-plan decoding over frozen
//! `(&SyntaxTrees, &DenseSyntaxIndex, &ResolvedSideTable, &TypedSideTable, &PreparedSideTable)`.
//!
//! Shares the `BuildTimeValue` field readers in `returned_plan.rs` without
//! touching `TypedTrees`.

use syntax_trees::item::Item;
use typed_trees::side_table::TypeId;

use super::returned_plan;
use crate::compile_time_invocations::BuildTimeValue;
use crate::compile_time_invocations::side_table::SideTableContext;

/// One policy-governed `Item::Domain` discovered directly from additive side-tables.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SideTableDomainAccessDemand {
    pub domain_symbol_id: u32,
    pub domain_name: String,
    pub target_type: Option<TypeId>,
    pub policy_name: String,
    pub has_provider_binding: bool,
}

/// Decoded issuance authority of a domain access plan.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SideTableIssuanceRule {
    Unrestricted,
    Only { route_count: usize },
}

/// Decoded domain access plan validated from a policy's returned [`BuildTimeValue`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SideTableDomainAccessPlan {
    pub domain_symbol_id: u32,
    pub issuance: SideTableIssuanceRule,
    pub allows_direct_read: bool,
    pub allows_direct_write: bool,
}

/// Discovers all policy-governed `Item::Domain` declarations directly from
/// additive side-tables without reading `TypedTrees`.
pub fn discover_domain_access_plans_from_side_tables(
    context: &SideTableContext<'_>,
) -> Vec<SideTableDomainAccessDemand> {
    let mut demands = Vec::new();
    for &item_handle in &context.syntax.roots.items {
        let Item::Domain(domain) = context.syntax.items.item(item_handle) else {
            continue;
        };
        let Some(policy) = domain.access_policy.as_deref() else {
            continue;
        };
        let Some(symbol) = context
            .resolved
            .item_symbol(context.dense_index, item_handle)
        else {
            continue;
        };
        let domain_symbol_id = symbol.raw();
        let target_type = context
            .dense_index
            .type_reference_slot(domain.target_type)
            .and_then(|slot| context.typed.type_reference_type(slot));
        let policy_name = policy
            .selected_name(context.syntax)
            .map(|identifier| identifier.as_str(context.syntax).to_owned())
            .unwrap_or_default();
        let has_provider_binding = context
            .prepared
            .provider_binding(domain_symbol_id, None)
            .is_some();

        demands.push(SideTableDomainAccessDemand {
            domain_symbol_id,
            domain_name: domain.name.as_str(context.syntax).to_owned(),
            target_type,
            policy_name,
            has_provider_binding,
        });
    }
    demands.sort_unstable_by_key(|demand| demand.domain_symbol_id);
    demands
}

/// Decodes a returned domain access-plan [`BuildTimeValue`] using the shared
/// record/case readers from `returned_plan.rs` with zero `TypedTrees` reads.
pub fn decode_returned_access_plan_from_side_tables(
    domain_symbol_id: u32,
    result: &BuildTimeValue,
) -> Result<SideTableDomainAccessPlan, String> {
    let [issuance_val, direct_read_val, direct_write_val] = returned_plan::record_fields(
        result,
        ["issuance", "allows_direct_read", "allows_direct_write"],
    )?;
    let (variant, payload) = returned_plan::case(issuance_val)?;
    let issuance = match variant.rsplit("::").next().unwrap_or(variant) {
        "Unrestricted" => {
            if !payload.is_empty() {
                return Err("Unrestricted issuance carries no payload".into());
            }
            SideTableIssuanceRule::Unrestricted
        }
        "Only" => {
            let [(_, routes_val)] = payload else {
                return Err("Only issuance requires a routes payload".into());
            };
            let routes = returned_plan::array(routes_val)?;
            SideTableIssuanceRule::Only {
                route_count: routes.len(),
            }
        }
        other => {
            return Err(format!("unknown domain issuance variant `{other}`"));
        }
    };
    let allows_direct_read = returned_plan::boolean(direct_read_val)?;
    let allows_direct_write = returned_plan::boolean(direct_write_val)?;
    Ok(SideTableDomainAccessPlan {
        domain_symbol_id,
        issuance,
        allows_direct_read,
        allows_direct_write,
    })
}
