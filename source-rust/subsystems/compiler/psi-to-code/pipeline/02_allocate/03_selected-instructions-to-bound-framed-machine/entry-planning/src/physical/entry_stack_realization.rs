// External-entry stack composition, `EntryStack::ProviderSelected` per-context
// domain resolution, and foreign callback entry stack preflight / switch
// decisions mirroring Pure-Omega `entry_stack_realization.omg` (PR #27742) and
// `wiki/spec/resources/entry_stacks.md:9-78`.

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum EntryStackEpochStage {
    Enter,
    Body,
    Exit,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum EntryStackNesting {
    Masked,
    Bounded { max_depth: u32 },
    Unbounded,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum EntryStackProvenance {
    Architectural,
    Generated,
    OpaqueAdmitted,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum EntryStackDomainRef {
    InterruptedRelative,
    Absolute(u32),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DomainOccupancy {
    pub domain: EntryStackDomainRef,
    pub live_bytes: u64,
    pub align_bytes: u64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct StackEpoch {
    pub context_index: u32,
    pub stage: EntryStackEpochStage,
    pub active_domain: EntryStackDomainRef,
    pub nesting: EntryStackNesting,
    pub provenance: EntryStackProvenance,
    pub occupancy_start: usize,
    pub occupancy_len: usize,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum EntryStackRealizationError {
    EmptyOrInvalidCapacity,
    UnknownContext,
    BadBodyEpochCount,
    UnresolvedDomain,
    ZeroNestDepth,
    UnboundedNesting,
    ArithmeticOverflow,
    IncompleteOpaqueRoster,
    DispositionMismatch,
    InvalidAlignment,
    ConditionalWithoutArrivalRule,
    InsufficientOwnedStack,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EntryStackRealizationSummary {
    pub context_count: u32,
    pub domain_count: u32,
    pub saw_opaque_provenance: bool,
    pub domain_max_bytes: std::sync::Arc<[u64]>,
    pub max_total_demand: u64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ProviderDomainChoice {
    Interrupted,
    Provisioned(u32),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ProviderContextChoice {
    pub disposition: calling_conventions::EntryStack,
    pub choice: ProviderDomainChoice,
    pub has_target_arrival_rule: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProviderResolution {
    pub resolved_domains: std::sync::Arc<[u32]>,
    pub all_same_domain: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ForeignCallbackStackMode {
    Contained,
    Preflight { provider_remaining_bytes: u64 },
    SwitchOwned { owned_stack_bytes: u64 },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ForeignCallbackStackOutcome {
    ContinueOnProvider,
    FitOnProvider,
    Unavailable,
    SwitchToOwned,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ForeignCallbackStackDecision {
    pub outcome: ForeignCallbackStackOutcome,
    pub required_bytes: u64,
    pub adds_source_crash_cause: bool,
}

fn align_up_checked(value: u64, alignment: u64) -> Result<u64, EntryStackRealizationError> {
    if alignment == 0 || !alignment.is_power_of_two() {
        return Err(EntryStackRealizationError::InvalidAlignment);
    }
    let mask = alignment - 1;
    value
        .checked_add(mask)
        .map(|rounded| rounded & !mask)
        .ok_or(EntryStackRealizationError::ArithmeticOverflow)
}

fn resolve_domain_ref(
    domain_ref: EntryStackDomainRef,
    domain_count: u32,
    parent_active_domain: Option<u32>,
) -> Result<u32, EntryStackRealizationError> {
    let resolved = match domain_ref {
        EntryStackDomainRef::InterruptedRelative => {
            parent_active_domain.ok_or(EntryStackRealizationError::UnresolvedDomain)?
        }
        EntryStackDomainRef::Absolute(domain_id) => domain_id,
    };
    if resolved >= domain_count {
        return Err(EntryStackRealizationError::UnresolvedDomain);
    }
    Ok(resolved)
}

/// Composes a finite complete set of arrival contexts and ordered stack epochs
/// into per-domain worst-case stack demands.
pub fn compose_entry_stack_realization(
    context_count: u32,
    domain_count: u32,
    opaque_roster_count: u32,
    parent_active_domain: Option<u32>,
    body_wcsu_bytes: u64,
    epochs: &[StackEpoch],
    occupancies: &[DomainOccupancy],
) -> Result<EntryStackRealizationSummary, EntryStackRealizationError> {
    if context_count == 0 || domain_count == 0 || epochs.is_empty() {
        return Err(EntryStackRealizationError::EmptyOrInvalidCapacity);
    }
    let mut body_counts = vec![0u32; context_count as usize];
    let mut domain_max_bytes = vec![0u64; domain_count as usize];
    let mut epoch_domain_sum = vec![0u64; domain_count as usize];
    let mut saw_opaque_provenance = false;

    for epoch in epochs {
        if epoch.context_index >= context_count {
            return Err(EntryStackRealizationError::UnknownContext);
        }
        let active_domain =
            resolve_domain_ref(epoch.active_domain, domain_count, parent_active_domain)?;
        let nesting_multiplier = match epoch.nesting {
            EntryStackNesting::Masked => 1u64,
            EntryStackNesting::Bounded { max_depth: 0 } => {
                return Err(EntryStackRealizationError::ZeroNestDepth);
            }
            EntryStackNesting::Bounded { max_depth } => u64::from(max_depth),
            EntryStackNesting::Unbounded => {
                return Err(EntryStackRealizationError::UnboundedNesting);
            }
        };
        match epoch.provenance {
            EntryStackProvenance::Architectural | EntryStackProvenance::Generated => {}
            EntryStackProvenance::OpaqueAdmitted => {
                saw_opaque_provenance = true;
            }
        }
        let occupancy_end = epoch
            .occupancy_start
            .checked_add(epoch.occupancy_len)
            .filter(|end| *end <= occupancies.len())
            .ok_or(EntryStackRealizationError::EmptyOrInvalidCapacity)?;

        epoch_domain_sum.fill(0);
        for occupancy in &occupancies[epoch.occupancy_start..occupancy_end] {
            let domain_id =
                resolve_domain_ref(occupancy.domain, domain_count, parent_active_domain)?;
            let domain_slot = &mut epoch_domain_sum[domain_id as usize];
            let aligned_base = align_up_checked(*domain_slot, occupancy.align_bytes)?;
            *domain_slot = aligned_base
                .checked_add(occupancy.live_bytes)
                .ok_or(EntryStackRealizationError::ArithmeticOverflow)?;
        }

        let is_body = match epoch.stage {
            EntryStackEpochStage::Body => {
                let count_slot = &mut body_counts[epoch.context_index as usize];
                *count_slot = count_slot
                    .checked_add(1)
                    .ok_or(EntryStackRealizationError::BadBodyEpochCount)?;
                true
            }
            EntryStackEpochStage::Enter | EntryStackEpochStage::Exit => false,
        };

        for domain_index in 0..(domain_count as usize) {
            let base_bytes = epoch_domain_sum[domain_index];
            let with_body = if is_body && domain_index == active_domain as usize {
                base_bytes
                    .checked_add(body_wcsu_bytes)
                    .ok_or(EntryStackRealizationError::ArithmeticOverflow)?
            } else {
                base_bytes
            };
            let scaled = with_body
                .checked_mul(nesting_multiplier)
                .ok_or(EntryStackRealizationError::ArithmeticOverflow)?;
            if scaled > domain_max_bytes[domain_index] {
                domain_max_bytes[domain_index] = scaled;
            }
        }
    }

    if body_counts.iter().any(|count| *count != 1) {
        return Err(EntryStackRealizationError::BadBodyEpochCount);
    }
    if saw_opaque_provenance && opaque_roster_count != context_count {
        return Err(EntryStackRealizationError::IncompleteOpaqueRoster);
    }
    let max_total_demand = domain_max_bytes.iter().copied().max().unwrap_or(0);
    Ok(EntryStackRealizationSummary {
        context_count,
        domain_count,
        saw_opaque_provenance,
        domain_max_bytes: domain_max_bytes.into(),
        max_total_demand,
    })
}

/// Validates and resolves `EntryStack` dispositions (including per-context
/// `EntryStack::ProviderSelected`) across every admissible arrival context.
pub fn resolve_provider_selected_domains(
    declared_disposition: calling_conventions::EntryStack,
    parent_active_domain: Option<u32>,
    provisioned_domain_count: u32,
    choices: &[ProviderContextChoice],
) -> Result<ProviderResolution, EntryStackRealizationError> {
    if choices.is_empty() {
        return Err(EntryStackRealizationError::DispositionMismatch);
    }
    let mut resolved_domains = Vec::with_capacity(choices.len());
    let mut first_domain: Option<u32> = None;
    let mut all_same_domain = true;

    for choice in choices {
        if choice.disposition != declared_disposition {
            return Err(EntryStackRealizationError::DispositionMismatch);
        }
        let resolved = match choice.choice {
            ProviderDomainChoice::Interrupted => {
                parent_active_domain.ok_or(EntryStackRealizationError::UnresolvedDomain)?
            }
            ProviderDomainChoice::Provisioned(domain_id) => {
                if domain_id >= provisioned_domain_count {
                    return Err(EntryStackRealizationError::UnresolvedDomain);
                }
                domain_id
            }
        };
        if let Some(expected_first) = first_domain {
            if resolved != expected_first {
                all_same_domain = false;
            }
        } else {
            first_domain = Some(resolved);
        }
        if !all_same_domain && !choice.has_target_arrival_rule {
            return Err(EntryStackRealizationError::ConditionalWithoutArrivalRule);
        }
        resolved_domains.push(resolved);
    }
    Ok(ProviderResolution {
        resolved_domains: resolved_domains.into(),
        all_same_domain,
    })
}

/// Plans foreign callback entry stack disposition (`Contained`, `Preflight`, or
/// `SwitchOwned`) without adding a source crash cause on preflight shortfall.
pub fn plan_foreign_callback_entry_stack(
    mode: ForeignCallbackStackMode,
    body_wcsu_bytes: u64,
    entry_unwind_margin_bytes: u64,
) -> Result<ForeignCallbackStackDecision, EntryStackRealizationError> {
    let required_bytes = body_wcsu_bytes
        .checked_add(entry_unwind_margin_bytes)
        .ok_or(EntryStackRealizationError::ArithmeticOverflow)?;
    let outcome = match mode {
        ForeignCallbackStackMode::Contained => ForeignCallbackStackOutcome::ContinueOnProvider,
        ForeignCallbackStackMode::Preflight {
            provider_remaining_bytes,
        } => {
            if provider_remaining_bytes >= required_bytes {
                ForeignCallbackStackOutcome::FitOnProvider
            } else {
                ForeignCallbackStackOutcome::Unavailable
            }
        }
        ForeignCallbackStackMode::SwitchOwned { owned_stack_bytes } => {
            if owned_stack_bytes >= required_bytes {
                ForeignCallbackStackOutcome::SwitchToOwned
            } else {
                return Err(EntryStackRealizationError::InsufficientOwnedStack);
            }
        }
    };
    Ok(ForeignCallbackStackDecision {
        outcome,
        required_bytes,
        adds_source_crash_cause: false,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use calling_conventions::EntryStack;

    #[test]
    fn compose_realization_tracks_alignment_body_domain_and_nesting() {
        let epochs = [
            StackEpoch {
                context_index: 0,
                stage: EntryStackEpochStage::Enter,
                active_domain: EntryStackDomainRef::InterruptedRelative,
                nesting: EntryStackNesting::Masked,
                provenance: EntryStackProvenance::Architectural,
                occupancy_start: 0,
                occupancy_len: 2,
            },
            StackEpoch {
                context_index: 0,
                stage: EntryStackEpochStage::Body,
                active_domain: EntryStackDomainRef::Absolute(1),
                nesting: EntryStackNesting::Bounded { max_depth: 2 },
                provenance: EntryStackProvenance::Generated,
                occupancy_start: 2,
                occupancy_len: 1,
            },
        ];
        let occupancies = [
            DomainOccupancy {
                domain: EntryStackDomainRef::InterruptedRelative,
                live_bytes: 24,
                align_bytes: 8,
            },
            DomainOccupancy {
                domain: EntryStackDomainRef::InterruptedRelative,
                live_bytes: 16,
                align_bytes: 16,
            },
            DomainOccupancy {
                domain: EntryStackDomainRef::Absolute(1),
                live_bytes: 32,
                align_bytes: 16,
            },
        ];
        let summary =
            compose_entry_stack_realization(1, 2, 0, Some(0), 128, &epochs, &occupancies).unwrap();
        // Domain 0: align_up(24, 16) + 16 = 48.
        // Domain 1: (32 + 128 body) * 2 = 320.
        assert_eq!(summary.domain_max_bytes.as_ref(), &[48, 320][..]);
        assert_eq!(summary.max_total_demand, 320);
        assert!(!summary.saw_opaque_provenance);
    }

    #[test]
    fn compose_realization_rejects_bad_nesting_body_count_opaque_roster_and_overflow() {
        let base_epoch = StackEpoch {
            context_index: 0,
            stage: EntryStackEpochStage::Body,
            active_domain: EntryStackDomainRef::Absolute(0),
            nesting: EntryStackNesting::Bounded { max_depth: 0 },
            provenance: EntryStackProvenance::Generated,
            occupancy_start: 0,
            occupancy_len: 0,
        };
        assert_eq!(
            compose_entry_stack_realization(1, 1, 0, None, 64, &[base_epoch], &[]),
            Err(EntryStackRealizationError::ZeroNestDepth)
        );
        let unbounded = StackEpoch {
            nesting: EntryStackNesting::Unbounded,
            ..base_epoch
        };
        assert_eq!(
            compose_entry_stack_realization(1, 1, 0, None, 64, &[unbounded], &[]),
            Err(EntryStackRealizationError::UnboundedNesting)
        );
        let opaque = StackEpoch {
            nesting: EntryStackNesting::Masked,
            provenance: EntryStackProvenance::OpaqueAdmitted,
            ..base_epoch
        };
        assert_eq!(
            compose_entry_stack_realization(2, 1, 1, None, 64, &[opaque, opaque], &[]),
            Err(EntryStackRealizationError::BadBodyEpochCount)
        );
        let opaque_two = [
            opaque,
            StackEpoch {
                context_index: 1,
                ..opaque
            },
        ];
        assert_eq!(
            compose_entry_stack_realization(2, 1, 1, None, 64, &opaque_two, &[]),
            Err(EntryStackRealizationError::IncompleteOpaqueRoster)
        );
        let valid_opaque = compose_entry_stack_realization(2, 1, 2, None, 64, &opaque_two, &[]);
        assert!(valid_opaque.unwrap().saw_opaque_provenance);
        let masked = StackEpoch {
            nesting: EntryStackNesting::Masked,
            provenance: EntryStackProvenance::Generated,
            ..base_epoch
        };
        let overflow_occ = [DomainOccupancy {
            domain: EntryStackDomainRef::Absolute(0),
            live_bytes: u64::MAX,
            align_bytes: 16,
        }];
        let with_occ = [StackEpoch {
            occupancy_len: 1,
            ..masked
        }];
        assert_eq!(
            compose_entry_stack_realization(1, 1, 0, None, 1, &with_occ, &overflow_occ),
            Err(EntryStackRealizationError::ArithmeticOverflow)
        );
    }

    #[test]
    fn provider_selected_resolution_and_callback_preflight() {
        let same = [
            ProviderContextChoice {
                disposition: EntryStack::ProviderSelected,
                choice: ProviderDomainChoice::Provisioned(1),
                has_target_arrival_rule: false,
            },
            ProviderContextChoice {
                disposition: EntryStack::ProviderSelected,
                choice: ProviderDomainChoice::Provisioned(1),
                has_target_arrival_rule: false,
            },
        ];
        let resolved =
            resolve_provider_selected_domains(EntryStack::ProviderSelected, Some(0), 2, &same)
                .unwrap();
        assert_eq!(resolved.resolved_domains.as_ref(), &[1, 1][..]);
        assert!(resolved.all_same_domain);

        let mixed_no_rule = [
            same[0],
            ProviderContextChoice {
                disposition: EntryStack::ProviderSelected,
                choice: ProviderDomainChoice::Interrupted,
                has_target_arrival_rule: false,
            },
        ];
        assert_eq!(
            resolve_provider_selected_domains(
                EntryStack::ProviderSelected,
                Some(0),
                2,
                &mixed_no_rule
            ),
            Err(EntryStackRealizationError::ConditionalWithoutArrivalRule)
        );

        let mixed_with_rule = [
            mixed_no_rule[0],
            ProviderContextChoice {
                has_target_arrival_rule: true,
                ..mixed_no_rule[1]
            },
        ];
        let mixed_resolved = resolve_provider_selected_domains(
            EntryStack::ProviderSelected,
            Some(0),
            2,
            &mixed_with_rule,
        )
        .unwrap();
        assert_eq!(mixed_resolved.resolved_domains.as_ref(), &[1, 0][..]);
        assert!(!mixed_resolved.all_same_domain);

        let preflight_short = plan_foreign_callback_entry_stack(
            ForeignCallbackStackMode::Preflight {
                provider_remaining_bytes: 127,
            },
            100,
            28,
        )
        .unwrap();
        assert_eq!(
            preflight_short.outcome,
            ForeignCallbackStackOutcome::Unavailable
        );
        assert_eq!(preflight_short.required_bytes, 128);
        assert!(!preflight_short.adds_source_crash_cause);

        assert_eq!(
            plan_foreign_callback_entry_stack(
                ForeignCallbackStackMode::SwitchOwned {
                    owned_stack_bytes: 127,
                },
                100,
                28,
            ),
            Err(EntryStackRealizationError::InsufficientOwnedStack)
        );
    }
}
