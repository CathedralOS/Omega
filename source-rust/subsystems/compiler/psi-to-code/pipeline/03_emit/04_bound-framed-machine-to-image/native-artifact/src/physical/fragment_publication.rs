// Support module for `physical`: binds fragment-published object custody and call plans to a validated optimized physical evidence scope.

use std::sync::Arc;

use image_emission::ObjectArtifact;

use super::ValidatedOptimizedNativePhysicalEvidenceScope;

#[derive(Debug, Clone)]
pub(super) struct FragmentPublicationBinding {
    publication: published_object::ObjectPublication, // Relocation-free object plan and placed text section.
    call_origins: Arc<machine_code::call_origins::PhysicalCallOrigins>, // Shared call-origin table; compared by pointer first.
    foreign_call_plans: Arc<machine_code::foreign_call_plans::PhysicalForeignCallPlans>, // Shared foreign-call transport plans; compared by pointer first.
}

impl FragmentPublicationBinding {
    pub(super) fn validate_object(&self, object: &ObjectArtifact) -> Result<(), &'static str> {
        // Short-circuit via `Arc::ptr_eq` when the binding shares the exact
        // tables from the object artifact, avoiding full structural equality.
        if !object.publication().same_text(&self.publication)
            || (!Arc::ptr_eq(object.call_origins(), &self.call_origins)
                && object.call_origins() != &self.call_origins)
            || (!Arc::ptr_eq(object.foreign_call_plans(), &self.foreign_call_plans)
                && object.foreign_call_plans() != &self.foreign_call_plans)
        {
            return Err(
                "fragment publication object differs from its independently admitted bytes or evidence",
            );
        }
        Ok(())
    }

    pub(super) fn foreign_call_plans(
        &self,
    ) -> &machine_code::foreign_call_plans::PhysicalForeignCallPlans {
        &self.foreign_call_plans
    }

    pub(super) fn call_origins(&self) -> &machine_code::call_origins::PhysicalCallOrigins {
        &self.call_origins
    }

    pub(super) fn replay_foreign_call_custody(
        &self,
        object: &ObjectArtifact,
    ) -> Result<(), &'static str> {
        let expected = object.foreign_calls();
        let text = self.text_section();
        let mut matches = self.foreign_call_plans.calls.len() == expected.len();
        for (index, plan) in self.foreign_call_plans.calls.iter().enumerate() {
            let placed = image_emission::place_foreign_call(plan, text).map_err(
                |_| "fragment publication foreign call custody failed physical span checks",
            )?;
            if matches && expected.get(index) != Some(&placed) {
                matches = false;
            }
        }
        if !matches {
            return Err("native physical evidence foreign calls differ from fragment projection");
        }
        Ok(())
    }

    pub(super) fn relocation_free_object(&self) -> &native_object::RelocationFreeObjectPlan {
        self.publication.object()
    }

    pub(super) fn text_section(&self) -> &machine_code::RelocationFreeTextSectionPlacement {
        self.publication.text()
    }

    pub(super) fn parallel_drop(self) {
        let Self {
            publication,
            call_origins,
            foreign_call_plans,
        } = self;
        let (contracts, object_plan, text_placement, body_evidence) = publication.into_drop_parts();
        if worker_budget::current_workers() <= 1 {
            drop(text_placement);
            drop(object_plan);
            drop(contracts);
            drop(body_evidence);
            drop(call_origins);
            drop(foreign_call_plans);
            return;
        }
        use worker_budget::prelude::*;
        worker_budget::join(
            || {
                worker_budget::join(
                    || {
                        if let Some(placement) = Arc::into_inner(text_placement) {
                            let machine_code::RelocationFreeTextSectionPlacement {
                                functions,
                                bytes,
                                resolved_internal_machine_calls,
                                unresolved_normalized_foreign_calls,
                                unresolved_image_addresses,
                                ..
                            } = placement;
                            worker_budget::join(
                                || functions.into_par_iter().for_each(drop),
                                || {
                                    drop(bytes);
                                    drop(resolved_internal_machine_calls);
                                    drop(unresolved_normalized_foreign_calls);
                                    drop(unresolved_image_addresses);
                                },
                            );
                        }
                    },
                    || {
                        if let Some(plan) = Arc::into_inner(object_plan) {
                            let native_object::RelocationFreeObjectPlan {
                                symbols,
                                normalized_imports,
                                unresolved_normalized_foreign_calls,
                                unresolved_fixed_activation_calls,
                                unresolved_image_addresses,
                                ..
                            } = plan;
                            worker_budget::join(
                                || symbols.into_par_iter().for_each(drop),
                                || {
                                    drop(normalized_imports);
                                    drop(unresolved_normalized_foreign_calls);
                                    drop(unresolved_fixed_activation_calls);
                                    drop(unresolved_image_addresses);
                                },
                            );
                        }
                    },
                );
            },
            || {
                worker_budget::join(
                    || {
                        if let Some(evidence) = Arc::into_inner(body_evidence) {
                            let (bindings, readback, installed_branches) =
                                evidence.into_drop_parts();
                            drop(bindings);
                            drop(installed_branches);
                            if let Some(readback) = Arc::into_inner(readback) {
                                let machine_code::placed_body::NativeBodyReadback {
                                    environment,
                                    instruction_effects,
                                    layout,
                                    frame,
                                    protocol,
                                    frame_application,
                                    allocation,
                                } = readback;
                                // Drop `protocol` before unwrapping `frame` because
                                // `TargetFrameProtocolEncodingPlan` shares an `Arc<TargetFrameLayoutPlan>`.
                                drop(protocol);
                                drop(environment);
                                drop(allocation);
                                worker_budget::join(
                                    || drop(instruction_effects),
                                    || {
                                        worker_budget::join(
                                            || {
                                                if let Some(resolved_layout) =
                                                    Arc::into_inner(layout)
                                                {
                                                    resolved_layout
                                                        .functions
                                                        .into_par_iter()
                                                        .for_each(drop);
                                                }
                                            },
                                            || {
                                                worker_budget::join(
                                                    || {
                                                        if let Some(frame_plan) =
                                                            Arc::into_inner(frame)
                                                        {
                                                            frame_plan
                                                                .functions
                                                                .into_par_iter()
                                                                .for_each(drop);
                                                        }
                                                    },
                                                    || {
                                                        if let Some(application) =
                                                            Arc::into_inner(frame_application)
                                                        {
                                                            let machine_code::FunctionFragmentFrameApplication {
                                                                functions,
                                                                fragments,
                                                            } = application;
                                                            worker_budget::join(
                                                                || {
                                                                    functions
                                                                        .into_par_iter()
                                                                        .for_each(drop)
                                                                },
                                                                || {
                                                                    fragments
                                                                        .functions
                                                                        .into_par_iter()
                                                                        .for_each(drop)
                                                                },
                                                            );
                                                        }
                                                    },
                                                );
                                            },
                                        );
                                    },
                                );
                            }
                        }
                    },
                    || {
                        worker_budget::join(
                            || drop(contracts),
                            || {
                                drop(call_origins);
                                drop(foreign_call_plans);
                            },
                        );
                    },
                );
            },
        );
    }
}

impl PartialEq for FragmentPublicationBinding {
    fn eq(&self, other: &Self) -> bool {
        self.publication.same_text(&other.publication)
            && (Arc::ptr_eq(&self.call_origins, &other.call_origins)
                || self.call_origins == other.call_origins)
            && (Arc::ptr_eq(&self.foreign_call_plans, &other.foreign_call_plans)
                || self.foreign_call_plans == other.foreign_call_plans)
    }
}

impl Eq for FragmentPublicationBinding {}

pub(crate) fn derive_scope(
    coverage: &boundary_applications::TerminalBoundaryApplicationCoverage,
    coverage_identity: [u8; 32],
    object: &ObjectArtifact,
) -> Result<ValidatedOptimizedNativePhysicalEvidenceScope, &'static str> {
    let publication = object.publication();
    if object.call_origins().psi != publication.text().psi
        || object.foreign_call_plans().psi != publication.text().psi
        || object.call_origins().target != publication.text().target
        || object.foreign_call_plans().target != publication.text().target
        || object.call_origins().physical_identity != object.foreign_call_plans().physical_identity
    {
        return Err("physical call plans are detached from the published program and target");
    }
    let facts = object.emission_facts();
    let final_plan = &facts.program;
    let terminal = facts.projection.terminal;
    let selection = facts.projection.selection;
    let final_unit = facts.projection.final_unit;
    validate_source_terminal(final_plan.psi, terminal, object.psi())?;
    let scope = super::projection::derive_validated_optimization_scope(
        final_plan,
        terminal,
        selection,
        final_unit,
        coverage,
        coverage_identity,
    )?;
    let publication = FragmentPublicationBinding {
        publication: publication.clone(),
        call_origins: Arc::clone(object.call_origins()),
        foreign_call_plans: Arc::clone(object.foreign_call_plans()),
    };
    let mut digest = crate::digest_encoder::DomainDigestEncoder::new(
        b"omega.native-artifact.validated-fragment-physical-scope.blake3.v1\0",
    );
    digest.raw(scope.identity());
    Ok(super::validated_fragment_native_physical_evidence_scope(
        scope,
        publication,
        digest.finish(),
    ))
}

fn validate_source_terminal(
    plan_terminal: terminal_psi::TerminalPsiIdentity,
    terminal: terminal_psi::TerminalPsiIdentity,
    object_terminal: terminal_psi::TerminalPsiIdentity,
) -> Result<(), &'static str> {
    if plan_terminal != terminal || object_terminal != terminal {
        return Err("fragment publication is detached from the validated abstract projection");
    }
    Ok(())
}

#[cfg(test)]
mod tests;
