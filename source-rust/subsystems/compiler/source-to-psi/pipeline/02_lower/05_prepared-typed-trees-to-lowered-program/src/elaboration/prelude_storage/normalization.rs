// Structural type, field, domain, and boundary identity normalization and live matching.

use super::*;

pub(super) fn identity_text_at(
    identities: &TerminalIdentityTable,
    index: TerminalIdentityIndex,
) -> Option<&str> {
    if index == TerminalIdentityIndex::ABSENT {
        None
    } else {
        identities.text(index)
    }
}

pub(super) fn take_identity(
    identities: &TerminalIdentityTable,
    index: &mut TerminalIdentityIndex,
    texts: &mut Vec<Option<std::sync::Arc<str>>>,
) {
    texts.push(identity_text_at(identities, *index).map(std::sync::Arc::from));
    *index = TerminalIdentityIndex::ABSENT;
}

pub(super) fn check_identity(
    identities: &TerminalIdentityTable,
    index: TerminalIdentityIndex,
    texts: &[Option<std::sync::Arc<str>>],
    cursor: &mut usize,
) -> bool {
    let Some(expected) = texts.get(*cursor) else {
        return false;
    };
    *cursor += 1;
    identity_text_at(identities, index) == expected.as_deref()
}

pub(super) fn normalize_nominal_identity(
    identities: &TerminalIdentityTable,
    nominal: &mut NominalDeclarationIdentity,
    texts: &mut Vec<Option<std::sync::Arc<str>>>,
) {
    let mut index = nominal.identity();
    take_identity(identities, &mut index, texts);
    *nominal = NominalDeclarationIdentity::new(index);
}

pub(super) fn normalize_field_type(
    identities: &TerminalIdentityTable,
    field_type: &mut StructuralFieldType,
    texts: &mut Vec<Option<std::sync::Arc<str>>>,
) {
    match field_type {
        StructuralFieldType::Erased { type_identity, .. } => {
            take_identity(identities, type_identity, texts);
        }
        StructuralFieldType::Scalar(_)
        | StructuralFieldType::Atomic(_)
        | StructuralFieldType::AtomicBoundedInteger(_)
        | StructuralFieldType::BoundedInteger(_)
        | StructuralFieldType::RefinedScalar(_)
        | StructuralFieldType::IeeeFloat(_)
        | StructuralFieldType::ByteSequence(_)
        | StructuralFieldType::PredicateByteSequence { .. }
        | StructuralFieldType::Structural(_) => {}
    }
}

pub(super) fn field_type_matches(
    identities: &TerminalIdentityTable,
    stored: &StructuralFieldType,
    live: &StructuralFieldType,
    texts: &[Option<std::sync::Arc<str>>],
    cursor: &mut usize,
) -> bool {
    match (stored, live) {
        (
            StructuralFieldType::Erased {
                scalar: stored_scalar,
                ..
            },
            StructuralFieldType::Erased {
                type_identity,
                scalar: live_scalar,
            },
        ) => {
            stored_scalar == live_scalar
                && check_identity(identities, *type_identity, texts, cursor)
        }
        _ => stored == live,
    }
}

pub(super) fn field_decl_matches(
    identities: &TerminalIdentityTable,
    stored: &StructuralFieldDeclaration,
    live: &StructuralFieldDeclaration,
    texts: &[Option<std::sync::Arc<str>>],
    cursor: &mut usize,
) -> bool {
    let StructuralFieldDeclaration {
        declaration_identity: _,
        inline_carrier: stored_inline,
        id: stored_id,
        identity: _,
        relevance: stored_rel,
        field_type: stored_type,
        storage: stored_storage,
    } = stored;
    let StructuralFieldDeclaration {
        declaration_identity: live_decl_ident,
        inline_carrier: live_inline,
        id: live_id,
        identity: live_ident,
        relevance: live_rel,
        field_type: live_type,
        storage: live_storage,
    } = live;
    stored_id == live_id
        && stored_inline == live_inline
        && stored_rel == live_rel
        && stored_storage == live_storage
        && check_identity(identities, *live_decl_ident, texts, cursor)
        && check_identity(identities, *live_ident, texts, cursor)
        && field_type_matches(identities, stored_type, live_type, texts, cursor)
}

pub(super) fn normalize_field_decl(
    identities: &TerminalIdentityTable,
    field: &mut StructuralFieldDeclaration,
    texts: &mut Vec<Option<std::sync::Arc<str>>>,
) {
    take_identity(identities, &mut field.declaration_identity, texts);
    take_identity(identities, &mut field.identity, texts);
    normalize_field_type(identities, &mut field.field_type, texts);
}

pub(super) fn normalize_structural_type(
    identities: &TerminalIdentityTable,
    declaration: &StructuralTypeDeclaration,
) -> NormalizedStructuralType {
    let mut cloned = declaration.clone();
    let mut identity_texts = Vec::new();
    take_identity(
        identities,
        &mut cloned.declaration_identity,
        &mut identity_texts,
    );
    take_identity(identities, &mut cloned.identity, &mut identity_texts);
    if let Some(restriction) = &mut cloned.scalar_restriction {
        normalize_field_type(identities, restriction, &mut identity_texts);
    }
    match &mut cloned.shape {
        StructuralTypeShape::Record { fields, .. } => {
            for field in fields {
                normalize_field_decl(identities, field, &mut identity_texts);
            }
        }
        StructuralTypeShape::Sum { cases } => {
            for case_row in cases {
                take_identity(
                    identities,
                    &mut case_row.declaration_identity,
                    &mut identity_texts,
                );
                take_identity(identities, &mut case_row.identity, &mut identity_texts);
                for field in &mut case_row.fields {
                    normalize_field_decl(identities, field, &mut identity_texts);
                }
            }
        }
        StructuralTypeShape::Mixed { fields, cases }
        | StructuralTypeShape::TargetSum { fields, cases, .. } => {
            for field in fields {
                normalize_field_decl(identities, field, &mut identity_texts);
            }
            for case_row in cases {
                take_identity(
                    identities,
                    &mut case_row.declaration_identity,
                    &mut identity_texts,
                );
                take_identity(identities, &mut case_row.identity, &mut identity_texts);
                for field in &mut case_row.fields {
                    normalize_field_decl(identities, field, &mut identity_texts);
                }
            }
        }
        StructuralTypeShape::Opaque
        | StructuralTypeShape::BorrowingOpaque { .. }
        | StructuralTypeShape::Reference { .. }
        | StructuralTypeShape::PrimitiveScalar(_)
        | StructuralTypeShape::ByteSequence(_)
        | StructuralTypeShape::ElementView { .. }
        | StructuralTypeShape::FixedArray { .. }
        | StructuralTypeShape::AtomicCell(_)
        | StructuralTypeShape::TypeParameter => {}
    }
    NormalizedStructuralType {
        item: cloned,
        identity_texts: identity_texts.into(),
    }
}

impl NormalizedStructuralType {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn matches_live(
        &self,
        identities: &TerminalIdentityTable,
        live: &StructuralTypeDeclaration,
    ) -> bool {
        let StructuralTypeDeclaration {
            declaration_identity: _,
            quotient_carrier: s_qc,
            id: s_id,
            identity: _,
            owns_linear_claim: s_olc,
            multiplicity: s_mult,
            no_code_affine_cleanup: s_ncac,
            descriptor_cleanup: s_dc,
            has_erased_lifetimes: s_hel,
            nominal_cleanup: s_nc,
            shape: s_shape,
            scalar_restriction: s_sr,
            requires: s_req,
        } = &self.item;
        let StructuralTypeDeclaration {
            declaration_identity: l_di,
            quotient_carrier: l_qc,
            id: l_id,
            identity: l_ident,
            owns_linear_claim: l_olc,
            multiplicity: l_mult,
            no_code_affine_cleanup: l_ncac,
            descriptor_cleanup: l_dc,
            has_erased_lifetimes: l_hel,
            nominal_cleanup: l_nc,
            shape: l_shape,
            scalar_restriction: l_sr,
            requires: l_req,
        } = live;

        if s_id != l_id
            || s_qc != l_qc
            || s_olc != l_olc
            || s_mult != l_mult
            || s_ncac != l_ncac
            || s_dc != l_dc
            || s_hel != l_hel
            || s_nc != l_nc
            || s_req != l_req
        {
            return false;
        }
        let mut cursor = 0;
        if !check_identity(identities, *l_di, &self.identity_texts, &mut cursor)
            || !check_identity(identities, *l_ident, &self.identity_texts, &mut cursor)
        {
            return false;
        }
        match (s_sr, l_sr) {
            (Some(s_rest), Some(l_rest)) => {
                if !field_type_matches(
                    identities,
                    s_rest,
                    l_rest,
                    &self.identity_texts,
                    &mut cursor,
                ) {
                    return false;
                }
            }
            (None, None) => {}
            _ => return false,
        }
        let shape_ok =
            match (s_shape, l_shape) {
                (
                    StructuralTypeShape::Record {
                        fields: sf,
                        storage: ss,
                    },
                    StructuralTypeShape::Record {
                        fields: lf,
                        storage: ls,
                    },
                ) => {
                    ss == ls
                        && sf.len() == lf.len()
                        && sf.iter().zip(lf).all(|(stored_field, live_field)| {
                            field_decl_matches(
                                identities,
                                stored_field,
                                live_field,
                                &self.identity_texts,
                                &mut cursor,
                            )
                        })
                }
                (
                    StructuralTypeShape::Sum { cases: sc },
                    StructuralTypeShape::Sum { cases: lc },
                ) => {
                    sc.len() == lc.len()
                        && sc.iter().zip(lc).all(|(stored_case, live_case)| {
                            stored_case.id == live_case.id
                                && stored_case.fields.len() == live_case.fields.len()
                                && check_identity(
                                    identities,
                                    live_case.declaration_identity,
                                    &self.identity_texts,
                                    &mut cursor,
                                )
                                && check_identity(
                                    identities,
                                    live_case.identity,
                                    &self.identity_texts,
                                    &mut cursor,
                                )
                                && stored_case.fields.iter().zip(&live_case.fields).all(
                                    |(fa, fb)| {
                                        field_decl_matches(
                                            identities,
                                            fa,
                                            fb,
                                            &self.identity_texts,
                                            &mut cursor,
                                        )
                                    },
                                )
                        })
                }
                (
                    StructuralTypeShape::Mixed {
                        fields: sf,
                        cases: sc,
                    },
                    StructuralTypeShape::Mixed {
                        fields: lf,
                        cases: lc,
                    },
                ) => {
                    sf.len() == lf.len()
                        && sc.len() == lc.len()
                        && sf.iter().zip(lf).all(|(stored_field, live_field)| {
                            field_decl_matches(
                                identities,
                                stored_field,
                                live_field,
                                &self.identity_texts,
                                &mut cursor,
                            )
                        })
                        && sc.iter().zip(lc).all(|(stored_case, live_case)| {
                            stored_case.id == live_case.id
                                && stored_case.fields.len() == live_case.fields.len()
                                && check_identity(
                                    identities,
                                    live_case.declaration_identity,
                                    &self.identity_texts,
                                    &mut cursor,
                                )
                                && check_identity(
                                    identities,
                                    live_case.identity,
                                    &self.identity_texts,
                                    &mut cursor,
                                )
                                && stored_case.fields.iter().zip(&live_case.fields).all(
                                    |(fa, fb)| {
                                        field_decl_matches(
                                            identities,
                                            fa,
                                            fb,
                                            &self.identity_texts,
                                            &mut cursor,
                                        )
                                    },
                                )
                        })
                }
                (
                    StructuralTypeShape::TargetSum {
                        storage: ss,
                        fields: sf,
                        cases: sc,
                    },
                    StructuralTypeShape::TargetSum {
                        storage: ls,
                        fields: lf,
                        cases: lc,
                    },
                ) => {
                    ss == ls
                        && sf.len() == lf.len()
                        && sc.len() == lc.len()
                        && sf.iter().zip(lf).all(|(stored_field, live_field)| {
                            field_decl_matches(
                                identities,
                                stored_field,
                                live_field,
                                &self.identity_texts,
                                &mut cursor,
                            )
                        })
                        && sc.iter().zip(lc).all(|(stored_case, live_case)| {
                            stored_case.id == live_case.id
                                && stored_case.fields.len() == live_case.fields.len()
                                && check_identity(
                                    identities,
                                    live_case.declaration_identity,
                                    &self.identity_texts,
                                    &mut cursor,
                                )
                                && check_identity(
                                    identities,
                                    live_case.identity,
                                    &self.identity_texts,
                                    &mut cursor,
                                )
                                && stored_case.fields.iter().zip(&live_case.fields).all(
                                    |(fa, fb)| {
                                        field_decl_matches(
                                            identities,
                                            fa,
                                            fb,
                                            &self.identity_texts,
                                            &mut cursor,
                                        )
                                    },
                                )
                        })
                }
                _ => s_shape == l_shape,
            };
        shape_ok && cursor == self.identity_texts.len()
    }
}

pub(super) fn normalize_domain(
    identities: &TerminalIdentityTable,
    declaration: &StructuralDomainDeclaration,
) -> NormalizedStructuralDomain {
    let mut cloned = declaration.clone();
    let mut identity_texts = Vec::new();
    take_identity(identities, &mut cloned.identity, &mut identity_texts);
    take_identity(
        identities,
        &mut cloned.subject_identity,
        &mut identity_texts,
    );
    if let Some(routes) = &mut cloned.establishment_routes {
        for route in routes {
            match route {
                StructuralEstablishmentRoute::CheckedRequirement {
                    declaration,
                    requirement_identity,
                }
                | StructuralEstablishmentRoute::BoundaryRequirement {
                    declaration,
                    requirement_identity,
                } => {
                    normalize_nominal_identity(identities, declaration, &mut identity_texts);
                    take_identity(identities, requirement_identity, &mut identity_texts);
                }
                StructuralEstablishmentRoute::ExactMachine {
                    declaration,
                    machine_identity,
                } => {
                    normalize_nominal_identity(identities, declaration, &mut identity_texts);
                    take_identity(identities, machine_identity, &mut identity_texts);
                }
            }
        }
    }
    NormalizedStructuralDomain {
        item: cloned,
        identity_texts: identity_texts.into(),
    }
}

pub(super) fn normalize_boundary(
    identities: &TerminalIdentityTable,
    declaration: &BoundaryMachineDeclaration,
) -> Option<NormalizedBoundaryMachine> {
    let mut cloned = declaration.clone();
    let mut identity_texts = Vec::new();
    take_identity(identities, &mut cloned.identity, &mut identity_texts);
    normalize_nominal_identity(identities, &mut cloned.owner, &mut identity_texts);
    if let Some(checked) = &mut cloned.declaration {
        if !checked.method_arguments.is_empty()
            || checked.operational_dependencies.is_some()
            || checked.source.specialization.is_some()
        {
            return None;
        }
        normalize_nominal_identity(identities, &mut checked.source.machine, &mut identity_texts);
        normalize_nominal_identity(identities, &mut checked.source.state, &mut identity_texts);
        take_identity(
            identities,
            &mut checked.source.semantic_declaration,
            &mut identity_texts,
        );
        for param_type in &mut checked.source.parameter_types {
            take_identity(identities, param_type, &mut identity_texts);
        }
        take_identity(
            identities,
            &mut checked.source.callable,
            &mut identity_texts,
        );
        take_identity(
            identities,
            &mut checked.source.result_type,
            &mut identity_texts,
        );
    }
    Some(NormalizedBoundaryMachine {
        item: cloned,
        identity_texts: identity_texts.into(),
    })
}

impl NormalizedBoundaryMachine {
    pub(super) fn matches_live(
        &self,
        identities: &TerminalIdentityTable,
        live: &BoundaryMachineDeclaration,
    ) -> bool {
        let BoundaryMachineDeclaration {
            id: s_id,
            declaration: s_decl,
            numeric_intrinsic: s_ni,
            role: s_role,
            kind: s_kind,
            completion: s_comp,
            unconditional_termination: s_ut,
            identity: _,
            owner: _,
            attachment: s_att,
            parameter_order: s_po,
            scalar_parameters: s_sp,
            crash_routes: s_cr,
            structural_parameters: s_stp,
            result: s_res,
            result_reference_regions: s_rrr,
            result_lifetimes: s_rl,
            requires: s_req,
            normal_qualifications: s_nq,
            scalar_domain_requirements: s_sdr,
            membership_requires: s_mr,
            membership_ensures: s_me,
            scalar_requires: s_sr,
            scalar_ensures: s_se,
            reference_outputs: s_ro,
            program_local_root_introductions: s_plri,
            content_guarantees: s_cg,
            fixed_service_reach: s_fsr,
            service_reach_is_installation_bound: s_srib,
            owning_service: s_os,
            published_service_ceiling: s_psc,
            published_synchronous_entries: s_pse,
        } = &self.item;
        let BoundaryMachineDeclaration {
            id: l_id,
            declaration: l_decl,
            numeric_intrinsic: l_ni,
            role: l_role,
            kind: l_kind,
            completion: l_comp,
            unconditional_termination: l_ut,
            identity: l_ident,
            owner: l_owner,
            attachment: l_att,
            parameter_order: l_po,
            scalar_parameters: l_sp,
            crash_routes: l_cr,
            structural_parameters: l_stp,
            result: l_res,
            result_reference_regions: l_rrr,
            result_lifetimes: l_rl,
            requires: l_req,
            normal_qualifications: l_nq,
            scalar_domain_requirements: l_sdr,
            membership_requires: l_mr,
            membership_ensures: l_me,
            scalar_requires: l_sr,
            scalar_ensures: l_se,
            reference_outputs: l_ro,
            program_local_root_introductions: l_plri,
            content_guarantees: l_cg,
            fixed_service_reach: l_fsr,
            service_reach_is_installation_bound: l_srib,
            owning_service: l_os,
            published_service_ceiling: l_psc,
            published_synchronous_entries: l_pse,
        } = live;

        if s_id != l_id
            || s_ni != l_ni
            || s_role != l_role
            || s_kind != l_kind
            || s_comp != l_comp
            || s_ut != l_ut
            || s_att != l_att
            || s_po != l_po
            || s_sp != l_sp
            || s_cr != l_cr
            || s_stp != l_stp
            || s_res != l_res
            || s_rrr != l_rrr
            || s_rl != l_rl
            || s_req != l_req
            || s_nq != l_nq
            || s_sdr != l_sdr
            || s_mr != l_mr
            || s_me != l_me
            || s_sr != l_sr
            || s_se != l_se
            || s_ro != l_ro
            || s_plri != l_plri
            || s_cg != l_cg
            || s_fsr != l_fsr
            || s_srib != l_srib
            || s_os != l_os
            || s_psc != l_psc
            || s_pse != l_pse
        {
            return false;
        }
        let mut cursor = 0;
        if !check_identity(identities, *l_ident, &self.identity_texts, &mut cursor)
            || !check_identity(
                identities,
                l_owner.identity(),
                &self.identity_texts,
                &mut cursor,
            )
        {
            return false;
        }
        match (s_decl, l_decl) {
            (Some(sc), Some(lc)) => {
                if sc.service_declaration != lc.service_declaration
                    || sc.execution != lc.execution
                    || !lc.method_arguments.is_empty()
                    || lc.operational_dependencies.is_some()
                    || lc.source.specialization.is_some()
                    || sc.source.crypto_round != lc.source.crypto_round
                    || sc.source.contract != lc.source.contract
                    || sc.source.published_may_suspend != lc.source.published_may_suspend
                    || sc.source.published_may_block != lc.source.published_may_block
                    || sc.source.parameter_types.len() != lc.source.parameter_types.len()
                    || !check_identity(
                        identities,
                        lc.source.machine.identity(),
                        &self.identity_texts,
                        &mut cursor,
                    )
                    || !check_identity(
                        identities,
                        lc.source.state.identity(),
                        &self.identity_texts,
                        &mut cursor,
                    )
                    || !check_identity(
                        identities,
                        lc.source.semantic_declaration,
                        &self.identity_texts,
                        &mut cursor,
                    )
                {
                    return false;
                }
                for &param_type in &lc.source.parameter_types {
                    if !check_identity(identities, param_type, &self.identity_texts, &mut cursor) {
                        return false;
                    }
                }
                if !check_identity(
                    identities,
                    lc.source.callable,
                    &self.identity_texts,
                    &mut cursor,
                ) || !check_identity(
                    identities,
                    lc.source.result_type,
                    &self.identity_texts,
                    &mut cursor,
                ) {
                    return false;
                }
            }
            (None, None) => {}
            _ => return false,
        }
        cursor == self.identity_texts.len()
    }
}
