// Deterministic text formatting and parsing for `FactBoundaryAccountingReport`.

use super::*;

impl FactBoundaryAccountingReport {
    // Sum in `u128` so overflow in `u64` cannot wrap back to `facts_in` and
    // mask a disposition conservation violation.
    pub(super) const fn exact_disposition_sum(&self) -> u128 {
        (self.preserved as u128)
            + (self.translated as u128)
            + (self.legitimately_invalidated as u128)
            + (self.discharged as u128)
            + (self.retained_as_provenance as u128)
            + (self.unexplained_loss as u128)
    }

    pub const fn checked_disposition_sum(&self) -> Option<u64> {
        let exact_sum = self.exact_disposition_sum();
        if exact_sum <= u64::MAX as u128 {
            Some(exact_sum as u64)
        } else {
            None
        }
    }

    pub const fn disposition_sum(&self) -> u64 {
        match self.checked_disposition_sum() {
            Some(total) => total,
            None => u64::MAX,
        }
    }

    pub const fn is_accounting_clean(&self) -> bool {
        self.unexplained_loss == 0
            && self.invalidated_reused_count == 0
            && self.silent_substitution_count == 0
            && (self.facts_in as u128) == self.exact_disposition_sum()
    }

    /// Merges another report from the same `(compiler_implementation, boundary)`
    /// into `self`, summing counts/denominators/work and taking peak RSS max.
    pub fn merge_same_boundary(&mut self, other: &Self) -> Result<(), FactReportParseError> {
        if self.compiler_implementation != other.compiler_implementation
            || self.boundary != other.boundary
        {
            return Err(FactReportParseError::BoundaryMismatch {
                expected_compiler: self.compiler_implementation,
                found_compiler: other.compiler_implementation,
                expected_boundary: self.boundary,
                found_boundary: other.boundary,
            });
        }
        if self.boundary.violates_firewall_a() || self.boundary.is_backward_transition() {
            return Err(FactReportParseError::InvalidStageBoundary {
                boundary: self.boundary,
            });
        }
        for candidate in [&*self, other] {
            let exact_sum = candidate.exact_disposition_sum();
            if u128::from(candidate.facts_in) != exact_sum {
                return Err(FactReportParseError::DispositionConservationMismatch {
                    facts_in: candidate.facts_in,
                    disposition_sum: exact_sum,
                });
            }
            if !has_consistent_family_accounting(
                candidate.inventoried_families_mask,
                candidate.accounted_families_mask,
                candidate.inventoried_families_total,
                candidate.inventoried_families_accounted,
                candidate.facts_in,
                candidate.unexplained_loss,
            ) {
                return Err(FactReportParseError::InconsistentFamilyMask {
                    inventoried_mask: candidate.inventoried_families_mask,
                    accounted_mask: candidate.accounted_families_mask,
                    inventoried_total: candidate.inventoried_families_total,
                    inventoried_accounted: candidate.inventoried_families_accounted,
                });
            }
        }

        let merged_facts_in = checked_add_counter(self.facts_in, other.facts_in, "facts_in")?;
        let merged_preserved = checked_add_counter(self.preserved, other.preserved, "preserved")?;
        let merged_translated =
            checked_add_counter(self.translated, other.translated, "translated")?;
        let merged_legitimately_invalidated = checked_add_counter(
            self.legitimately_invalidated,
            other.legitimately_invalidated,
            "legitimately_invalidated",
        )?;
        let merged_discharged =
            checked_add_counter(self.discharged, other.discharged, "discharged")?;
        let merged_retained_as_provenance = checked_add_counter(
            self.retained_as_provenance,
            other.retained_as_provenance,
            "retained_as_provenance",
        )?;
        let merged_unexplained_loss = checked_add_counter(
            self.unexplained_loss,
            other.unexplained_loss,
            "unexplained_loss",
        )?;
        let merged_avoidable_rediscovery = checked_add_counter(
            self.avoidable_rediscovery_count,
            other.avoidable_rediscovery_count,
            "avoidable_rediscovery_count",
        )?;
        let merged_invalidated_reused = checked_add_counter(
            self.invalidated_reused_count,
            other.invalidated_reused_count,
            "invalidated_reused_count",
        )?;
        let merged_silent_substitution = checked_add_counter(
            self.silent_substitution_count,
            other.silent_substitution_count,
            "silent_substitution_count",
        )?;
        let merged_supported_cases = checked_add_counter(
            self.denominators.supported_cases,
            other.denominators.supported_cases,
            "supported_cases",
        )?;
        let merged_unsupported_cases = checked_add_counter(
            self.denominators.unsupported_cases,
            other.denominators.unsupported_cases,
            "unsupported_cases",
        )?;
        let merged_unresolved_cases = checked_add_counter(
            self.denominators.unresolved_cases,
            other.denominators.unresolved_cases,
            "unresolved_cases",
        )?;
        let merged_inapplicable_cases = checked_add_counter(
            self.denominators.inapplicable_cases,
            other.denominators.inapplicable_cases,
            "inapplicable_cases",
        )?;

        // Any family inventoried by either report but left unaccounted in that
        // report stays unaccounted in the merged result so a clean machine
        // cannot hide a leaky machine's missing family coverage.
        let unaccounted_self = self.inventoried_families_mask & !self.accounted_families_mask;
        let unaccounted_other = other.inventoried_families_mask & !other.accounted_families_mask;
        let merged_inventoried_mask =
            self.inventoried_families_mask | other.inventoried_families_mask;
        let merged_accounted_mask = (self.accounted_families_mask | other.accounted_families_mask)
            & !(unaccounted_self | unaccounted_other);
        let merged_inventoried_total = u64::from(merged_inventoried_mask.count_ones());
        let merged_inventoried_accounted = u64::from(merged_accounted_mask.count_ones());
        if !has_consistent_family_accounting(
            merged_inventoried_mask,
            merged_accounted_mask,
            merged_inventoried_total,
            merged_inventoried_accounted,
            merged_facts_in,
            merged_unexplained_loss,
        ) {
            return Err(FactReportParseError::InconsistentFamilyMask {
                inventoried_mask: merged_inventoried_mask,
                accounted_mask: merged_accounted_mask,
                inventoried_total: merged_inventoried_total,
                inventoried_accounted: merged_inventoried_accounted,
            });
        }

        self.inventoried_families_mask = merged_inventoried_mask;
        self.accounted_families_mask = merged_accounted_mask;
        self.inventoried_families_total = merged_inventoried_total;
        self.inventoried_families_accounted = merged_inventoried_accounted;
        self.facts_in = merged_facts_in;
        self.preserved = merged_preserved;
        self.translated = merged_translated;
        self.legitimately_invalidated = merged_legitimately_invalidated;
        self.discharged = merged_discharged;
        self.retained_as_provenance = merged_retained_as_provenance;
        self.unexplained_loss = merged_unexplained_loss;
        self.avoidable_rediscovery_count = merged_avoidable_rediscovery;
        self.invalidated_reused_count = merged_invalidated_reused;
        self.silent_substitution_count = merged_silent_substitution;
        self.denominators.supported_cases = merged_supported_cases;
        self.denominators.unsupported_cases = merged_unsupported_cases;
        self.denominators.unresolved_cases = merged_unresolved_cases;
        self.denominators.inapplicable_cases = merged_inapplicable_cases;
        self.telemetry.wall_ms = self
            .telemetry
            .wall_ms
            .saturating_add(other.telemetry.wall_ms);
        self.telemetry.peak_rss_kib = self
            .telemetry
            .peak_rss_kib
            .max(other.telemetry.peak_rss_kib);
        self.telemetry.artifact_bytes = self
            .telemetry
            .artifact_bytes
            .saturating_add(other.telemetry.artifact_bytes);
        self.telemetry.proof_searches = self
            .telemetry
            .proof_searches
            .saturating_add(other.telemetry.proof_searches);
        self.telemetry.proof_verifications = self
            .telemetry
            .proof_verifications
            .saturating_add(other.telemetry.proof_verifications);
        Ok(())
    }

    /// Renders a single-line ASCII `key=value` canonical record (`fact_accounting_v1`)
    /// with deterministic field order and lossless mask/count/denominator preservation.
    pub fn render_canonical_line(&self) -> String {
        format!(
            "{prefix} compiler={compiler} from_stage={from_stage} to_stage={to_stage} \
             machine_id={machine_id} inventoried_families_mask={inventoried_mask} \
             accounted_families_mask={accounted_mask} \
             inventoried_families_total={inventoried_total} \
             inventoried_families_accounted={inventoried_accounted} \
             facts_in={facts_in} preserved={preserved} translated={translated} \
             legitimately_invalidated={legitimately_invalidated} discharged={discharged} \
             retained_as_provenance={retained_as_provenance} unexplained_loss={unexplained_loss} \
             avoidable_rediscovery_count={avoidable_rediscovery} \
             invalidated_reused_count={invalidated_reused} \
             silent_substitution_count={silent_substitution} \
             supported_cases={supported} unsupported_cases={unsupported} \
             unresolved_cases={unresolved} inapplicable_cases={inapplicable} \
             wall_ms={wall_ms} peak_rss_kib={peak_rss_kib} artifact_bytes={artifact_bytes} \
             proof_searches={proof_searches} proof_verifications={proof_verifications}",
            prefix = REPORT_LINE_PREFIX,
            compiler = self.compiler_implementation.canonical_name(),
            from_stage = self.boundary.from_stage.canonical_name(),
            to_stage = self.boundary.to_stage.canonical_name(),
            machine_id = self.machine_id,
            inventoried_mask = self.inventoried_families_mask,
            accounted_mask = self.accounted_families_mask,
            inventoried_total = self.inventoried_families_total,
            inventoried_accounted = self.inventoried_families_accounted,
            facts_in = self.facts_in,
            preserved = self.preserved,
            translated = self.translated,
            legitimately_invalidated = self.legitimately_invalidated,
            discharged = self.discharged,
            retained_as_provenance = self.retained_as_provenance,
            unexplained_loss = self.unexplained_loss,
            avoidable_rediscovery = self.avoidable_rediscovery_count,
            invalidated_reused = self.invalidated_reused_count,
            silent_substitution = self.silent_substitution_count,
            supported = self.denominators.supported_cases,
            unsupported = self.denominators.unsupported_cases,
            unresolved = self.denominators.unresolved_cases,
            inapplicable = self.denominators.inapplicable_cases,
            wall_ms = self.telemetry.wall_ms,
            peak_rss_kib = self.telemetry.peak_rss_kib,
            artifact_bytes = self.telemetry.artifact_bytes,
            proof_searches = self.telemetry.proof_searches,
            proof_verifications = self.telemetry.proof_verifications,
        )
    }

    /// Parses one canonical `fact_accounting_v1` line, validating exact single-line
    /// single-space tokenization, exact key ordering, enum tokens, pure-ASCII
    /// unsigned integer formats, stage boundary validity, mask/count consistency,
    /// and exact disposition conservation.
    pub fn parse_canonical_line(line: &str) -> Result<Self, FactReportParseError> {
        const EXPECTED_TOKENS: usize = 28;
        if line.is_empty() {
            return Err(FactReportParseError::InvalidPrefix {
                found: String::new(),
            });
        }
        if line
            .bytes()
            .any(|byte| byte.is_ascii_whitespace() && byte != b' ')
            || line.starts_with(' ')
            || line.ends_with(' ')
            || line.contains("  ")
        {
            return Err(FactReportParseError::MalformedField {
                token: line.to_owned(),
            });
        }
        let tokens: Vec<&str> = line.split(' ').collect();
        if tokens[0] != REPORT_LINE_PREFIX {
            return Err(FactReportParseError::InvalidPrefix {
                found: tokens[0].to_owned(),
            });
        }
        if tokens.len() != EXPECTED_TOKENS {
            return Err(FactReportParseError::UnexpectedTokenCount {
                expected: EXPECTED_TOKENS,
                found: tokens.len(),
            });
        }

        let compiler_text = parse_key_value(tokens[1], "compiler")?;
        let compiler_implementation = CompilerImplementation::from_canonical_name(compiler_text)
            .ok_or_else(|| FactReportParseError::InvalidEnumValue {
                field: "compiler",
                value: compiler_text.to_owned(),
            })?;
        let from_stage_text = parse_key_value(tokens[2], "from_stage")?;
        let from_stage =
            FactOriginStage::from_canonical_name(from_stage_text).ok_or_else(|| {
                FactReportParseError::InvalidEnumValue {
                    field: "from_stage",
                    value: from_stage_text.to_owned(),
                }
            })?;
        let to_stage_text = parse_key_value(tokens[3], "to_stage")?;
        let to_stage = FactOriginStage::from_canonical_name(to_stage_text).ok_or_else(|| {
            FactReportParseError::InvalidEnumValue {
                field: "to_stage",
                value: to_stage_text.to_owned(),
            }
        })?;
        let boundary = StageBoundary::new(from_stage, to_stage);
        if boundary.violates_firewall_a() || boundary.is_backward_transition() {
            return Err(FactReportParseError::InvalidStageBoundary { boundary });
        }

        let machine_id = parse_u64_field(tokens[4], "machine_id")?;
        let inventoried_families_mask = parse_u16_field(tokens[5], "inventoried_families_mask")?;
        let accounted_families_mask = parse_u16_field(tokens[6], "accounted_families_mask")?;
        let inventoried_families_total = parse_u64_field(tokens[7], "inventoried_families_total")?;
        let inventoried_families_accounted =
            parse_u64_field(tokens[8], "inventoried_families_accounted")?;

        if (inventoried_families_mask & !FactFamily::ALL_MASK) != 0
            || (accounted_families_mask & !FactFamily::ALL_MASK) != 0
            || (accounted_families_mask & !inventoried_families_mask) != 0
            || inventoried_families_total != u64::from(inventoried_families_mask.count_ones())
            || inventoried_families_accounted != u64::from(accounted_families_mask.count_ones())
        {
            return Err(FactReportParseError::InconsistentFamilyMask {
                inventoried_mask: inventoried_families_mask,
                accounted_mask: accounted_families_mask,
                inventoried_total: inventoried_families_total,
                inventoried_accounted: inventoried_families_accounted,
            });
        }

        let facts_in = parse_u64_field(tokens[9], "facts_in")?;
        let preserved = parse_u64_field(tokens[10], "preserved")?;
        let translated = parse_u64_field(tokens[11], "translated")?;
        let legitimately_invalidated = parse_u64_field(tokens[12], "legitimately_invalidated")?;
        let discharged = parse_u64_field(tokens[13], "discharged")?;
        let retained_as_provenance = parse_u64_field(tokens[14], "retained_as_provenance")?;
        let unexplained_loss = parse_u64_field(tokens[15], "unexplained_loss")?;

        let exact_disposition_sum = (preserved as u128)
            + (translated as u128)
            + (legitimately_invalidated as u128)
            + (discharged as u128)
            + (retained_as_provenance as u128)
            + (unexplained_loss as u128);
        if (facts_in as u128) != exact_disposition_sum {
            return Err(FactReportParseError::DispositionConservationMismatch {
                facts_in,
                disposition_sum: exact_disposition_sum,
            });
        }
        if !has_consistent_family_accounting(
            inventoried_families_mask,
            accounted_families_mask,
            inventoried_families_total,
            inventoried_families_accounted,
            facts_in,
            unexplained_loss,
        ) {
            return Err(FactReportParseError::InconsistentFamilyMask {
                inventoried_mask: inventoried_families_mask,
                accounted_mask: accounted_families_mask,
                inventoried_total: inventoried_families_total,
                inventoried_accounted: inventoried_families_accounted,
            });
        }

        let avoidable_rediscovery_count =
            parse_u64_field(tokens[16], "avoidable_rediscovery_count")?;
        let invalidated_reused_count = parse_u64_field(tokens[17], "invalidated_reused_count")?;
        let silent_substitution_count = parse_u64_field(tokens[18], "silent_substitution_count")?;
        let supported_cases = parse_u64_field(tokens[19], "supported_cases")?;
        let unsupported_cases = parse_u64_field(tokens[20], "unsupported_cases")?;
        let unresolved_cases = parse_u64_field(tokens[21], "unresolved_cases")?;
        let inapplicable_cases = parse_u64_field(tokens[22], "inapplicable_cases")?;
        let wall_ms = parse_u64_field(tokens[23], "wall_ms")?;
        let peak_rss_kib = parse_u64_field(tokens[24], "peak_rss_kib")?;
        let artifact_bytes = parse_u64_field(tokens[25], "artifact_bytes")?;
        let proof_searches = parse_u64_field(tokens[26], "proof_searches")?;
        let proof_verifications = parse_u64_field(tokens[27], "proof_verifications")?;

        Ok(Self {
            compiler_implementation,
            boundary,
            machine_id,
            inventoried_families_mask,
            accounted_families_mask,
            inventoried_families_total,
            inventoried_families_accounted,
            facts_in,
            preserved,
            translated,
            legitimately_invalidated,
            discharged,
            retained_as_provenance,
            unexplained_loss,
            avoidable_rediscovery_count,
            invalidated_reused_count,
            silent_substitution_count,
            denominators: AccountingDenominators {
                supported_cases,
                unsupported_cases,
                unresolved_cases,
                inapplicable_cases,
            },
            telemetry: AccountingTelemetry {
                wall_ms,
                peak_rss_kib,
                artifact_bytes,
                proof_searches,
                proof_verifications,
            },
        })
    }
}

pub(super) fn has_consistent_family_accounting(
    inventoried_families_mask: u16,
    accounted_families_mask: u16,
    inventoried_families_total: u64,
    inventoried_families_accounted: u64,
    facts_in: u64,
    unexplained_loss: u64,
) -> bool {
    (inventoried_families_mask & !FactFamily::ALL_MASK) == 0
        && (accounted_families_mask & !FactFamily::ALL_MASK) == 0
        && (accounted_families_mask & !inventoried_families_mask) == 0
        && inventoried_families_total == u64::from(inventoried_families_mask.count_ones())
        && inventoried_families_accounted == u64::from(accounted_families_mask.count_ones())
        && inventoried_families_accounted <= facts_in.saturating_sub(unexplained_loss)
        && !(unexplained_loss > 0 && accounted_families_mask == FactFamily::ALL_MASK)
}

pub(super) fn checked_add_counter(
    left: u64,
    right: u64,
    field: &'static str,
) -> Result<u64, FactReportParseError> {
    left.checked_add(right)
        .ok_or(FactReportParseError::CounterOverflow { field })
}

pub(super) fn parse_key_value<'token>(
    token: &'token str,
    expected_key: &'static str,
) -> Result<&'token str, FactReportParseError> {
    let Some((key, value)) = token.split_once('=') else {
        return Err(FactReportParseError::MalformedField {
            token: token.to_owned(),
        });
    };
    if key != expected_key {
        return Err(FactReportParseError::UnexpectedFieldKey {
            expected: expected_key,
            found: key.to_owned(),
        });
    }
    Ok(value)
}

// Reject leading zeros and `+` prefixes so canonical integer fields have a
// single unique ASCII representation for lossless round-tripping.
pub(super) fn parse_u16_field(
    token: &str,
    expected_key: &'static str,
) -> Result<u16, FactReportParseError> {
    let raw = parse_key_value(token, expected_key)?;
    if raw.is_empty()
        || (raw.len() > 1 && raw.starts_with('0'))
        || !raw.bytes().all(|byte| byte.is_ascii_digit())
    {
        return Err(FactReportParseError::InvalidIntegerValue {
            field: expected_key,
            value: raw.to_owned(),
        });
    }
    raw.parse::<u16>()
        .map_err(|_| FactReportParseError::InvalidIntegerValue {
            field: expected_key,
            value: raw.to_owned(),
        })
}

pub(super) fn parse_u64_field(
    token: &str,
    expected_key: &'static str,
) -> Result<u64, FactReportParseError> {
    let raw = parse_key_value(token, expected_key)?;
    if raw.is_empty()
        || (raw.len() > 1 && raw.starts_with('0'))
        || !raw.bytes().all(|byte| byte.is_ascii_digit())
    {
        return Err(FactReportParseError::InvalidIntegerValue {
            field: expected_key,
            value: raw.to_owned(),
        });
    }
    raw.parse::<u64>()
        .map_err(|_| FactReportParseError::InvalidIntegerValue {
            field: expected_key,
            value: raw.to_owned(),
        })
}
