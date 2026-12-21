/*
Support module for qualification: cross-checks the Rust `Optimization::ALL`
selection vocabulary against both the Markdown table in `rules.md` and the
Omega-side constant tables and `opt_bit` dispatch in `catalog.omg` (parsed via
`omega_source` so commented-out lines cannot mask drift). Checks Build selection
metadata only; it does not certify any rewrite or cover baseline passes outside
Build selection.
*/
use std::{fs, path::Path};

use optimization_selections::{Optimization, OptimizationExecutionPhase as Phase};
use serde_json::{Value, json};

const RULES: &str = "source-rust/subsystems/compiler/foundation/optimization-selections/rules.md";
const CATALOG: &str = "source/subsystems/compiler/foundation/optimization-selections/catalog.omg";

pub(crate) fn audit(root: &Path) -> Result<Value, String> {
    let read = |path: &str| {
        fs::read_to_string(root.join(path)).map_err(|error| format!("{path}: {error}"))
    };
    compare(&read(RULES)?, &read(CATALOG)?)
}

// Deliberately exhaustive. A new Build choice needs an explicit review here.
fn classification(rule: Optimization) -> (&'static str, &'static str) {
    use Optimization::*;
    let status = if rule.is_default_enabled() {
        "Default"
    } else {
        "Experimental"
    };
    let target = match rule {
        ControlFlowCleanup
        | SparseConditionalConstantPropagation
        | CopyPropagation
        | GlobalValueNumbering
        | DeadPureScalarElimination
        | ProofCheckElision
        | SelectedIncomingU12ExactAddImmediate
        | SelectedIncomingU12ExactSubtractImmediate
        | SharedEntryFixedViewCopyAfterCompareBeforeBranch
        | ActiveResidentImmediateU64MultiUseRematerialization
        | SelectedIncomingU12CompareImmediate
        | SelectedIncomingLiteralExtensionElimination
        | SelectedIncomingU12Load8IndexedOffset
        | SelectedIncomingLiteralCopyMaterialization
        | SelectedIncomingU12ByteViewAddressOffset
        | SelectedIncomingExactDivideIdentityCopy
        | SelectedIncomingWrappingRemainderOneZeroMaterialization
        | SelectedIncomingBitwiseAndZeroMaterialization
        | SelectedIncomingBitwiseXorZeroIdentityCopy
        | SelectedIncomingWrappingAddZeroIdentityCopy
        | SelectedIncomingBitwiseAndOnesIdentityCopy
        | SelectedIncomingWrappingRemainderZeroDividendZeroMaterialization
        | SelectedIncomingExactDivideZeroDividendZeroMaterialization
        | SelectedIncomingSaturatingAddZeroIdentityCopy
        | SelectedIncomingSaturatingSubtractZeroIdentityCopy
        | SelectedIncomingSaturatingDivideOneIdentityCopy
        | SelectedIncomingSaturatingDivideZeroDividendZeroMaterialization
        | SelectedIncomingSaturatingSubtractZeroMinuendZeroMaterialization
        | SelectedIncomingSaturatingAddUpperBoundMaterialization
        | SelectedIncomingWrappingRemainderMinusOneZeroMaterialization
        | SelectedIncomingSaturatingSubtractUpperBoundSubtrahendZeroMaterialization
        | StateSpecialization
        | RepresentationSpecialization
        | SelectedSameBlockCopyI64Removal
        | SelectedRedundantExtensionRemoval
        | SelectedAddressOffsetFold
        | SelectedConstantBooleanFold
        | SelectedConstantBranchFold
        | SelectedDeadCompareRemoval
        | SelectedRedundantCompareRemoval
        | SelectedEquivalentCompareRemoval
        | LoopInvariantScalarMotion
        | SelectedCopiedCallOperandFold
        | SelectedStoredLoadForwarding
        | UnsignedPowerOfTwoRemainderMask
        | SelectedAcyclicCallInlining
        | SelectedPackedVectorPromotion
        | SelectedReductionReassociation
        | SelectedLoopOptimization
        | SelectedPressureAwareScheduling
        | AdvancedSpillRecovery
        | RematerializationAlternatives
        | SimultaneousObstructionCoverage
        | LoopFusion
        | AutoVectorize
        | PgoBlockLayout
        | PostAllocPeephole
        | SelectedScalarCleanup
        | LoopLengthHoisting
        | InvariantBlockParameterElimination
        | TargetTailCallOptimization
        | TargetInstructionFusion
        | TargetScalarCleanup
        | WasmPostLoweringOptimizations
        | InterproceduralRegisterAllocation
        | ColdCallLiveRangeSplitting
        | PostColoringCoalescing
        | TailCallTrampolineBypass => "Target-independent",
        X86RelaxConditionalBranchesToRel8
        | X86SelectXorZeroI64Materialization
        | X86ScaledIndexedLoad
        | X86ThreadDirectBranches
        | X86ElideFallthroughJumps => "x86-64",
        SelectedBoundedExactExtraction
        | SelectedPlacementRevisiting
        | SelectedExtendedSearchBudget
        | SelectedRegionLookback => "x86-64 and AArch64",
    };
    (target, status)
}

fn compare(rules: &str, catalog: &str) -> Result<Value, String> {
    let mut rows = rules
        .lines()
        .filter(|line| line.trim_start().starts_with('|'));
    if rows.next()
        != Some("| Exact rule | Phase | Applicability | Status | Rollback | Owner review |")
        || rows.next() != Some("| --- | --- | --- | --- | --- | --- |")
    {
        return Err(format!("{RULES}: invalid inventory header"));
    }
    let mut declarations = Declarations::parse(catalog)?;
    let mut names = String::new();
    let mut starts = vec![0];
    let mut lengths = vec![0];
    let mut phases = vec![0];
    let mut psi_tags = vec![0];
    let mut bits = vec![0];
    let mut entries = Vec::new();
    for (index, rule) in Optimization::ALL.into_iter().enumerate() {
        let tag = rule as usize;
        let name = rule.build_case_name();
        let phase = rule.execution_phase();
        let (target, status) = classification(rule);
        let expected = format!(
            "| `{name}` | {phase:?} | {target} | {status} | `--disable-optimization {name}` | Required |"
        );
        if tag != index + 1 || rows.next() != Some(expected.as_str()) {
            return Err(format!("{RULES}: expected tag {tag} {expected}"));
        }
        declarations.rule(name, tag)?;
        starts.push(names.len());
        lengths.push(name.len());
        names.push_str(name);
        phases.push(phase as u8);
        let psi_tag = rule.optimization().map_or(0, |psi| psi as u8);
        psi_tags.push(psi_tag);
        bits.push(1u128 << tag);
        entries.push(json!({"tag":tag,"name":name,"phase":format!("{phase:?}"),"target":target,"status":status,"psi_tag":psi_tag}));
    }
    if rows.next().is_some() {
        return Err(format!("{RULES}: unexpected additional row"));
    }
    let mut reverse = vec![0; 1 + psi_tags.iter().filter(|&&tag| tag != 0).count()];
    for (tag, &psi) in psi_tags.iter().enumerate().skip(1) {
        if psi != 0 {
            let slot = reverse.get_mut(usize::from(psi)).ok_or("invalid Psi tag")?;
            if *slot != 0 {
                return Err("duplicate Psi tag".into());
            }
            *slot = tag;
        }
    }
    declarations.check("OPT_COUNT", format!("u64={}u64", entries.len()))?;
    declarations.check("OPT_NONE", "u8=0u8".to_owned())?;
    let mask = |phase: Option<Phase>| {
        Optimization::ALL
            .iter()
            .filter(|rule| phase.is_none_or(|wanted| wanted == rule.execution_phase()))
            .fold(0u128, |total, rule| total | bits[*rule as usize])
    };
    let default_mask = Optimization::DEFAULT_ENABLED
        .iter()
        .fold(0u128, |mask, rule| mask | bits[*rule as usize]);
    declarations.check(
        "OPT_DEFAULT_ENABLED_MASK",
        format!("u128={default_mask}u128"),
    )?;
    declarations.check("OPT_ALL_MASK", format!("u128={}u128", mask(None)))?;
    declarations.check(
        "OPT_POST_TERMINAL_MASK",
        format!("u128={}u128", mask(None) ^ mask(Some(Phase::Psi))),
    )?;
    for (phase, key) in [
        (Phase::Psi, "PSI"),
        (Phase::TargetOperations, "TARGET_OPERATIONS"),
        (Phase::SelectedLowering, "SELECTED_LOWERING"),
        (Phase::PreAllocation, "PRE_ALLOCATION"),
        (Phase::AllocationRecovery, "ALLOCATION_RECOVERY"),
        (Phase::PostAllocationMachine, "POST_ALLOCATION_MACHINE"),
        (Phase::FunctionRelativeLayout, "FUNCTION_RELATIVE_LAYOUT"),
    ] {
        declarations.check(&format!("OPT_PHASE_{key}"), format!("u8={}u8", phase as u8))?;
        declarations.check(
            &format!("OPT_PHASE_MASK_{key}"),
            format!("u128={}u128", mask(Some(phase))),
        )?;
    }
    declarations.check("OPT_NAME_POOL_LEN", format!("u64={}u64", names.len()))?;
    declarations.check("OPT_NAME_POOL", format!("[u8;{}]=\"{names}\"", names.len()))?;
    declarations.array("OPT_NAME_START", "u16", &starts)?;
    declarations.array("OPT_NAME_LEN", "u16", &lengths)?;
    declarations.array("OPT_PHASE_TABLE", "u8", &phases)?;
    declarations.array("OPT_PSI_TAG_TABLE", "u8", &psi_tags)?;
    declarations.array("PSI_TO_OPT_TABLE", "u8", &reverse)?;
    declarations.opt_bit(&bits)?;
    if let Some((name, _)) = declarations.constants.first() {
        return Err(format!("{CATALOG}: unexpected constant {name}"));
    }
    Ok(json!({"scope":"Build selection metadata only","rules":entries}))
}

// Parse actual declarations, preserving literal contents while ignoring trivia.
// Array types contain a semicolon, so only terminate after the initializer.
struct Declarations {
    constants: Vec<(String, String)>,
    opt_bit: Option<(String, Vec<(String, String)>)>,
}

impl Declarations {
    fn parse(source: &str) -> Result<Self, String> {
        let parsed =
            omega_source::parse_text(source).map_err(|error| format!("{CATALOG}: {error:?}"))?;
        let stream = &parsed.tokens;
        let mut tokens = (0..stream.len())
            .filter(|&index| !stream.is_trivia(index))
            .map(|index| {
                let span = stream.span(index);
                &source[span.start..span.end]
            });
        let mut constants = Vec::new();
        let mut opt_bit = None;
        while let Some(token) = tokens.next() {
            if token == "const" {
                let name = tokens.next().ok_or("missing constant name")?;
                if tokens.next() != Some(":") {
                    return Err(format!("missing type for {name}"));
                }
                let mut value = String::new();
                for part in tokens.by_ref() {
                    if part == ";" && value.contains('=') {
                        break;
                    }
                    value.push_str(part);
                }
                constants.push((name.to_owned(), value));
            } else if token == "machine" {
                if tokens.next() != Some("opt_bit") {
                    continue;
                }
                if opt_bit.is_some() {
                    return Err(format!("{CATALOG}: duplicate opt_bit"));
                }
                let mut header = String::new();
                for part in tokens.by_ref() {
                    header.push_str(part);
                    if part == "{" {
                        break;
                    }
                }
                if tokens.next() != Some("transition")
                    || tokens.next() != Some("tag")
                    || tokens.next() != Some("{")
                {
                    return Err(format!("{CATALOG}: invalid opt_bit body"));
                }
                let mut arms = Vec::new();
                loop {
                    let key = tokens
                        .next()
                        .ok_or_else(|| format!("{CATALOG}: unterminated opt_bit"))?;
                    if key == "}" {
                        break;
                    }
                    if tokens.next() != Some("->") {
                        return Err(format!("{CATALOG}: invalid opt_bit arm for {key}"));
                    }
                    let value = tokens
                        .next()
                        .ok_or_else(|| format!("{CATALOG}: missing opt_bit value for {key}"))?;
                    arms.push((key.to_owned(), value.to_owned()));
                    match tokens.next() {
                        Some(",") => continue,
                        Some("}") => break,
                        _ => return Err(format!("{CATALOG}: malformed opt_bit separator")),
                    }
                }
                if tokens.next() != Some("}") {
                    return Err(format!("{CATALOG}: unterminated opt_bit machine"));
                }
                opt_bit = Some((header, arms));
            }
        }
        Ok(Self { constants, opt_bit })
    }

    fn check(&mut self, name: &str, expected: String) -> Result<(), String> {
        let index = self
            .constants
            .iter()
            .position(|(key, _)| key == name)
            .ok_or_else(|| format!("{CATALOG}: missing {name}"))?;
        if self.constants.swap_remove(index).1 != expected {
            return Err(format!("{CATALOG}: mismatch in {name}"));
        }
        Ok(())
    }

    fn rule(&mut self, name: &str, tag: usize) -> Result<(), String> {
        let mut key = String::from("OPT");
        for letter in name.chars() {
            if letter.is_ascii_uppercase() {
                key.push('_');
            }
            key.push(letter.to_ascii_uppercase());
        }
        self.check(&key, format!("u8={tag}u8"))
    }

    fn array(
        &mut self,
        name: &str,
        kind: &str,
        values: &[impl std::fmt::Display],
    ) -> Result<(), String> {
        let items = values
            .iter()
            .map(|value| format!("{value}{kind}"))
            .collect::<Vec<_>>()
            .join(",");
        self.check(name, format!("[{kind};{}]=[{items}]", values.len()))
    }

    fn opt_bit(&mut self, bits: &[u128]) -> Result<(), String> {
        let (header, arms) = self
            .opt_bit
            .take()
            .ok_or_else(|| format!("{CATALOG}: missing opt_bit"))?;
        let max_tag = bits.len() - 1;
        let expected_header = format!("(tag:u8)->u128requirestag>=1u8&&tag<={max_tag}u8{{");
        if header != expected_header {
            return Err(format!("{CATALOG}: mismatch in opt_bit signature"));
        }
        let mut expected_arms: Vec<(String, String)> = bits
            .iter()
            .enumerate()
            .skip(1)
            .map(|(tag, bit)| (format!("{tag}u8"), format!("{bit}u128")))
            .collect();
        expected_arms.push(("_".to_owned(), "0u128".to_owned()));
        if arms != expected_arms {
            return Err(format!("{CATALOG}: mismatch in opt_bit"));
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    const TABLE: &str = include_str!(
        "../../../source-rust/subsystems/compiler/foundation/optimization-selections/rules.md"
    );
    const SOURCE: &str = include_str!(
        "../../../source/subsystems/compiler/foundation/optimization-selections/catalog.omg"
    );

    #[test]
    fn catalogs_agree_and_have_no_unimplemented_executors() {
        let report = compare(TABLE, SOURCE).unwrap();
        let entries = report["rules"].as_array().unwrap();
        assert_eq!(entries.len(), Optimization::ALL.len());
        assert_eq!(
            entries
                .iter()
                .filter(|entry| entry["status"] == "No executor")
                .count(),
            0
        );
    }

    #[test]
    fn reject_inventory_drift() {
        for (before, after) in [
            ("ControlFlowCleanup", "CopyPropagation"),
            ("| Psi |", "| PreAllocation |"),
            ("| Experimental |", "| Default |"),
            (
                "--disable-optimization ControlFlowCleanup",
                "--disable-optimization CopyPropagation",
            ),
        ] {
            let changed = TABLE.replacen(before, after, 1);
            assert_ne!(changed, TABLE);
            assert!(compare(&changed, SOURCE).is_err(), "{before}");
        }
        let first = TABLE.lines().find(|line| line.starts_with("| `")).unwrap();
        for replacement in [String::new(), format!("{first}\n{first}")] {
            assert!(compare(&TABLE.replacen(first, &replacement, 1), SOURCE).is_err());
        }
    }

    #[test]
    fn reject_mutated_tables_even_with_original_in_comment() {
        for key in [
            "OPT_NAME_START",
            "OPT_NAME_LEN",
            "OPT_PHASE_TABLE",
            "OPT_PSI_TAG_TABLE",
        ] {
            let start = SOURCE.find(&format!("const {key}:")).unwrap();
            let original = &SOURCE[start..];
            let (prefix, elements) = original.split_once("= [").unwrap();
            let mutated = elements.replacen('0', "1", 1);
            let changed = format!("{}// {prefix}= [0\n{prefix}= [{mutated}", &SOURCE[..start]);
            assert!(compare(TABLE, &changed).unwrap_err().contains(key), "{key}");
        }
        let start = SOURCE.find("1u8 -> 2u128,").unwrap();
        let changed = format!(
            "{}// 1u8 -> 2u128,\n1u8 -> 4u128,{}",
            &SOURCE[..start],
            &SOURCE[start + "1u8 -> 2u128,".len()..]
        );
        assert!(compare(TABLE, &changed).unwrap_err().contains("opt_bit"));
    }

    #[test]
    fn reject_catalog_drift() {
        for (before, after) in [
            (
                "OPT_CONTROL_FLOW_CLEANUP: u8 = 1u8",
                "OPT_CONTROL_FLOW_CLEANUP: u8 = 2u8",
            ),
            ("ControlFlowCleanup", "ControlFlowCleanUp"),
            ("OPT_CONTROL_FLOW_CLEANUP", "OPT_CONTROLFLOW_CLEANUP"),
            (
                "OPT_PHASE_MASK_PSI: u128 = ",
                "OPT_PHASE_MASK_PSI: u128 = 1",
            ),
            (
                "OPT_DEFAULT_ENABLED_MASK: u128 = ",
                "OPT_DEFAULT_ENABLED_MASK: u128 = 1",
            ),
            ("18u16", "19u16"),
            ("34u8, 35u8", "35u8, 34u8"),
            ("public const OPT_COUNT", "// public const OPT_COUNT"),
            ("2u128,", "4u128,"),
            ("77u8 -> ", "76u8 -> "),
            (
                "151115727451828646838272u128,\n        _ -> 0u128",
                "151115727451828646838272u128,\n        _ -> 1u128",
            ),
            ("public machine opt_bit", "public machine opt_bit_moved"),
        ] {
            let changed = SOURCE.replacen(before, after, 1);
            assert_ne!(changed, SOURCE);
            assert!(compare(TABLE, &changed).is_err(), "{before}");
        }
    }
}
