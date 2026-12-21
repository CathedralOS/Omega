/*
Support module for qualification: cross-checks the Rust `Optimization::ALL`
selection vocabulary against both the Markdown table in `rules.md` and the
Omega-side constant tables and bit selection in `catalog.omg` (parsed via `omega_source` so
commented-out lines cannot mask drift). Checks Build selection metadata only;
it does not certify any rewrite or cover baseline passes outside Build
selection.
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
    let bit = |rule: &Optimization| 1u128 << (*rule as usize);
    let mask = |phase: Option<Phase>| {
        Optimization::ALL
            .iter()
            .filter(|rule| phase.is_none_or(|wanted| wanted == rule.execution_phase()))
            .fold(0u128, |total, rule| total | bit(rule))
    };
    let default_mask = Optimization::DEFAULT_ENABLED
        .iter()
        .fold(0u128, |mask, rule| mask | bit(rule));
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
    if let Some((name, _)) = declarations.0.first() {
        return Err(format!("{CATALOG}: unexpected constant {name}"));
    }
    Ok(json!({"scope":"Build selection metadata only","rules":entries}))
}

// Parse actual declarations, preserving literal contents while ignoring trivia.
// Array types contain a semicolon, so only terminate after the initializer.
struct Declarations(Vec<(String, String)>);

impl Declarations {
    fn tokens(source: &str) -> Result<Vec<&str>, String> {
        let parsed =
            omega_source::parse_text(source).map_err(|error| format!("{CATALOG}: {error:?}"))?;
        let stream = &parsed.tokens;
        Ok((0..stream.len())
            .filter(|&index| !stream.is_trivia(index))
            .map(|index| {
                let span = stream.span(index);
                &source[span.start..span.end]
            })
            .collect())
    }

    fn parse(source: &str) -> Result<Self, String> {
        // Verify the selection domain along with the bit expression. The shift
        // must never wrap for any tag in the inventory.
        let count = Optimization::ALL.len();
        let definition = format!(
            "public machine opt_bit(tag: u8) -> u128 requires tag >= 1u8 && tag <= {count}u8 {{ 1u128 <<% (tag as u128) }}"
        );
        let expected = Self::tokens(&definition)?;
        let catalog = Self::tokens(source)?;
        let mut definitions = catalog
            .windows(2)
            .enumerate()
            .filter(|(_, pair)| *pair == ["machine", "opt_bit"]);
        let Some((index, _)) = definitions.next() else {
            return Err(format!("{CATALOG}: missing opt_bit"));
        };
        if count >= u128::BITS as usize
            || index == 0
            || definitions.next().is_some()
            || !catalog[index - 1..].starts_with(&expected)
        {
            return Err(format!("{CATALOG}: mismatch in opt_bit"));
        }
        let mut tokens = catalog.into_iter();
        let mut constants = Vec::new();
        while let Some(token) = tokens.next() {
            if token != "const" {
                continue;
            }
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
        }
        Ok(Self(constants))
    }

    fn check(&mut self, name: &str, expected: String) -> Result<(), String> {
        let index = self
            .0
            .iter()
            .position(|(key, _)| key == name)
            .ok_or_else(|| format!("{CATALOG}: missing {name}"))?;
        if self.0.swap_remove(index).1 != expected {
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
            "PSI_TO_OPT_TABLE",
        ] {
            let start = SOURCE.find(&format!("const {key}:")).unwrap();
            let original = &SOURCE[start..];
            let (prefix, elements) = original.split_once("= [").unwrap();
            let mutated = elements.replacen('0', "1", 1);
            let changed = format!("{}// {prefix}= [0\n{prefix}= [{mutated}", &SOURCE[..start]);
            assert!(compare(TABLE, &changed).unwrap_err().contains(key), "{key}");
        }
    }

    #[test]
    fn reject_shadowed_or_commented_out_opt_bit() {
        let bit = "1u128 <<% (tag as u128)";
        let changed = SOURCE.replacen(bit, &format!("0u128 // {bit}"), 1);
        let duplicate = format!("{SOURCE}\npublic machine opt_bit(tag: u8) -> u128 {{ 0u128 }}");
        for source in [changed, duplicate] {
            assert!(compare(TABLE, &source).unwrap_err().contains("opt_bit"));
        }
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
            ("1u128 <<% (tag as u128)", "2u128 <<% (tag as u128)"),
            ("public machine opt_bit(", "public machine retired_bit("),
            ("tag <= 77u8 {\n    1u128", "tag <= 76u8 {\n    1u128"),
        ] {
            let changed = SOURCE.replacen(before, after, 1);
            assert_ne!(changed, SOURCE);
            assert!(compare(TABLE, &changed).is_err(), "{before}");
        }
    }
}
