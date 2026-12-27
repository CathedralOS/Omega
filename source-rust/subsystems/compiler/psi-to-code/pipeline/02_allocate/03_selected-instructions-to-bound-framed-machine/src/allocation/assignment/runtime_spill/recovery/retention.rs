// Opt-in research retention hints (`OMEGA_RESEARCH_RETENTION`) that compare
// spill priorities for associative chains and short live ranges without
// affecting allocation legality or candidate eligibility.
use selected_instructions::{
    SelectedBlockId, SelectedFunction, SelectedInstruction, SelectedInstructionKind as Kind,
    VirtualRegisterId,
};

#[derive(Default)]
pub(super) enum Retention {
    #[default]
    Off,
    Chain(Vec<bool>), // Indexed by VirtualRegisterId; true marks an intermediate associative chain link.
    Short(u64),       // Protects live ranges whose span is at most this many live points.
}

impl Retention {
    pub(super) fn observe(body: &SelectedFunction) -> Self {
        let Ok(mode) = std::env::var("OMEGA_RESEARCH_RETENTION") else {
            return Self::Off;
        };
        Self::scan(
            &mode,
            body.virtual_registers.len(),
            body.blocks
                .iter()
                .flat_map(|block| block.instructions.iter().map(move |row| (block.id, row))),
        )
    }

    fn scan<'rows>(
        mode: &str,
        registers: usize,
        rows: impl Iterator<Item = (SelectedBlockId, &'rows SelectedInstruction)>,
    ) -> Self {
        let mut policy = match mode {
            "chain" => Self::Chain(vec![false; registers]),
            "8" => Self::Short(8),
            "16" => Self::Short(16),
            _ => return Self::Off,
        };
        // Gate both policies on the exact same function population: only
        // activate once some intra-block associative chain reaches depth 4,
        // so chain-link protection and short-range protection are compared on
        // identical functions.
        let mut definitions = vec![None; registers];
        let mut eligible = false;
        for (block, row) in rows {
            let mut depth = 1usize;
            if matches!(
                row.kind,
                Kind::WrappingAddI64
                    | Kind::BitwiseXorI64
                    | Kind::BitwiseAndI64
                    | Kind::BitwiseOrI64
                    | Kind::WrappingMultiplyI64
            ) {
                for input in row.vreg_uses() {
                    let index = input.0 as usize;
                    if let Some((source, kind, previous)) = definitions[index]
                        && source == block
                        && kind == row.kind
                    {
                        if let Self::Chain(links) = &mut policy {
                            links[index] = true;
                        }
                        depth = depth.max(previous + 1);
                    }
                }
                eligible |= depth >= 4;
            }
            for output in row.vreg_defs() {
                definitions[output.0 as usize] = Some((block, row.kind, depth));
            }
        }
        if eligible { policy } else { Self::Off }
    }

    pub(super) fn protects(&self, register: VirtualRegisterId, span: u64) -> bool {
        match self {
            Self::Off => false,
            Self::Chain(links) => links.get(register.0 as usize).copied().unwrap_or(false),
            Self::Short(limit) => span <= *limit,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use register_model::{RegisterClassId, RegisterConstraintKey, RegisterOperandAccess};
    use selected_instructions::{SelectedInstructionId, SelectedOperand};

    fn sum(position: u32) -> SelectedInstruction {
        let operand = |operand, register, access| SelectedOperand {
            operand,
            virtual_register: VirtualRegisterId(register),
            access,
            class: RegisterClassId(0),
            fixed_view: None,
            tied_to: None,
            early_clobber: false,
        };
        SelectedInstruction {
            id: SelectedInstructionId(position),
            kind: Kind::WrappingAddI64,
            constraint: RegisterConstraintKey::instruction(0),
            operands: vec![
                operand(0, position, RegisterOperandAccess::Use),
                operand(1, 5, RegisterOperandAccess::Use),
                operand(2, position + 1, RegisterOperandAccess::Def),
            ]
            .into(),
            implicit_uses: Default::default(),
            implicit_defs: Default::default(),
            clobbers: Default::default(),
            provenance: Default::default(),
        }
    }

    #[test]
    fn compares_chain_links_and_short_ranges_on_the_same_function() {
        let rows = [sum(0), sum(1), sum(2), sum(3)];
        let scan =
            |mode| Retention::scan(mode, 6, rows.iter().map(|row| (SelectedBlockId(0), row)));
        let chain = scan("chain");
        for register in 0..=6 {
            assert_eq!(
                chain.protects(VirtualRegisterId(register), 20),
                (1..=3).contains(&register)
            );
        }
        for (mode, limit) in [("8", 8), ("16", 16)] {
            let short = scan(mode);
            assert!(short.protects(VirtualRegisterId(5), limit));
            assert!(!short.protects(VirtualRegisterId(1), limit + 1));
        }
        assert!(matches!(scan("invalid"), Retention::Off));
    }

    #[test]
    fn disconnected_rows_and_non_associative_operations_do_not_qualify() {
        let mut rows = [sum(0), sum(1), sum(2), sum(3)];
        for mode in ["chain", "8", "16"] {
            assert!(matches!(
                Retention::scan(
                    mode,
                    6,
                    rows.iter()
                        .enumerate()
                        .map(|(index, row)| (SelectedBlockId(u32::from(index >= 2)), row))
                ),
                Retention::Off
            ));
        }
        rows[1].kind = Kind::WrappingSubtractI64;
        assert!(matches!(
            Retention::scan("chain", 6, rows.iter().map(|row| (SelectedBlockId(0), row))),
            Retention::Off
        ));
    }
}
