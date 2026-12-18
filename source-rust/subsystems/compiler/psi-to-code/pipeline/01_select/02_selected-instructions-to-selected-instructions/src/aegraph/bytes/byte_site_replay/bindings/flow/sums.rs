// Support for `bindings::flow`: derives unsigned upper bounds and decrement
// headroom from original instructions and forced edges to discharge word adds.
use super::super::{ExactCarrier, Input, Site, Span};

impl Input {
    // Only called after a successful indexed keep with one retained exact
    // occurrence. On every execution satisfying that preserved unsigned
    // subtraction, its result is at most MAX - amount.
    pub(in crate::aegraph::byte_site_replay) fn record_kept_decrement(&mut self, span: &Span) {
        if span.width != 1 {
            return;
        }
        let position = self.blocks[span.block] + span.start;
        let row = &self.rows[position];
        let ([source], [destination]) = (row.reads.as_slice(), row.writes.as_slice()) else {
            return;
        };
        if self.reaches_sum(*source, position).is_none()
            || ![source, destination].iter().all(|&&index| {
                let register = &self.registers[index];
                register.definitions == 1 && register.unsigned_word && register.class == 0
            })
        {
            return;
        }
        if let Some(amount) = row
            .kind
            .strip_prefix("ExactSubtractI64Immediate{immediate:Unsigned(")
            .and_then(|fields| fields.split_once("),obligation:"))
            .and_then(|(value, _)| value.parse::<u64>().ok())
            && amount != 0
        {
            self.kept_decrements.push((position, amount));
        }
    }

    fn block_of_sum_operand(&self, position: usize) -> usize {
        self.blocks.partition_point(|&start| start <= position) - 1
    }

    fn reaches_sum(&self, source: usize, consumer: usize) -> Option<usize> {
        let register = &self.registers[source];
        if !register.integer || register.class != 0 || register.definitions != 1 {
            return None;
        }
        let writer = register.producer?;
        let block = self.block_of_sum_operand(writer);
        let target = self.block_of_sum_operand(consumer);
        (writer + 1 < self.blocks[block + 1]
            && if block == target {
                writer < consumer
            } else {
                self.flow.dominates(block, target)
            })
        .then_some(writer)
    }

    fn upper_at(
        &self,
        source: usize,
        consumer: usize,
        flags: u32,
        budget: &mut usize,
    ) -> Option<u64> {
        *budget = budget.checked_sub(1)?;
        let writer = self.reaches_sum(source, consumer)?;
        let row = &self.rows[writer];
        if let Some(bits) = self.registers[source].literal
            && row.reads.is_empty()
        {
            return Some(bits);
        }

        // A narrow destination on a copy is not a zero extension. Walk
        // back to the same full word that was compared on the forced edge.
        let mut block = self.block_of_sum_operand(consumer);
        let defining = self.block_of_sum_operand(writer);
        for _ in 0..self.flow.tests.len().min(64) {
            if block == self.flow.entry || block == defining {
                break;
            }
            let Some((parent, ordinal)) = self.flow.predecessors[block] else {
                break;
            };
            if let Some(test) = self.flow.tests[parent]
                && test.source == source
                && test.flags == flags
                && test.unsigned
                && (ordinal == 0) == test.taken_less
                && self
                    .flow
                    .dominates(parent, self.block_of_sum_operand(consumer))
                && self.reaches_sum(source, self.blocks[parent + 1] - 2) == Some(writer)
            {
                return u64::try_from(test.limit - 1).ok();
            }
            block = parent;
        }
        match (row.kind.as_str(), row.reads.as_slice()) {
            ("CopyI64", [parent]) => self.upper_at(*parent, writer, flags, budget),
            (kind, [left, right])
                if self.registers[source].unsigned_word
                    && (kind.starts_with("ExactAddI64{obligation:ObligationId(")
                        || kind.starts_with("ExactMultiplyI64{obligation:ObligationId(")) =>
            {
                let first = self.upper_at(*left, writer, flags, budget)?;
                let second = self.upper_at(*right, writer, flags, budget)?;
                if kind.starts_with("ExactAddI64{") {
                    first.checked_add(second)
                } else {
                    first.checked_mul(second)
                }
            }
            _ => None,
        }
    }

    pub(in super::super) fn sum_bounds(
        &self,
        site: &Site,
        flags: Option<&str>,
    ) -> Option<ExactCarrier> {
        if !site
            .reads
            .iter()
            .all(|&index| self.registers[index].unsigned_word)
        {
            return None;
        }
        let position = self.registers[site.writes[0]].producer?;
        match site.reads.as_slice() {
            [left, right] if site.kind.starts_with("ExactAddI64{") => {
                let flags = super::flag_unit(flags?)?;
                let mut budget = 64;
                let left = self.upper_at(*left, position, flags, &mut budget)?;
                let right = self.upper_at(*right, position, flags, &mut budget)?;
                Some(ExactCarrier::UnsignedSum { left, right })
            }
            [source]
                if site
                    .kind
                    .starts_with("ExactAddI64Immediate{immediate:Unsigned(") =>
            {
                let writer = self.reaches_sum(*source, position)?;
                let &(_, headroom) = self
                    .kept_decrements
                    .iter()
                    .find(|(row, _)| *row == writer)?;
                Some(ExactCarrier::UnsignedIncrement { headroom })
            }
            _ => None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::aegraph::byte_replay::correspondence::{Premises, verify};

    const WORD: &str = "Integer(IntegerType{kind:Fixed(Bits(64)),sign:Unsigned})";
    fn declarations(count: usize) -> String {
        (0..count)
            .map(|index| format!("{index}~0~{WORD}~Scratch~None~None~;"))
            .collect()
    }
    fn proof() -> String {
        format!(
            "obligation:ObligationId(1),accepted_fact:AcceptedObligationFactIdentity([{}])",
            ["7"; 32].join(",")
        )
    }
    fn check(
        input: &mut Input,
        block: usize,
        start: usize,
        position: usize,
        operands: &str,
    ) -> usize {
        let witness = format!(
            "0![]!!{position}~{}~{operands}~0~4~[]~[]~[]~;!!",
            input.rows[position].kind
        );
        let mut premises = Premises {
            flags: Some("RegisterUnitId(97)"),
            exact_origins: Some(Vec::new()),
            ..Default::default()
        };
        let span = Span {
            visit: 1,
            target: 1,
            block,
            start,
            width: 1,
        };
        input.consume(&span, &witness, &mut premises);
        verify(&witness, 1, "rewrite 4 0 empty/ empty", &premises, false).unwrap()[3]
    }

    #[test]
    fn erased_increment_requires_the_preserved_subtraction_and_enough_room() {
        let check_increment = |amount: u64, keep: bool, source: usize| {
            let proof = proof();
            let stream = format!(
                "{}!Load64{{byte_offset:8}}~3,~0,~;ExactSubtractI64Immediate{{immediate:Unsigned(2),{proof}}}~0,~1,~;ExactAddI64Immediate{{immediate:Unsigned({amount}),{proof}}}~{source},~2,~;ReturnScalar~~~;!!flow2~0;3~stop~~2~[]~[]~[]~[]~[]~[];",
                declarations(4)
            );
            let mut input = Input::new(1, 1, "b0,p1,p2,t3,", &stream);
            if keep {
                input.record_kept_decrement(&Span {
                    visit: 1,
                    target: 1,
                    block: 0,
                    start: 1,
                    width: 1,
                });
            }
            check(&mut input, 0, 2, 2, &format!("{source}.0.Use,2.0.Def,"))
        };
        assert_eq!(check_increment(1, true, 1), 1);
        assert_eq!(check_increment(2, true, 1), 1);
        assert_eq!(check_increment(3, true, 1), 0);
        assert_eq!(check_increment(1, false, 1), 0);
        assert_eq!(check_increment(1, true, 0), 0);
    }

    #[test]
    fn erased_double_needs_a_guard_on_the_full_product_input() {
        let proof = proof();
        let original = format!(
            "{}!Load64{{byte_offset:0}}~6,~0,~;MaterializeI64{{value:Unsigned(65535)}}~~1,~;CompareI64~1,0,~~;ConditionalBranchU64LessThan~~~;CopyI64~0,~2,~;ExactMultiplyI64{{{proof}}}~2,2,~3,~;ExactAddI64{{{proof}}}~3,3,~4,~;ReturnScalar~~~;ReturnScalar~~~;!!flow2~0;3~ult,2,1~2,1,~2~[]~[RegisterUnitId(97)]~[]~[RegisterUnitId(97),RegisterUnitId(100)]~[RegisterUnitId(100)]~[];7~stop~~6~[]~[]~[]~[]~[]~[];8~stop~~~[]~[]~[]~[]~[]~[];",
            declarations(7)
        );
        let double = |stream: &str| {
            let mut input = Input::new(1, 1, "b0,p1,b2,t3,p4,p5,p6,t7,t8,", stream);
            check(&mut input, 1, 2, 6, "3.0.Use,3.0.Use,4.0.Def,")
        };
        assert_eq!(double(&original), 1);
        let signed = original.replace(
            &format!("3~0~{WORD}"),
            &format!("3~0~{}", WORD.replace("Unsigned", "Signed")),
        );
        assert_eq!(double(&signed), 0);
        for (from, to) in [
            ("~1,0,~~", "~0,1,~~"),
            ("CompareI64~", "~"),
            ("65535", "4000000000"),
            ("65535", "18446744073709551615"),
            ("~ult,2,1~2,1,", "~ult,1,2~1,2,"),
            ("RegisterUnitId(97),", "RegisterUnitId(96),"),
            ("CopyI64~0,", "CopyI64~5,"),
        ] {
            assert_eq!(double(&original.replace(from, to)), 0, "{from}");
        }
    }
}
