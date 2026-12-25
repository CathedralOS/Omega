//! Shared fact view for declaration formation and control-flow joins.
use semantic_vocabulary::Proposition;

/// Append the facts implied by this premise in source order. Alternatives,
/// implications and quantified propositions remain indivisible.
pub(crate) fn append<'a>(premise: &'a Proposition, facts: &mut Vec<&'a Proposition>) {
    let Proposition::Conjunction(parts) = premise else {
        facts.push(premise);
        return;
    };
    let mut pending = vec![parts.iter()];
    while let Some(siblings) = pending.last_mut() {
        match siblings.next() {
            Some(Proposition::Conjunction(nested)) => pending.push(nested.iter()),
            Some(leaf) => facts.push(leaf),
            None => {
                pending.pop();
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn nested_facts_append_in_order_and_keep_alternatives_whole() {
        let alternatives =
            Proposition::Disjunction(vec![Proposition::Truth, Proposition::Falsehood]);
        let premise = Proposition::Conjunction(vec![
            Proposition::Conjunction(vec![Proposition::Truth, alternatives.clone()]),
            Proposition::Conjunction(vec![]),
            Proposition::Falsehood,
        ]);
        let previous = Proposition::Falsehood;
        let mut facts = vec![&previous];
        append(&premise, &mut facts);
        assert_eq!(
            facts,
            [
                &Proposition::Falsehood,
                &Proposition::Truth,
                &alternatives,
                &Proposition::Falsehood
            ]
        );
    }
}
