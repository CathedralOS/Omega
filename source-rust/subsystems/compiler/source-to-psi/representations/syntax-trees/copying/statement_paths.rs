use crate::SyntaxTrees;
use crate::expression::{ExpressionHandle, ExpressionNode};
use crate::identifier::Identifier;

/// A validated receiver path. The base is already contiguous in the syntax
/// table. Each member points back to its receiver, from leaf to root.
#[derive(Clone, Copy)]
pub struct ExpressionIdentifierPath<'syntax> {
    trees: &'syntax SyntaxTrees,
    base: &'syntax [Identifier],
    leaf: ExpressionHandle,
    member_count: usize,
}

impl<'syntax> ExpressionIdentifierPath<'syntax> {
    pub fn is_empty(&self) -> bool {
        self.member_count == 0 && self.base.is_empty()
    }

    pub fn first(self) -> Option<&'syntax Identifier> {
        self.base.first().or_else(|| self.reversed().last())
    }

    /// Walk directly into the destination span, which can then be reversed
    /// in place. The immutable borrow keeps the validated chain intact.
    pub fn reversed(self) -> impl Iterator<Item = &'syntax Identifier> {
        let mut receiver = self.leaf;
        (0..self.member_count)
            .map(move |_| {
                let ExpressionNode::Member(member) = self.trees.expressions.expression(receiver)
                else {
                    unreachable!("validated receiver member")
                };
                receiver = member.receiver;
                &member.member
            })
            .chain(self.base.iter().rev())
    }
}

impl SyntaxTrees {
    pub fn expression_identifier_path(
        &self,
        expression: ExpressionHandle,
    ) -> Option<ExpressionIdentifierPath<'_>> {
        let mut receiver = expression;
        let mut member_count = 0;
        let base = loop {
            if !receiver.is_valid() {
                break &[][..];
            }
            if member_count >= self.expressions.expression_count()
                || !self.expressions.contains_expression(receiver)
            {
                return None;
            }
            match self.expressions.expression(receiver) {
                ExpressionNode::Name {
                    members,
                    application: None,
                } => {
                    break self.expressions.identifier_path_members(*members);
                }
                ExpressionNode::Member(member) => {
                    member_count += 1;
                    receiver = member.receiver;
                }
                _ => return None,
            }
        };
        Some(ExpressionIdentifierPath {
            trees: self,
            base,
            leaf: expression,
            member_count,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::expression::{StaticSymbolApplication, TableMemberExpression};
    use arena::HandleSpan;

    fn member(trees: &mut SyntaxTrees, receiver: ExpressionHandle, name: &str) -> ExpressionHandle {
        trees
            .expressions
            .insert(ExpressionNode::Member(TableMemberExpression {
                receiver,
                access_source_span: Default::default(),
                qualifier: None,
                member: Identifier::generated(name),
                position: None,
                case_variant: None,
            }))
    }

    #[test]
    fn receiver_paths_keep_the_base_and_every_projection() {
        let mut trees = SyntaxTrees::default();
        let mut members = HandleSpan::empty();
        for name in ["module", "owner"] {
            trees
                .expressions
                .append_identifier_path_member_to_span(&mut members, Identifier::generated(name));
        }
        let base = trees.expressions.insert(ExpressionNode::Name {
            members,
            application: None,
        });
        let field = member(&mut trees, base, "field");
        let leaf = member(&mut trees, field, "leaf");
        let path = trees.expression_identifier_path(leaf).unwrap();
        assert_eq!(path.first().unwrap().as_str(&trees), "module");
        assert!(
            path.reversed()
                .map(|name| name.as_str(&trees))
                .eq(["leaf", "field", "owner", "module"])
        );
        assert!(
            trees
                .expression_identifier_path(ExpressionHandle::invalid())
                .unwrap()
                .is_empty()
        );
        let field = member(&mut trees, ExpressionHandle::invalid(), "field");
        assert_eq!(
            trees
                .expression_identifier_path(field)
                .unwrap()
                .first()
                .unwrap()
                .as_str(&trees),
            "field"
        );
    }

    #[test]
    fn receiver_paths_reject_applied_bases_and_invalid_chains() {
        let mut trees = SyntaxTrees::default();
        let applied = trees.expressions.insert(ExpressionNode::Name {
            members: HandleSpan::empty(),
            application: Some(Box::new(StaticSymbolApplication {
                member: Default::default(),
                lifetime_arguments: Box::default(),
                arguments: Box::default(),
            })),
        });
        let leaf = member(&mut trees, applied, "leaf");
        assert!(trees.expression_identifier_path(leaf).is_none());
        let stale = ExpressionHandle::from_parts(leaf.arena_index(), leaf.generation() + 1);
        assert!(trees.expression_identifier_path(stale).is_none());
        let cycle = member(&mut trees, leaf, "cycle");
        let ExpressionNode::Member(mut member) = trees.expressions.expression(cycle).clone() else {
            unreachable!()
        };
        member.receiver = cycle;
        trees
            .expressions
            .replace_expression(cycle, ExpressionNode::Member(member));
        assert!(trees.expression_identifier_path(cycle).is_none());
    }
}
