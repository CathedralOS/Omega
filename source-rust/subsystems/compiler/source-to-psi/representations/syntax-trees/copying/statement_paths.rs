// Zero-allocation inspection of receiver-member identifier chains on `SyntaxTrees`.

use crate::SyntaxTrees;
use crate::expression::{ExpressionHandle, ExpressionNode};
use crate::identifier::Identifier;

impl SyntaxTrees {
    /// Named transition targets have no receiver. A member always adds
    /// at least one segment, so classification need not walk its receiver.
    pub fn has_empty_receiver_path(&self, receiver: ExpressionHandle) -> bool {
        !receiver.is_valid()
            || (self.expressions.contains_expression(receiver)
                && matches!(self.expressions.expression(receiver), ExpressionNode::Name { members, application: None } if members.is_empty()))
    }

    /// Borrow the base in written order and walk its member suffix from
    /// leaf to root. Validate the chain before exposing either part.
    pub fn expression_identifier_path(
        &self,
        expression: ExpressionHandle,
    ) -> Option<(&[Identifier], impl ExactSizeIterator<Item = &Identifier>)> {
        let mut receiver = expression;
        let mut member_count = 0;
        let base = loop {
            if !receiver.is_valid() {
                break &[][..];
            }
            // Bound the walk by `expression_count()` so a corrupted cyclic
            // member chain returns `None` instead of looping forever, and
            // validate every hop up front so the lazy iterator below cannot fail.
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
                ExpressionNode::Member(member_handle) => {
                    member_count += 1;
                    receiver = self.expressions.member(*member_handle).receiver;
                }
                ExpressionNode::Match(_)
                | ExpressionNode::Block(_)
                | ExpressionNode::SavedSubject(_)
                | ExpressionNode::ArrayLiteral(_)
                | ExpressionNode::Atomic(_)
                | ExpressionNode::Binary(_)
                | ExpressionNode::Boolean(_)
                | ExpressionNode::Cast(_)
                | ExpressionNode::Call(_)
                | ExpressionNode::Float(_)
                | ExpressionNode::UndeterminedNaN(_)
                | ExpressionNode::Indexed(_)
                | ExpressionNode::Integer(_)
                | ExpressionNode::Membership(_)
                | ExpressionNode::Borrow(_)
                | ExpressionNode::Name { .. }
                | ExpressionNode::Range(_)
                | ExpressionNode::RequirementBinding(_)
                | ExpressionNode::StructLiteral(_)
                | ExpressionNode::String(_)
                | ExpressionNode::Unary(_)
                | ExpressionNode::TypeExpression(_)
                | ExpressionNode::ZeroValue(_) => return None,
            }
        };
        let mut receiver = expression;
        let suffix_rev = (0..member_count).map(move |_| {
            let ExpressionNode::Member(member_handle) = self.expressions.expression(receiver)
            else {
                unreachable!("validated receiver member")
            };
            let member = self.expressions.member(*member_handle);
            receiver = member.receiver;
            &member.member
        });
        Some((base, suffix_rev))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::expression::{StaticSymbolApplication, TableMemberExpression};
    use arena::HandleSpan;

    fn member(trees: &mut SyntaxTrees, receiver: ExpressionHandle, name: &str) -> ExpressionHandle {
        trees.expressions.insert_member_expression(
            TableMemberExpression {
                receiver,
                access_source_span: Default::default(),
                qualifier: None,
                member: Identifier::generated(name),
                position: None,
                case_variant: None,
            },
            Default::default(),
        )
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
        assert!(trees.has_empty_receiver_path(ExpressionHandle::invalid()));
        assert!(!trees.has_empty_receiver_path(base));
        assert!(!trees.has_empty_receiver_path(leaf));
        let (prefix, suffix_rev) = trees.expression_identifier_path(leaf).unwrap();
        assert!(
            prefix
                .iter()
                .map(|name| name.as_str(&trees))
                .eq(["module", "owner"])
        );
        assert!(
            suffix_rev
                .map(|name| name.as_str(&trees))
                .eq(["leaf", "field"])
        );
        let field = member(&mut trees, ExpressionHandle::invalid(), "field");
        let (prefix, mut suffix_rev) = trees.expression_identifier_path(field).unwrap();
        assert!(prefix.is_empty());
        assert_eq!(suffix_rev.next().unwrap().as_str(&trees), "field");
    }

    #[test]
    fn receiver_paths_reject_applied_bases_and_invalid_chains() {
        let mut trees = SyntaxTrees::default();
        let applied = trees.expressions.insert(ExpressionNode::Name {
            members: HandleSpan::empty(),
            application: Some(std::sync::Arc::new(StaticSymbolApplication {
                member: Default::default(),
                lifetime_arguments: std::sync::Arc::from([]),
                arguments: std::sync::Arc::from([]),
            })),
        });
        assert!(!trees.has_empty_receiver_path(applied));
        let leaf = member(&mut trees, applied, "leaf");
        assert!(trees.expression_identifier_path(leaf).is_none());
        let stale = ExpressionHandle::from_parts(leaf.arena_index(), leaf.generation() + 1);
        assert!(trees.expression_identifier_path(stale).is_none());
        let cycle = member(&mut trees, leaf, "cycle");
        let ExpressionNode::Member(member_handle) = *trees.expressions.expression(cycle) else {
            unreachable!()
        };
        trees.expressions.member_mut(member_handle).receiver = cycle;
        assert!(trees.expression_identifier_path(cycle).is_none());
    }
}
