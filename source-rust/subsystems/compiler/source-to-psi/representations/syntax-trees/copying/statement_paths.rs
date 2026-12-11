use crate::SyntaxTrees;

impl SyntaxTrees {
    pub fn expression_identifier_path(
        &self,
        mut expression: crate::expression::ExpressionHandle,
    ) -> Option<Vec<&crate::identifier::Identifier>> {
        use crate::expression::ExpressionNode;
        let mut suffix = Vec::new();
        loop {
            if !expression.is_valid() {
                suffix.reverse();
                return Some(suffix);
            }
            match self.expressions.expression(expression) {
                ExpressionNode::Name {
                    members,
                    application: None,
                } => {
                    let base = self.expressions.identifier_path_members(*members);
                    if suffix.is_empty() {
                        return Some(base.iter().collect());
                    }
                    let mut path = Vec::with_capacity(base.len() + suffix.len());
                    path.extend(base.iter());
                    path.extend(suffix.into_iter().rev());
                    return Some(path);
                }
                ExpressionNode::Member(member) => {
                    suffix.push(&member.member);
                    expression = member.receiver;
                }
                _ => return None,
            }
        }
    }
}
