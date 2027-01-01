// Assembly state owns one SSA slot per physical register. Keep the narrow
// carrier when no instruction can observe the upper half.
use super::*;
use language_core::inline_assembly::ASM_SCRATCH_SLOT_COUNT;

#[derive(Clone, Copy)]
pub(super) struct Register {
    pub slot: usize,
    pub storage: AsmRegisterView,
}

pub(super) struct RegisterBank {
    parents: [Option<Register>; ASM_SCRATCH_SLOT_COUNT],
}

pub(super) fn word_type(bits: u16) -> ValueType {
    ValueType::plain(ScalarType::Integer(
        IntegerType::new(IntegerSign::Unsigned, bits).expect("register width"),
    ))
}

pub(super) fn cast_word(value: Expression, target: ValueType, source: SourceOrigin) -> Expression {
    if value.result == Some(target) {
        return value;
    }
    Expression::new(
        ExpressionKind::Cast(std::sync::Arc::new(value)),
        Some(target),
        source,
    )
}

pub(super) fn view_of(
    lowerer: &BodyLowerer<'_, '_>,
    handle: ExpressionHandle,
) -> Option<AsmRegisterView> {
    bare_identifier(lowerer.context.syntax, handle).and_then(AsmRegisterView::from_name)
}

impl RegisterBank {
    pub fn allocate(
        lowerer: &mut BodyLowerer<'_, '_>,
        authored: &AuthoredAssembly,
        implicit: Option<AsmRegisterView>,
        out: &mut Vec<Statement>,
        scratch: &mut Vec<usize>,
    ) -> Checked<Self> {
        let mut views = [None; ASM_SCRATCH_SLOT_COUNT];
        if let Some(view) = implicit {
            record_view(&mut views, view);
        }
        authored.visit_operands(lowerer.context.syntax, |handle| {
            collect_views(lowerer.context.syntax, handle, &mut views);
        });
        let mut bank = Self {
            parents: [None; ASM_SCRATCH_SLOT_COUNT],
        };
        for (ident, _) in authored.registers.iter() {
            if let Some(view) = AsmRegisterView::from_name(ident.as_str(lowerer.context.syntax)) {
                record_view(&mut views, view);
            }
        }
        for (ident, handle) in authored.registers.iter() {
            let source = SourceOrigin::of(ident.source_span());
            let name = ident.as_str(lowerer.context.syntax);
            let view = AsmRegisterView::from_name(name).ok_or_else(||reject(lowerer.machine_id,source,
                format!("assembly `registers` binding `{name}` must name a modeled hardware register")))?;
            let index = usize::from(view.slot());
            let init = &mut bank.parents[index];
            if init.is_some() {
                return Err(reject(
                    lowerer.machine_id,
                    source,
                    format!("assembly `registers` binds `{name}` more than once"),
                ));
            }
            if !handle.is_valid() {
                return Err(reject(
                    lowerer.machine_id,
                    source,
                    "assembly register binding needs an initializer",
                ));
            }
            let mut value = lowerer.lower_expression(*handle)?;
            let expected = word_type(view.bits());
            lowerer.coerce_literal_expression(*handle, &mut value, expected);
            if value.result != Some(expected) {
                return Err(reject(
                    lowerer.machine_id,
                    source,
                    "assembly register initializer must match its unsigned register view",
                ));
            }
            let storage = views[index].expect("collected initializer");
            let carrier = word_type(storage.bits());
            let slot = lowerer.scope.push_local(carrier, None, storage.name());
            *init = Some(Register { slot, storage });
            scratch.push(slot);
            out.push(Statement::Bind {
                slot,
                value: cast_word(value, carrier, source),
            });
        }
        for storage in views.into_iter().flatten() {
            let index = usize::from(storage.slot());
            if bank.parents[index].is_some() {
                continue;
            }
            let carrier = word_type(storage.bits());
            let slot = lowerer.scope.push_local(carrier, None, storage.name());
            bank.parents[index] = Some(Register { slot, storage });
            scratch.push(slot);
            out.push(Statement::AssemblyRegister { slot });
        }
        Ok(bank)
    }

    pub fn iter(&self) -> impl Iterator<Item = Register> + '_ {
        self.parents.iter().flatten().copied()
    }

    pub fn parent(&self, view: AsmRegisterView) -> Register {
        self.parents[usize::from(view.slot())].expect("collected operand")
    }

    pub fn read(&self, view: AsmRegisterView, source: SourceOrigin) -> Expression {
        let Register { slot, storage } = self.parent(view);
        let carrier = word_type(storage.bits());
        let value = slot_expr(slot, carrier, source);
        if view == storage {
            return value;
        }
        let low = strict_bin(
            Strict::BitwiseAnd,
            None,
            value,
            u64_literal(u32::MAX.into(), source),
            carrier,
            source,
        );
        cast_word(low, word_type(view.bits()), source)
    }

    pub fn write(
        &self,
        view: AsmRegisterView,
        value: Expression,
        source: SourceOrigin,
    ) -> Statement {
        let Register { slot, storage } = self.parent(view);
        Statement::Bind {
            slot,
            value: cast_word(value, word_type(storage.bits()), source),
        }
    }
}

type Views = [Option<AsmRegisterView>; ASM_SCRATCH_SLOT_COUNT];

fn record_view(views: &mut Views, view: AsmRegisterView) {
    let parent = &mut views[usize::from(view.slot())];
    if parent.is_none() || view.bits() == 64 {
        *parent = Some(view);
    }
}

fn collect_views(syntax: &syntax_trees::SyntaxTrees, handle: ExpressionHandle, views: &mut Views) {
    if !handle.is_valid() {
        return;
    }
    match syntax.expressions.expression(handle) {
        ExpressionNode::Name {
            members,
            application: None,
        } => {
            if let [ident] = syntax.expressions.identifier_path_members(*members) {
                let name = ident.as_str(syntax);
                if let Some(view) = AsmRegisterView::from_name(name) {
                    record_view(views, view);
                }
            }
        }
        ExpressionNode::Unary(unary) => collect_views(syntax, unary.operand, views),
        ExpressionNode::Binary(bin) => {
            collect_views(syntax, bin.left, views);
            collect_views(syntax, bin.right, views);
        }
        ExpressionNode::Cast(cast_handle) => {
            collect_views(syntax, syntax.expressions.cast(*cast_handle).value, views)
        }
        ExpressionNode::Member(member_handle) => collect_views(
            syntax,
            syntax.expressions.member(*member_handle).receiver,
            views,
        ),
        ExpressionNode::Indexed(indexed) => {
            collect_views(syntax, indexed.collection, views);
            collect_views(syntax, indexed.index, views);
        }
        ExpressionNode::Match(_)
        | ExpressionNode::Block(_)
        | ExpressionNode::SavedSubject(_)
        | ExpressionNode::ArrayLiteral(_)
        | ExpressionNode::Atomic(_)
        | ExpressionNode::Boolean(_)
        | ExpressionNode::Call(_)
        | ExpressionNode::Float(_)
        | ExpressionNode::UndeterminedNaN(_)
        | ExpressionNode::Integer(_)
        | ExpressionNode::Membership(_)
        | ExpressionNode::Borrow(_)
        | ExpressionNode::Name { .. }
        | ExpressionNode::Range(_)
        | ExpressionNode::RequirementBinding(_)
        | ExpressionNode::StructLiteral(_)
        | ExpressionNode::String(_)
        | ExpressionNode::TypeExpression(_)
        | ExpressionNode::ZeroValue(_) => {}
    }
}
