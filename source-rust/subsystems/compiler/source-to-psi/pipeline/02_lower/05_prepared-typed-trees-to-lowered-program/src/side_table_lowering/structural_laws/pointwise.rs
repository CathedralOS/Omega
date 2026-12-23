// A dependent equality over an opaque subject can be checked for every
// observation function. Keep each subject (including field projections)
// independent. The final index stays a binder, never a sampled constant.
use super::*;
use syntax_trees::item::{MathematicalDefinitionBody, MathematicalTypeNode};
use syntax_trees::types::TypeReferenceNode;

#[derive(Clone, Copy)]
struct Predicate {
    symbol: u32,
    argument: ExpressionHandle,
    strict: bool,
}

fn predicate(context: &SideTableContext<'_>, expression: ExpressionHandle) -> Option<Predicate> {
    let syntax = context.syntax;
    let mut inner = expression;
    if let ExpressionNode::Name {
        members,
        application: Some(application),
    } = syntax.expressions.expression(expression)
    {
        if !super::super::access::library_member(
            context,
            syntax.expressions.identifier_path_members(*members),
            &["language", "core", "proof", "foundation"],
            "Squash",
        ) {
            return None;
        }
        let [argument] = application.arguments.as_ref() else {
            return None;
        };
        if !argument.type_reference.is_valid() {
            return None;
        }
        let TypeReferenceNode::ConstExpression(value) = syntax
            .type_references
            .type_reference(argument.type_reference)
        else {
            return None;
        };
        inner = *value;
    }
    let ExpressionNode::Call(call) = syntax.expressions.expression(inner) else {
        return None;
    };
    let [argument] = syntax.expressions.expression_handles(call.arguments) else {
        return None;
    };
    let symbol = call_target_machine_symbol(context, inner, call)?;
    let (_, handle) = context
        .resolved
        .mathematical_definitions
        .iter()
        .find(|(candidate, _)| candidate.raw() == symbol)?;
    let definition = syntax.root_mathematical_definition(*handle);
    (definition.type_parameters.is_empty()
        && matches!(
            definition.body,
            MathematicalDefinitionBody::DependentArrow { .. }
        ))
    .then_some(Predicate {
        symbol,
        argument: *argument,
        strict: inner != expression,
    })
}

fn local(syntax: &syntax_trees::SyntaxTrees, expression: ExpressionHandle) -> Option<&str> {
    let ExpressionNode::Name {
        members,
        application: None,
    } = syntax.expressions.expression(expression)
    else {
        return None;
    };
    let [name] = syntax.expressions.identifier_path_members(*members) else {
        return None;
    };
    Some(name.as_str(syntax))
}

#[derive(PartialEq, Eq)]
struct Subject<'syntax> {
    parameter: usize,
    field: Option<&'syntax str>,
}

fn subject<'syntax>(
    syntax: &'syntax syntax_trees::SyntaxTrees,
    state: &State,
    expression: ExpressionHandle,
) -> Option<Subject<'syntax>> {
    let (root, field) = match syntax.expressions.expression(expression) {
        ExpressionNode::Member(member_handle) => {
            let member = syntax.expressions.member(*member_handle);
            (member.receiver, Some(member.member.as_str(syntax)))
        }
        _ => (expression, None),
    };
    let name = local(syntax, root)?;
    let parameter = syntax
        .items
        .state_parameters(state.parameters)
        .iter()
        .position(|&handle| syntax.items.state_parameter(handle).name.as_str(syntax) == name)?;
    Some(Subject { parameter, field })
}

fn stored(
    context: &SideTableContext<'_>,
    state: &State,
    subject: &Subject<'_>,
    symbol: u32,
) -> Option<bool> {
    let syntax = context.syntax;
    let Some(field) = subject.field else {
        return Some(false);
    };
    let parameter = syntax
        .items
        .state_parameter(syntax.items.state_parameters(state.parameters)[subject.parameter]);
    let record = data_symbol(context, parameter.type_reference)?;
    let Item::Data(data) = syntax.items.item(context.item_for_symbol(record)?) else {
        return None;
    };
    if !data.type_parameters.is_empty() || !syntax.items.data_members(data.members).iter().any(|member| matches!(member,DataMember::Field(declaration) if declaration.name.as_str(syntax)==field)) {return None;}
    Some(
        syntax
            .items
            .proof_facts(data.requires_facts)
            .iter()
            .any(|fact| {
                let ProofFact::Expression(expression) = fact else {
                    return false;
                };
                predicate(context, *expression).is_some_and(|required| {
                    required.strict
                        && required.symbol == symbol
                        && local(syntax, required.argument) == Some(field)
                })
            }),
    )
}

pub(super) fn handles(
    context: &SideTableContext<'_>,
    facts: &[(CapabilityContractKind, ExpressionHandle)],
) -> bool {
    facts
        .iter()
        .any(|(_, expression)| predicate(context, *expression).is_some())
}

pub(super) fn append(
    context: &SideTableContext<'_>,
    carrier: &Inductive<'_>,
    signature: &mut MathematicalSignature,
    machine: &Machine,
    owner: u32,
    state: &State,
    facts: &[(CapabilityContractKind, ExpressionHandle)],
) -> Option<()> {
    let syntax = context.syntax;
    if !has_proof_signature(machine)
        || machine.boundary
        || machine.bodyless
        || !machine.nested_machines.is_empty()
        || state.return_type.is_valid()
    {
        return None;
    }
    let parameters = syntax.items.state_parameters(state.parameters);
    let index = syntax.items.state_parameter(*parameters.last()?);
    if data_symbol(context, index.type_reference) != Some(carrier.symbol)
        || parameters
            .iter()
            .any(|&handle| syntax.items.state_parameter(handle).is_mutable)
    {
        return None;
    }
    let index_name = index.name.as_str(syntax);
    let (predicate, conclusion, citation) = match (facts, syntax.items.statements(state.statements))
    {
        (
            [
                (CapabilityContractKind::Requires, premise),
                (CapabilityContractKind::Ensures, conclusion),
            ],
            [],
        ) => {
            let required = predicate(context, *premise)?;
            if required.strict
                || parameters.len() != 2
                || subject(syntax, state, required.argument)?
                    != (Subject {
                        parameter: 0,
                        field: None,
                    })
            {
                return None;
            }
            (required, *conclusion, None)
        }
        ([(CapabilityContractKind::Ensures, conclusion)], [statement]) => {
            let needed = predicate(context, *conclusion)?;
            let StatementNode::Call(step) = syntax.statements.statement(*statement) else {
                return None;
            };
            let ExpressionNode::Call(call) = syntax.expressions.expression(step.expression) else {
                return None;
            };
            let [actual, at] = syntax.expressions.expression_handles(call.arguments) else {
                return None;
            };
            if local(syntax, *at)? != index_name {
                return None;
            }
            let target = call_target_machine_symbol(context, step.expression, call)?;
            let Item::Machine(callee) = syntax.items.item(context.item_for_symbol(target)?) else {
                return None;
            };
            let cited = proof_facts(syntax, callee, entry(syntax, callee)?)?;
            let [
                (CapabilityContractKind::Requires, required),
                (CapabilityContractKind::Ensures, _),
            ] = cited.as_slice()
            else {
                return None;
            };
            if predicate(context, *required)?.symbol != needed.symbol {
                return None;
            }
            (
                needed,
                *conclusion,
                Some((
                    find_existing_law_statement(signature, target)?,
                    subject(syntax, state, *actual)?,
                )),
            )
        }
        _ => return None,
    };
    let (_, handle) = context
        .resolved
        .mathematical_definitions
        .iter()
        .find(|(candidate, _)| candidate.raw() == predicate.symbol)?;
    let definition = syntax.root_mathematical_definition(*handle);
    let MathematicalDefinitionBody::DependentArrow { binders, body } = definition.body else {
        return None;
    };
    let [parameter] = syntax.items.mathematical_parameters(definition.parameters) else {
        return None;
    };
    let [binder] = syntax.items.mathematical_parameters(binders) else {
        return None;
    };
    let binder = syntax.items.mathematical_parameter(*binder);
    let MathematicalTypeNode::Ordinary(reference) = syntax.items.mathematical_type(binder.ty)
    else {
        return None;
    };
    if data_symbol(context, *reference).or_else(|| {
        context
            .resolved
            .type_symbol(context.dense_index, *reference)
            .map(|symbol| symbol.raw())
    }) != Some(carrier.symbol)
    {
        return None;
    }
    let mut subjects = vec![subject(syntax, state, predicate.argument)?];
    let mut citations = Vec::new();
    if let Some((statement, actual)) = citation {
        if subjects[0] != actual {
            subjects.push(actual);
        }
        citations.push(Citation {
            evidence: Evidence::Statement(statement),
            arguments: vec![
                signature.arena.insert(Term::Variable(1)),
                signature.arena.insert(Term::Variable(0)),
            ],
            descent: None,
        });
    }
    let domain = signature.arena.insert(Term::Constant {
        declaration: carrier.data,
        levels: Vec::new(),
    });
    let mut reader = Reader {
        context,
        carrier,
        signature,
        binders: Vec::new(),
        applications: Vec::new(),
        declared_functions: Vec::new(),
        inline_reduce: true,
    };
    let mut premises = Vec::new();
    let mut goal = None;
    let count = subjects.len() + 1;
    for (slot, input) in subjects.iter().enumerate() {
        let bindings = [
            (
                syntax
                    .items
                    .mathematical_parameter(*parameter)
                    .name
                    .as_str(syntax)
                    .to_owned(),
                Value::Family(slot),
            ),
            (
                binder.name.as_str(syntax).to_owned(),
                Value::Term(Operand::Formal(count)),
            ),
        ];
        let equation = lower_clause_equation(&mut reader, body, &bindings)?;
        let codomain = carrier.equation(reader.signature, &equation, count + 1);
        let arrow = reader.signature.arena.insert(Term::Pi { domain, codomain });
        if citations.is_empty() {
            premises.push(arrow);
            let bindings = [
                (
                    syntax
                        .items
                        .state_parameter(parameters[0])
                        .name
                        .as_str(syntax)
                        .to_owned(),
                    Value::Family(slot),
                ),
                (
                    index_name.to_owned(),
                    Value::Term(Operand::Formal(count - 1)),
                ),
            ];
            let result = lower_clause_equation(&mut reader, conclusion, &bindings)?;
            goal = Some(carrier.equation(reader.signature, &result, count));
        } else {
            let strict = reader.signature.arena.insert(Term::Squash { ty: arrow });
            if stored(context, state, input, predicate.symbol)? {
                premises.push(strict);
            }
            if slot == 0 {
                goal = Some(if predicate.strict { strict } else { arrow });
            }
        }
    }
    let [(_, _, None, output)] = reader.applications.as_slice() else {
        return None;
    };
    let codomain = reader.signature.arena.insert(Term::Constant {
        declaration: *output,
        levels: Vec::new(),
    });
    let function = reader.signature.arena.insert(Term::Pi { domain, codomain });
    let mut formals = vec![function; subjects.len()];
    formals.push(domain);
    let goal = goal?;
    let proposition = statement(signature, &formals, &premises, goal);
    let position = signature.declarations.len() as u32;
    let name = machine.name.as_str(syntax).to_owned();
    signature.entries.push(SignatureEntry {
        kind: SignatureEntryKind::Statement {
            law: signature.laws.len() as u32,
        },
        name: name.clone(),
    });
    signature
        .declarations
        .push(Declaration::assumption(0, proposition));
    let mut formal_names = subjects
        .iter()
        .map(|input| {
            input
                .field
                .unwrap_or_else(|| {
                    syntax
                        .items
                        .state_parameter(parameters[input.parameter])
                        .name
                        .as_str(syntax)
                })
                .to_owned()
        })
        .collect::<Vec<_>>();
    formal_names.push(index_name.to_owned());
    signature.laws.push(Law {
        machine: SymbolHandle::from_parts(owner, 1),
        clause: 0,
        statement: position,
        formals,
        premises,
        goal,
        declared: None,
        proof: LawProof::Direct(LawCase {
            citations,
            ..LawCase::default()
        }),
        formal_names,
        machine_name: name,
        text: render_expr_text(syntax, conclusion),
        source: Some(machine.name.source_span()),
    });
    Some(())
}
