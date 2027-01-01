// Publishes lowered Stage 05 Build declaration operands into `ProductDeclarationOperand` graphs for the `build` module without reading source text or syntax trees.
use crate::declaration_selection::ProductDeclarationOperand;
use crate::declaration_selection::product_operands::{
    ProductArrayLength, ProductOperandConstraint, ProductOperandName, ProductOperandType,
    ProductStaticApplication, ProductStaticOperand, ProductStaticOperandGraph,
};
use terminal_check_tables::program::{LoweredBuildOperand, LoweredBuildType};

fn name((text, source_span): &(Box<str>, source_text::SourceSpan)) -> ProductOperandName {
    ProductOperandName {
        text: text.clone(),
        source_span: *source_span,
        ..Default::default()
    }
}

fn capture_type(
    lowered_type: &LoweredBuildType,
    graph: &mut ProductStaticOperandGraph,
) -> arena::Handle<ProductOperandType> {
    let node = match lowered_type {
        LoweredBuildType::Unit => ProductOperandType::Unit,
        LoweredBuildType::Named(text, span) => {
            let ident = graph.names.insert(ProductOperandName {
                text: text.clone(),
                source_span: *span,
                ..Default::default()
            });
            ProductOperandType::Named(ident)
        }
        LoweredBuildType::Generic {
            name: base_name,
            lifetimes,
            arguments,
        } => {
            let base = graph.names.insert(name(base_name));
            let lifetime_handles = graph.names.insert_many(lifetimes.iter().map(name));
            let argument_handles = arguments
                .iter()
                .map(|argument| capture_type(argument, graph))
                .collect::<Vec<_>>();
            ProductOperandType::Generic {
                name: base,
                lifetimes: lifetime_handles,
                arguments: graph.type_arguments.insert_many(argument_handles),
            }
        }
        LoweredBuildType::Reference {
            referee,
            access,
            lifetime,
        } => {
            let target = capture_type(referee, graph);
            let lifetime_handle = lifetime
                .as_ref()
                .map(|lifetime_name| graph.names.insert(name(lifetime_name)));
            ProductOperandType::Reference {
                referee: target,
                access: *access,
                lifetime: lifetime_handle,
            }
        }
        LoweredBuildType::Array { element, length } => {
            let element_handle = capture_type(element, graph);
            ProductOperandType::Array {
                element: element_handle,
                length: ProductArrayLength::Literal(*length),
            }
        }
        LoweredBuildType::Slice(element) => {
            let element_handle = capture_type(element, graph);
            ProductOperandType::Slice(element_handle)
        }
        LoweredBuildType::Constrained { base, constraints } => {
            let base_handle = capture_type(base, graph);
            let constraint_nodes = constraints
                .iter()
                .map(|constraint| {
                    let ident = graph.names.insert(name(&constraint.name));
                    if constraint.arguments.is_empty() {
                        ProductOperandConstraint::Named(ident)
                    } else {
                        let argument_handles = constraint
                            .arguments
                            .iter()
                            .map(|argument| capture_type(argument, graph))
                            .collect::<Vec<_>>();
                        ProductOperandConstraint::Domain {
                            name: ident,
                            arguments: graph.type_arguments.insert_many(argument_handles),
                        }
                    }
                })
                .collect::<Vec<_>>();
            ProductOperandType::Constrained {
                base: base_handle,
                constraints: graph.constraints.insert_many(constraint_nodes),
            }
        }
        LoweredBuildType::ConstUnsigned(value) => {
            // @Volatile: must match `application_identity`'s canonical unsigned
            // integer wire tag (`integer3:u64<len>:<decimal>`) used when
            // comparing applied declaration identities.
            let spelling = value.to_string();
            let encoding = format!("integer3:u64{}:{spelling}", spelling.len());
            ProductOperandType::CanonicalConst(
                application_identity::const_value::CanonicalConstValue::new(
                    "u64", encoding, spelling,
                ),
            )
        }
        LoweredBuildType::ConstBool(value) => ProductOperandType::CanonicalConst(
            application_identity::const_value::CanonicalConstValue::boolean(*value),
        ),
    };
    graph.types.insert(node)
}

fn capture(
    operand: &LoweredBuildOperand,
    graph: &mut ProductStaticOperandGraph,
) -> arena::Handle<ProductStaticOperand> {
    let path = graph.names.insert_many(operand.path.iter().map(name));
    let mut selected = ProductStaticOperand {
        path,
        ..Default::default()
    };
    if let Some(structural_type) = &operand.structural_type {
        selected.structural_type = capture_type(structural_type, graph);
    } else if let Some((value, _)) = operand.const_unsigned {
        if let Some(type_name) = &operand.const_unsigned_type {
            let spelling = value.to_string();
            let encoding = format!(
                "integer{}:{type_name}{}:{spelling}",
                type_name.len(),
                spelling.len()
            );
            selected.structural_type = graph.types.insert(ProductOperandType::CanonicalConst(
                application_identity::const_value::CanonicalConstValue::new(
                    type_name.as_ref(),
                    encoding,
                    spelling,
                ),
            ));
        } else {
            selected.structural_type = capture_type(&LoweredBuildType::ConstUnsigned(value), graph);
        }
    }
    if let Some(application) = &operand.application {
        let arguments = application
            .arguments
            .iter()
            .map(|child| capture(child, graph))
            .collect::<Vec<_>>();
        let member = application
            .member
            .as_ref()
            .map(|member| capture(member, graph))
            .unwrap_or_default();
        selected.application = graph.applications.insert(ProductStaticApplication {
            arguments: graph.static_arguments.insert_many(arguments),
            lifetimes: graph
                .names
                .insert_many(application.lifetimes.iter().map(name)),
            member,
        });
    }
    graph.operands.insert(selected)
}

pub(crate) fn publish(operand: &LoweredBuildOperand) -> Result<ProductDeclarationOperand, String> {
    let (_, source_span) = operand
        .path
        .first()
        .ok_or("empty Build declaration operand")?;
    // Span starts as the path's first-to-last segment range; if the operand
    // carries a generic/member application, we widen it to cover the authored
    // application arguments recorded in the graph.
    let mut source_span = *source_span;
    source_span.span.end = operand.path.last().ok_or("empty Build operand")?.1.span.end;
    let path = operand
        .path
        .iter()
        .map(|(text, _)| text.as_ref())
        .collect::<Vec<_>>()
        .join("::");
    let application = if operand.application.is_some() {
        let mut graph = ProductStaticOperandGraph::default();
        graph.root = capture(operand, &mut graph);
        source_span = graph.authored_operand_span(source_span);
        Some(std::sync::Arc::new(graph))
    } else {
        None
    };
    Ok(ProductDeclarationOperand {
        path: path.into_boxed_str(),
        source_span,
        application,
    })
}
