//! Publish the lowered names as declaration requests in the Build companion.
//! No source lookup or syntax tree is needed at this boundary.
use crate::declaration_selection::ProductDeclarationOperand;
use crate::declaration_selection::product_operands::{
    ProductOperandName, ProductStaticApplication, ProductStaticOperand, ProductStaticOperandGraph,
};
use terminal_check_tables::program::LoweredBuildOperand;

fn name((text, source_span): &(String, source_text::SourceSpan)) -> ProductOperandName {
    ProductOperandName {
        text: text.clone(),
        source_span: *source_span,
        ..Default::default()
    }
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
    let mut source_span = *source_span;
    source_span.span.end = operand.path.last().ok_or("empty Build operand")?.1.span.end;
    let path = operand
        .path
        .iter()
        .map(|(text, _)| text.as_str())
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
        path,
        source_span,
        application,
    })
}
