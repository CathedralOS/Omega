// Support module for `propositions`: interns erased `IntegerMathTerm` trees
// (`Mathematics`) and `ClauseIdentity` graphs (`Identities`) over the shared
// machine-local `Terms` scalar table.
use super::arena::{INLINE_RECURSION_DEPTH, Rows, Slices, Span, postorder};
use super::scalar::{TermId, Terms};
use numerics::float_projection::FloatProjectionContractIdentity;
use numerics::float_semantics::FloatSemanticContractIdentity;
use semantic_vocabulary::{
    ClauseCarrier, ClauseDeclaration, ClauseIdentity, ClauseOperand, ClauseValue,
    FloatMeaningClauseOperand, FloatMeaningClauseValue, FloatMeaningSlot, IeeeFloatFormat,
    IntegerMathLiteral, IntegerMathTerm, IntegerType, MachineId, ProjectedClauseInput,
    StructuralCaseSubject, ValueId,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
enum Math {
    Literal(IntegerMathLiteral),
    Value(IntegerType, ValueId),
    Embed(TermId),
    Add(u32, u32),
    Subtract(u32, u32),
    Multiply(u32, u32),
    ShiftLeft(u32, u32),
    Quotient(u32, u32),
    Remainder(u32, u32),
}

#[derive(Debug, Clone, Default, Hash)]
pub(super) struct Mathematics(Rows<Math>);

impl Mathematics {
    fn append_children<'a>(term: &'a IntegerMathTerm, children: &mut Vec<&'a IntegerMathTerm>) {
        use IntegerMathTerm as T;
        match term {
            T::Add(a, b)
            | T::Subtract(a, b)
            | T::Multiply(a, b)
            | T::Quotient(a, b)
            | T::Remainder(a, b)
            | T::ShiftLeft { value: a, count: b } => children.extend([a.as_ref(), b.as_ref()]),
            T::IntegerLiteral(_) | T::MathValue { .. } | T::Embed(_) => {}
        }
    }

    pub fn share_body(&mut self) {
        self.0.share_body();
    }

    pub fn is_body_packed(&self) -> bool {
        self.0.is_body_packed()
    }

    pub fn pack_wave<'a>(items: impl Iterator<Item = &'a mut Self>) {
        Rows::pack_wave(items.map(|math| &mut math.0));
    }

    pub fn intern(&mut self, term: &IntegerMathTerm, terms: &mut Terms) -> u32 {
        self.intern_bounded(term, terms, INLINE_RECURSION_DEPTH)
    }

    fn intern_bounded(&mut self, term: &IntegerMathTerm, terms: &mut Terms, depth: u8) -> u32 {
        use IntegerMathTerm as T;
        if depth == 0 {
            return self.intern_iterative(term, terms);
        }
        let next = depth - 1;
        let node = match term {
            T::IntegerLiteral(value) => Math::Literal(*value),
            T::MathValue { source_type, value } => Math::Value(*source_type, *value),
            T::Embed(value) => Math::Embed(terms.intern(value)),
            T::Add(left, right) => Math::Add(
                self.intern_bounded(left, terms, next),
                self.intern_bounded(right, terms, next),
            ),
            T::Subtract(left, right) => Math::Subtract(
                self.intern_bounded(left, terms, next),
                self.intern_bounded(right, terms, next),
            ),
            T::Multiply(left, right) => Math::Multiply(
                self.intern_bounded(left, terms, next),
                self.intern_bounded(right, terms, next),
            ),
            T::ShiftLeft { value, count } => Math::ShiftLeft(
                self.intern_bounded(value, terms, next),
                self.intern_bounded(count, terms, next),
            ),
            T::Quotient(left, right) => Math::Quotient(
                self.intern_bounded(left, terms, next),
                self.intern_bounded(right, terms, next),
            ),
            T::Remainder(left, right) => Math::Remainder(
                self.intern_bounded(left, terms, next),
                self.intern_bounded(right, terms, next),
            ),
        };
        self.0.intern(node)
    }

    #[cold]
    fn intern_iterative(&mut self, term: &IntegerMathTerm, terms: &mut Terms) -> u32 {
        use IntegerMathTerm as T;
        postorder(term, Self::append_children, |term, output, count| {
            let start = output.len() - count;
            let ids = &output[start..];
            let node = match term {
                T::IntegerLiteral(value) => Math::Literal(*value),
                T::MathValue { source_type, value } => Math::Value(*source_type, *value),
                T::Embed(value) => Math::Embed(terms.intern(value)),
                T::Add(..) => Math::Add(ids[0], ids[1]),
                T::Subtract(..) => Math::Subtract(ids[0], ids[1]),
                T::Multiply(..) => Math::Multiply(ids[0], ids[1]),
                T::ShiftLeft { .. } => Math::ShiftLeft(ids[0], ids[1]),
                T::Quotient(..) => Math::Quotient(ids[0], ids[1]),
                T::Remainder(..) => Math::Remainder(ids[0], ids[1]),
            };
            output.truncate(start);
            self.0.intern(node)
        })
    }

    pub fn find(&self, term: &IntegerMathTerm, terms: &Terms) -> Option<u32> {
        self.find_bounded(term, terms, INLINE_RECURSION_DEPTH)
    }
    fn find_bounded(&self, term: &IntegerMathTerm, terms: &Terms, depth: u8) -> Option<u32> {
        use IntegerMathTerm as T;
        if depth == 0 {
            return self.find_iterative(term, terms);
        }
        let next = depth - 1;
        let node = match term {
            T::IntegerLiteral(value) => Math::Literal(*value),
            T::MathValue { source_type, value } => Math::Value(*source_type, *value),
            T::Embed(value) => Math::Embed(terms.find(value)?),
            T::Add(left, right) => Math::Add(
                self.find_bounded(left, terms, next)?,
                self.find_bounded(right, terms, next)?,
            ),
            T::Subtract(left, right) => Math::Subtract(
                self.find_bounded(left, terms, next)?,
                self.find_bounded(right, terms, next)?,
            ),
            T::Multiply(left, right) => Math::Multiply(
                self.find_bounded(left, terms, next)?,
                self.find_bounded(right, terms, next)?,
            ),
            T::ShiftLeft { value, count } => Math::ShiftLeft(
                self.find_bounded(value, terms, next)?,
                self.find_bounded(count, terms, next)?,
            ),
            T::Quotient(left, right) => Math::Quotient(
                self.find_bounded(left, terms, next)?,
                self.find_bounded(right, terms, next)?,
            ),
            T::Remainder(left, right) => Math::Remainder(
                self.find_bounded(left, terms, next)?,
                self.find_bounded(right, terms, next)?,
            ),
        };
        self.0.find(&node)
    }

    #[cold]
    fn find_iterative(&self, term: &IntegerMathTerm, terms: &Terms) -> Option<u32> {
        use IntegerMathTerm as T;
        postorder(term, Self::append_children, |term, output, count| {
            let start = output.len() - count;
            let ids: &[Option<u32>] = &output[start..];
            let result = (|| {
                let node = match term {
                    T::IntegerLiteral(value) => Math::Literal(*value),
                    T::MathValue { source_type, value } => Math::Value(*source_type, *value),
                    T::Embed(value) => Math::Embed(terms.find(value)?),
                    T::Add(..) => Math::Add(ids[0]?, ids[1]?),
                    T::Subtract(..) => Math::Subtract(ids[0]?, ids[1]?),
                    T::Multiply(..) => Math::Multiply(ids[0]?, ids[1]?),
                    T::ShiftLeft { .. } => Math::ShiftLeft(ids[0]?, ids[1]?),
                    T::Quotient(..) => Math::Quotient(ids[0]?, ids[1]?),
                    T::Remainder(..) => Math::Remainder(ids[0]?, ids[1]?),
                };
                self.0.find(&node)
            })();
            output.truncate(start);
            result
        })
    }

    pub fn term(&self, id: u32, terms: &Terms) -> IntegerMathTerm {
        self.term_bounded(id, terms, INLINE_RECURSION_DEPTH)
    }

    fn term_bounded(&self, id: u32, terms: &Terms, depth: u8) -> IntegerMathTerm {
        use IntegerMathTerm as T;
        if depth == 0 {
            return self.term_iterative(id, terms);
        }
        let next = depth - 1;
        match *self.0.get(id) {
            Math::Literal(literal) => T::IntegerLiteral(literal),
            Math::Value(source_type, value) => T::MathValue { source_type, value },
            Math::Embed(id) => T::Embed(Box::new(terms.term(id))),
            Math::Add(left, right) => T::Add(
                Box::new(self.term_bounded(left, terms, next)),
                Box::new(self.term_bounded(right, terms, next)),
            ),
            Math::Subtract(left, right) => T::Subtract(
                Box::new(self.term_bounded(left, terms, next)),
                Box::new(self.term_bounded(right, terms, next)),
            ),
            Math::Multiply(left, right) => T::Multiply(
                Box::new(self.term_bounded(left, terms, next)),
                Box::new(self.term_bounded(right, terms, next)),
            ),
            Math::ShiftLeft(left, right) => T::ShiftLeft {
                value: Box::new(self.term_bounded(left, terms, next)),
                count: Box::new(self.term_bounded(right, terms, next)),
            },
            Math::Quotient(left, right) => T::Quotient(
                Box::new(self.term_bounded(left, terms, next)),
                Box::new(self.term_bounded(right, terms, next)),
            ),
            Math::Remainder(left, right) => T::Remainder(
                Box::new(self.term_bounded(left, terms, next)),
                Box::new(self.term_bounded(right, terms, next)),
            ),
        }
    }

    #[cold]
    fn term_iterative(&self, id: u32, terms: &Terms) -> IntegerMathTerm {
        use IntegerMathTerm as T;
        postorder(
            id,
            |id, children| match *self.0.get(id) {
                Math::Add(left, right)
                | Math::Subtract(left, right)
                | Math::Multiply(left, right)
                | Math::ShiftLeft(left, right)
                | Math::Quotient(left, right)
                | Math::Remainder(left, right) => children.extend([left, right]),
                Math::Literal(_) | Math::Value(..) | Math::Embed(_) => {}
            },
            |id, output, count| {
                let start = output.len() - count;
                let mut children = output.drain(start..);
                let mut operand = || Box::new(children.next().expect("integer math operand"));
                match *self.0.get(id) {
                    Math::Literal(literal) => T::IntegerLiteral(literal),
                    Math::Value(source_type, value) => T::MathValue { source_type, value },
                    Math::Embed(id) => T::Embed(Box::new(terms.term(id))),
                    Math::Add(..) => T::Add(operand(), operand()),
                    Math::Subtract(..) => T::Subtract(operand(), operand()),
                    Math::Multiply(..) => T::Multiply(operand(), operand()),
                    Math::ShiftLeft(..) => T::ShiftLeft {
                        value: operand(),
                        count: operand(),
                    },
                    Math::Quotient(..) => T::Quotient(operand(), operand()),
                    Math::Remainder(..) => T::Remainder(operand(), operand()),
                }
            },
        )
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
enum MeaningOperand {
    Format(IeeeFloatFormat),
    Meaning(FloatMeaningSlot),
    Integer(TermId),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
enum Operand {
    Scalar(TermId),
    Input(u32),
    ProjectedInput(u32),
    Formal(u32),
    Application(ClauseDeclaration, Span),
    MathematicalApplication(MachineId, Span),
    Construction(Option<semantic_vocabulary::StructuralCaseId>, Span),
    CaseTest(semantic_vocabulary::StructuralCaseId, u32),
    Projection(TermId, FloatProjectionContractIdentity),
    Meaning(FloatSemanticContractIdentity, IeeeFloatFormat, Span),
    ByteContents(u32),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
struct Identity {
    values: Span, // Slice in `Identities::values` holding the identity's `ClauseValue` DAG.
    left: u32,    // Index into `values` for the left-hand side of the identity.
    right: u32,   // Index into `values` for the right-hand side of the identity.
}

#[derive(Debug, Clone, Default, Hash)]
pub(super) struct Identities {
    identity_rows: Rows<Identity>,
    inputs: Rows<StructuralCaseSubject>,
    projected_inputs: Rows<ProjectedClauseInput>,
    byte_contents: Rows<semantic_vocabulary::ByteContentsClauseValue>,
    arguments: Slices<u32>,
    operands: Slices<MeaningOperand>,
    values: Slices<(ClauseCarrier, Operand)>,
}

impl Identities {
    pub fn share_body(&mut self) {
        self.identity_rows.share_body();
        self.inputs.share_body();
        self.projected_inputs.share_body();
        self.byte_contents.share_body();
        self.arguments.share_body();
        self.operands.share_body();
        self.values.share_body();
    }

    pub fn is_body_packed(&self) -> bool {
        self.identity_rows.is_body_packed()
            && self.inputs.is_body_packed()
            && self.projected_inputs.is_body_packed()
            && self.byte_contents.is_body_packed()
            && self.arguments.is_body_packed()
            && self.operands.is_body_packed()
            && self.values.is_body_packed()
    }

    pub fn pack_wave(items: &mut [&mut Self]) {
        if items.iter().all(|identities| identities.is_body_packed()) {
            return;
        }
        Rows::pack_wave(items.iter_mut().map(|id| &mut id.identity_rows));
        Rows::pack_wave(items.iter_mut().map(|id| &mut id.inputs));
        Rows::pack_wave(items.iter_mut().map(|id| &mut id.projected_inputs));
        Rows::pack_wave(items.iter_mut().map(|id| &mut id.byte_contents));
        Slices::pack_wave(items.iter_mut().map(|id| &mut id.arguments));
        Slices::pack_wave(items.iter_mut().map(|id| &mut id.operands));
        Slices::pack_wave(items.iter_mut().map(|id| &mut id.values));
    }

    pub fn intern(&mut self, identity: &ClauseIdentity, terms: &mut Terms) -> u32 {
        let values: Vec<_> = identity
            .values
            .iter()
            .map(|value| {
                let operand = match &value.operand {
                    ClauseOperand::Scalar(term) => Operand::Scalar(terms.intern(term)),
                    ClauseOperand::ProjectedInput(input) => {
                        Operand::ProjectedInput(self.projected_inputs.intern_ref(input))
                    }
                    ClauseOperand::Input(input) => Operand::Input(self.inputs.intern_ref(input)),
                    ClauseOperand::Formal(formal) => Operand::Formal(*formal),
                    ClauseOperand::Application {
                        declaration,
                        arguments,
                    } => Operand::Application(*declaration, self.arguments.intern(arguments)),
                    ClauseOperand::MathematicalApplication { machine, arguments } => {
                        Operand::MathematicalApplication(*machine, self.arguments.intern(arguments))
                    }
                    ClauseOperand::Construction { case, arguments } => {
                        Operand::Construction(*case, self.arguments.intern(arguments))
                    }
                    ClauseOperand::CaseTest { case, subject } => Operand::CaseTest(*case, *subject),
                    ClauseOperand::FloatMeaning(FloatMeaningClauseValue::Projection {
                        source,
                        contract,
                    }) => Operand::Projection(terms.intern(source), *contract),
                    ClauseOperand::FloatMeaning(FloatMeaningClauseValue::Application {
                        contract,
                        format,
                        operands,
                    }) => {
                        let operands: Vec<_> = operands
                            .iter()
                            .map(|operand| match operand {
                                FloatMeaningClauseOperand::Format(format) => {
                                    MeaningOperand::Format(*format)
                                }
                                FloatMeaningClauseOperand::Meaning(slot) => {
                                    MeaningOperand::Meaning(*slot)
                                }
                                FloatMeaningClauseOperand::Integer(term) => {
                                    MeaningOperand::Integer(terms.intern(term))
                                }
                            })
                            .collect();
                        Operand::Meaning(*contract, *format, self.operands.intern(&operands))
                    }
                    ClauseOperand::ByteContents(contents) => {
                        Operand::ByteContents(self.byte_contents.intern_ref(contents))
                    }
                };
                (value.carrier, operand)
            })
            .collect();
        self.identity_rows.intern(Identity {
            values: self.values.intern(&values),
            left: identity.left,
            right: identity.right,
        })
    }

    pub fn find(&self, identity: &ClauseIdentity, terms: &Terms) -> Option<u32> {
        let values = self
            .values
            .find_mapped(identity.values.iter().map(|value| {
                let operand = match &value.operand {
                    ClauseOperand::Scalar(term) => Operand::Scalar(terms.find(term)?),
                    ClauseOperand::ProjectedInput(input) => {
                        Operand::ProjectedInput(self.projected_inputs.find(input)?)
                    }
                    ClauseOperand::Input(input) => Operand::Input(self.inputs.find(input)?),
                    ClauseOperand::Formal(formal) => Operand::Formal(*formal),
                    ClauseOperand::Application {
                        declaration,
                        arguments,
                    } => Operand::Application(*declaration, self.arguments.find(arguments)?),
                    ClauseOperand::MathematicalApplication { machine, arguments } => {
                        Operand::MathematicalApplication(*machine, self.arguments.find(arguments)?)
                    }
                    ClauseOperand::Construction { case, arguments } => {
                        Operand::Construction(*case, self.arguments.find(arguments)?)
                    }
                    ClauseOperand::CaseTest { case, subject } => Operand::CaseTest(*case, *subject),
                    ClauseOperand::FloatMeaning(FloatMeaningClauseValue::Projection {
                        source,
                        contract,
                    }) => Operand::Projection(terms.find(source)?, *contract),
                    ClauseOperand::FloatMeaning(FloatMeaningClauseValue::Application {
                        contract,
                        format,
                        operands,
                    }) => {
                        let operands =
                            self.operands.find_mapped(operands.iter().map(|operand| {
                                Some(match operand {
                                    FloatMeaningClauseOperand::Format(format) => {
                                        MeaningOperand::Format(*format)
                                    }
                                    FloatMeaningClauseOperand::Meaning(slot) => {
                                        MeaningOperand::Meaning(*slot)
                                    }
                                    FloatMeaningClauseOperand::Integer(term) => {
                                        MeaningOperand::Integer(terms.find(term)?)
                                    }
                                })
                            }))?;
                        Operand::Meaning(*contract, *format, operands)
                    }
                    ClauseOperand::ByteContents(contents) => {
                        Operand::ByteContents(self.byte_contents.find(contents)?)
                    }
                };
                Some((value.carrier, operand))
            }))?;
        self.identity_rows.find(&Identity {
            values,
            left: identity.left,
            right: identity.right,
        })
    }

    pub fn value(&self, id: u32, terms: &Terms) -> ClauseIdentity {
        let identity = self.identity_rows.get(id);
        let values = self
            .values
            .get(identity.values)
            .iter()
            .map(|&(carrier, operand)| {
                let operand = match operand {
                    Operand::Scalar(id) => ClauseOperand::Scalar(terms.term(id)),
                    Operand::ProjectedInput(id) => {
                        ClauseOperand::ProjectedInput(self.projected_inputs.get(id).clone())
                    }
                    Operand::Input(id) => ClauseOperand::Input(self.inputs.get(id).clone()),
                    Operand::Formal(id) => ClauseOperand::Formal(id),
                    Operand::Application(declaration, span) => ClauseOperand::Application {
                        declaration,
                        arguments: self.arguments.get(span).to_vec(),
                    },
                    Operand::MathematicalApplication(machine, span) => {
                        ClauseOperand::MathematicalApplication {
                            machine,
                            arguments: self.arguments.get(span).to_vec(),
                        }
                    }
                    Operand::Construction(case, span) => ClauseOperand::Construction {
                        case,
                        arguments: self.arguments.get(span).to_vec(),
                    },
                    Operand::CaseTest(case, subject) => ClauseOperand::CaseTest { case, subject },
                    Operand::Projection(id, contract) => {
                        ClauseOperand::FloatMeaning(FloatMeaningClauseValue::Projection {
                            source: terms.term(id),
                            contract,
                        })
                    }
                    Operand::Meaning(contract, format, span) => {
                        ClauseOperand::FloatMeaning(FloatMeaningClauseValue::Application {
                            contract,
                            format,
                            operands: self
                                .operands
                                .get(span)
                                .iter()
                                .map(|operand| match *operand {
                                    MeaningOperand::Format(format) => {
                                        FloatMeaningClauseOperand::Format(format)
                                    }
                                    MeaningOperand::Meaning(slot) => {
                                        FloatMeaningClauseOperand::Meaning(slot)
                                    }
                                    MeaningOperand::Integer(id) => {
                                        FloatMeaningClauseOperand::Integer(terms.term(id))
                                    }
                                })
                                .collect(),
                        })
                    }
                    Operand::ByteContents(id) => {
                        ClauseOperand::ByteContents(self.byte_contents.get(id).clone())
                    }
                };
                ClauseValue { carrier, operand }
            })
            .collect();
        ClauseIdentity {
            values,
            left: identity.left,
            right: identity.right,
        }
    }
}
