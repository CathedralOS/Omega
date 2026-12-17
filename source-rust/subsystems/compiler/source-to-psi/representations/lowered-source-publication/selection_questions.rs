//! The source questions stage 05 captured for one lowered form. They retain
//! exact operands and grant no permission.

#[cfg(feature = "legacy-typed-trees")]
use crate::declaration_selection::AuthoredDeclarationSelectionIntrinsic;
#[cfg(feature = "legacy-typed-trees")]
use crate::declaration_selection::AuthoredDeclarationSelectionLateBinding;
#[cfg(feature = "legacy-typed-trees")]
use crate::source_selections::AuthoredDeclarationSelectionOccurrenceId;
#[cfg(feature = "legacy-typed-trees")]
use crate::source_state::TypedTrees;
#[cfg(feature = "legacy-typed-trees")]
use crate::source_state::callable_values::RuntimeCallBinding;
#[cfg(feature = "legacy-typed-trees")]
use crate::source_state::expression::ExpressionHandle;
use semantic_vocabulary::compiler_evaluation::DeclarationCustody;
use symbols::SymbolHandle;

#[cfg(feature = "legacy-typed-trees")]
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum RawSelectionRole {
    Execution,
    ProductDesignation,
}

#[cfg(feature = "legacy-typed-trees")]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RawSelectionTarget {
    Declaration(SymbolHandle),
    CoreIntegerOperator(numerics::intrinsics::CoreIntegerOperatorSignature),
    LocalBinding {
        symbol: SymbolHandle,
        owner: SymbolHandle,
    },
    Intrinsic(AuthoredDeclarationSelectionIntrinsic),
    RuntimeCall {
        node: crate::source_state::SourceNode,
        binding: RuntimeCallBinding,
    },
    ProductInput {
        binding: AuthoredDeclarationSelectionLateBinding,
        input: RawDesignationInput,
    },
}

#[cfg(feature = "legacy-typed-trees")]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct RawSelectionQuestion {
    pub lexical_owner: SymbolHandle,
    pub occurrence: AuthoredDeclarationSelectionOccurrenceId,
    pub role: RawSelectionRole,
    pub target: RawSelectionTarget,
    pub designation: Option<RawDesignationInput>,
}

#[cfg(feature = "legacy-typed-trees")]
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct RawDesignationInput {
    pub expression: ExpressionHandle,
    pub request: arena::Handle<crate::source_state::expression::BuildSelectionCall>,
    pub argument_ordinal: u32,
    pub resolved_target: Option<SymbolHandle>,
}

#[cfg(feature = "legacy-typed-trees")]
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum RawDependencyKind {
    Declaration,
    Invocation,
    CodeSelection,
    Description,
    Layout,
}

#[cfg(feature = "legacy-typed-trees")]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct RawSelectionDependency {
    pub lexical_owner: SymbolHandle,
    pub target: SymbolHandle,
    pub role: RawSelectionRole,
    pub kind: RawDependencyKind,
}

#[cfg(feature = "legacy-typed-trees")]
#[derive(Debug, Clone, Default)]
pub struct RawSelectionQuestions {
    /// Anonymous source declarations in this form can own an application
    /// without supplying emitted code. Their identity belongs to the same
    /// invocation as the machine and record identities in the lowered form.
    invocation_declarations: Vec<(SymbolHandle, String)>,
    pub declarations: Vec<SymbolHandle>,
    pub questions: Vec<RawSelectionQuestion>,
    pub dependencies: Vec<RawSelectionDependency>,
}

#[cfg(feature = "legacy-typed-trees")]
impl RawSelectionQuestions {
    /// Start the questions of one form from the declarations it selects.
    pub const fn for_declarations(declarations: Vec<SymbolHandle>) -> Self {
        Self {
            invocation_declarations: Vec::new(),
            declarations,
            questions: Vec::new(),
            dependencies: Vec::new(),
        }
    }

    pub fn invocation_declarations(&self) -> &[(SymbolHandle, String)] {
        &self.invocation_declarations
    }

    /// Record the invocation identity stage 05 gave an anonymous declaration
    /// that emits no row of its own.
    pub fn bind_invocation_declaration(&mut self, declaration: SymbolHandle, identity: String) {
        self.invocation_declarations.push((declaration, identity));
    }
}

/// Source custody is a question input, never a package permission or proof.
#[cfg(feature = "legacy-typed-trees")]
pub fn declaration_custody(
    typed: &TypedTrees,
    symbol: SymbolHandle,
) -> Result<DeclarationCustody, &'static str> {
    declaration_custody_with(symbol, |handle| {
        typed
            .symbols
            .symbols()
            .nodes()
            .is_valid(handle)
            .then(|| typed.symbols.declaration_custody(handle))
    })
}

/// Source-free declaration custody lookup that fails closed on invalid or
/// missing symbols without requiring `TypedTrees`.
pub fn declaration_custody_with(
    symbol: SymbolHandle,
    lookup: impl FnOnce(SymbolHandle) -> Option<DeclarationCustody>,
) -> Result<DeclarationCustody, &'static str> {
    if !symbol.is_valid() {
        return Err("declaration custody has a missing or stale symbol");
    }
    lookup(symbol).ok_or("declaration custody has a missing or stale symbol")
}
