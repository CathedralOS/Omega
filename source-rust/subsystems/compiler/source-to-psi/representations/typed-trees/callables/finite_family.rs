//! Finite generic value-family rosters for runtime machine values.
//!
//! A runtime callable contract with value or `const` parameters (such as
//! `machine<const Width: u32>() -> u64 requires Width == 16 || Width == 32 reaches none`)
//! declares an explicit finite tuple roster in its `requires` clauses. Each
//! permitted tuple closes the family parameters to canonical scalar constants
//! of their declared carriers; construction supplies the entire family from one
//! closed machine family, and calls select a row statically or (for non-`const`
//! value binders) dynamically after proving tuple membership.

use crate::source_state::TypedTrees;
use crate::source_state::callable_values::RuntimeCallableContractHandle;
use crate::source_state::data::TypeParameterKind;
use crate::source_state::domain::ProofFact;
use crate::source_state::expression::{BinaryOperator, ExpressionHandle, ExpressionNode};
use crate::source_state::name::Identifier;
use crate::source_state::signature::SignatureContractKind;
use crate::source_state::types::{TypeReferenceHandle, TypeReferenceNode};
use numeric_literals::{IntegerLanding, IntegerLiteral, LandedIntegerType};
use numerics::arithmetic::ArithmeticDomain;
use symbols::SymbolHandle;

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct FiniteFamilyMachineRow {
    pub contract: RuntimeCallableContractHandle,
    pub machine: SymbolHandle,
    pub application: crate::source_state::static_applications::StaticMachineApplicationHandle,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct FiniteFamilyContractEntry {
    pub contract: RuntimeCallableContractHandle,
    pub rows: Vec<RuntimeCallableContractHandle>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct FiniteFamilyMachineValueEntry {
    pub expression: ExpressionHandle,
    pub rows: Vec<FiniteFamilyMachineRow>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct FiniteFamilyRecordEntry {
    pub record_symbol: SymbolHandle,
    pub field_names: Vec<Identifier>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct FiniteFamilyTables {
    pub contracts: Vec<FiniteFamilyContractEntry>,
    pub machine_values: Vec<FiniteFamilyMachineValueEntry>,
    pub records: Vec<FiniteFamilyRecordEntry>,
}

impl FiniteFamilyTables {
    pub fn record_fields(&self, record_symbol: SymbolHandle) -> Option<&[Identifier]> {
        self.records
            .iter()
            .find(|entry| entry.record_symbol == record_symbol)
            .map(|entry| entry.field_names.as_slice())
    }

    pub fn retain_record_fields(
        &mut self,
        record_symbol: SymbolHandle,
        field_names: Vec<Identifier>,
    ) {
        if let Some(entry) = self
            .records
            .iter_mut()
            .find(|entry| entry.record_symbol == record_symbol)
        {
            entry.field_names = field_names;
        } else {
            self.records.push(FiniteFamilyRecordEntry {
                record_symbol,
                field_names,
            });
        }
    }
    pub fn contract_rows(
        &self,
        contract: RuntimeCallableContractHandle,
    ) -> Option<&[RuntimeCallableContractHandle]> {
        self.contracts
            .iter()
            .find(|entry| entry.contract == contract)
            .map(|entry| entry.rows.as_slice())
    }

    pub fn retain_contract_rows(
        &mut self,
        contract: RuntimeCallableContractHandle,
        rows: Vec<RuntimeCallableContractHandle>,
    ) {
        if let Some(entry) = self
            .contracts
            .iter_mut()
            .find(|entry| entry.contract == contract)
        {
            entry.rows = rows;
        } else {
            self.contracts
                .push(FiniteFamilyContractEntry { contract, rows });
        }
    }

    pub fn machine_value_rows(
        &self,
        expression: ExpressionHandle,
    ) -> Option<&[FiniteFamilyMachineRow]> {
        self.machine_values
            .iter()
            .find(|entry| entry.expression == expression)
            .map(|entry| entry.rows.as_slice())
    }

    pub fn retain_machine_value_rows(
        &mut self,
        expression: ExpressionHandle,
        rows: Vec<FiniteFamilyMachineRow>,
    ) {
        if let Some(entry) = self
            .machine_values
            .iter_mut()
            .find(|entry| entry.expression == expression)
        {
            entry.rows = rows;
        } else {
            self.machine_values
                .push(FiniteFamilyMachineValueEntry { expression, rows });
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FiniteFamilyCarrier {
    Integer(LandedIntegerType),
    Boolean,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum FiniteFamilyValue {
    Integer(bignum::BigInt),
    Boolean(bool),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FiniteFamilyParameter {
    pub symbol: SymbolHandle,
    pub name: Identifier,
    pub is_const: bool,
    pub carrier: FiniteFamilyCarrier,
    pub type_reference: TypeReferenceHandle,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FiniteFamilyRow {
    pub values: Vec<FiniteFamilyValue>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FiniteCallableFamily {
    pub parameters: Vec<FiniteFamilyParameter>,
    pub rows: Vec<FiniteFamilyRow>,
}

impl FiniteFamilyValue {
    pub fn to_expression(
        &self,
        program: &mut TypedTrees,
        carrier: FiniteFamilyCarrier,
    ) -> ExpressionHandle {
        match (self, carrier) {
            (Self::Integer(value), FiniteFamilyCarrier::Integer(landed_type)) => {
                let literal =
                    IntegerLiteral::from_integer(value.clone()).with_landing(IntegerLanding {
                        landed_type,
                        domain: ArithmeticDomain::Exact,
                    });
                program
                    .expression_table
                    .insert(ExpressionNode::Integer(literal))
            }
            (Self::Boolean(value), FiniteFamilyCarrier::Boolean) => program
                .expression_table
                .insert(ExpressionNode::Boolean(*value)),
            _ => ExpressionHandle::invalid(),
        }
    }

    pub fn to_type_reference(
        &self,
        program: &mut TypedTrees,
        carrier: FiniteFamilyCarrier,
    ) -> TypeReferenceHandle {
        let expression = self.to_expression(program, carrier);
        program
            .type_reference_table
            .insert(TypeReferenceNode::ConstExpression(expression))
    }

    pub fn to_static_argument(
        &self,
        program: &mut TypedTrees,
        carrier: FiniteFamilyCarrier,
    ) -> crate::source_state::expression::StaticMachineArgument {
        let type_reference = self.to_type_reference(program, carrier);
        let const_literal = match (self, carrier) {
            (Self::Integer(value), FiniteFamilyCarrier::Integer(landed_type)) => Some(
                IntegerLiteral::from_integer(value.clone()).with_landing(IntegerLanding {
                    landed_type,
                    domain: ArithmeticDomain::Exact,
                }),
            ),
            _ => None,
        };
        crate::source_state::expression::StaticMachineArgument {
            type_reference,
            const_literal,
            ..Default::default()
        }
    }
}

impl TypedTrees {
    /// If `ty` (after unwrapping constraints and type aliases) names a
    /// synthetic finite-family descriptor record lowered by stage 04, return
    /// its row field names (`row_0`, `row_1`, ...).
    pub fn finite_family_record_fields_of_type(
        &self,
        mut ty: TypeReferenceHandle,
    ) -> Option<&[Identifier]> {
        if self.finite_family_tables.records.is_empty() {
            return None;
        }
        let mut seen: Vec<TypeReferenceHandle> = Vec::new();
        while ty.is_valid() && self.type_reference_table.contains_type_reference(ty) {
            match self.type_reference_table.type_reference(ty) {
                TypeReferenceNode::Constrained { base_type, .. } => {
                    if seen.contains(&ty) {
                        return None;
                    }
                    seen.push(ty);
                    ty = *base_type;
                }
                TypeReferenceNode::Named { symbol, .. } => {
                    if let Some(fields) = self.finite_family_tables.record_fields(*symbol) {
                        return Some(fields);
                    }
                    let alias = self.type_aliases().iter().find(|alias| {
                        alias.symbol == *symbol && alias.type_parameters.is_empty()
                    })?;
                    if seen.contains(&ty) {
                        return None;
                    }
                    seen.push(ty);
                    ty = alias.expansion;
                }
                TypeReferenceNode::Generic { base_symbol, .. } => {
                    return self.finite_family_tables.record_fields(*base_symbol);
                }
                _ => return None,
            }
        }
        None
    }

    /// Collect free outer lifetime parameter names (and their exact retained
    /// `LifetimeParameterIdentity` when present on operand types) referenced in
    /// a runtime callable contract's signature, in deterministic first-appearance
    /// order, excluding lifetimes bound by the contract itself and `'static`.
    pub fn collect_finite_family_free_lifetimes(
        &self,
        contract: RuntimeCallableContractHandle,
    ) -> Vec<(
        Identifier,
        Option<crate::source_state::type_identity::LifetimeParameterIdentity>,
    )> {
        let mut free = Vec::new();
        let mut visited_contracts = Vec::new();
        self.collect_contract_free_lifetimes(contract, &[], &mut visited_contracts, &mut free);
        free
    }

    fn collect_contract_free_lifetimes(
        &self,
        contract: RuntimeCallableContractHandle,
        outer_bound: &[Identifier],
        visited_contracts: &mut Vec<RuntimeCallableContractHandle>,
        free: &mut Vec<(
            Identifier,
            Option<crate::source_state::type_identity::LifetimeParameterIdentity>,
        )>,
    ) {
        if !self.runtime_callable_contracts.is_valid(contract)
            || visited_contracts.contains(&contract)
        {
            return;
        }
        visited_contracts.push(contract);
        let signature = &self.runtime_callable_contracts.get(contract).signature;
        let combined_bound = if outer_bound.is_empty() || signature.lifetime_parameters.is_empty() {
            None
        } else {
            let mut bound =
                Vec::with_capacity(outer_bound.len() + signature.lifetime_parameters.len());
            bound.extend_from_slice(outer_bound);
            bound.extend(signature.lifetime_parameters.iter().cloned());
            Some(bound)
        };
        let bound: &[Identifier] = match &combined_bound {
            Some(bound) => bound,
            None if outer_bound.is_empty() => &signature.lifetime_parameters,
            None => outer_bound,
        };
        for param in self.state_signature_parameters(signature) {
            self.collect_type_free_lifetimes(param.type_reference, bound, visited_contracts, free);
        }
        self.collect_type_free_lifetimes(signature.return_type, bound, visited_contracts, free);
    }

    fn record_free_lifetime(
        free: &mut Vec<(
            Identifier,
            Option<crate::source_state::type_identity::LifetimeParameterIdentity>,
        )>,
        name: &Identifier,
        region: Option<crate::source_state::type_identity::LifetimeParameterIdentity>,
    ) {
        let valid_region = region.filter(|r| r.declaration.is_valid());
        if let Some(existing) = free
            .iter_mut()
            .find(|(existing_name, _)| existing_name == name)
        {
            if existing.1.is_none() && valid_region.is_some() {
                existing.1 = valid_region;
            }
        } else {
            free.push((name.clone(), valid_region));
        }
    }

    fn collect_type_free_lifetimes(
        &self,
        mut ty: TypeReferenceHandle,
        bound: &[Identifier],
        visited_contracts: &mut Vec<RuntimeCallableContractHandle>,
        free: &mut Vec<(
            Identifier,
            Option<crate::source_state::type_identity::LifetimeParameterIdentity>,
        )>,
    ) {
        loop {
            if !ty.is_valid() || !self.type_reference_table.contains_type_reference(ty) {
                return;
            }
            match self.type_reference_table.type_reference(ty) {
                TypeReferenceNode::Reference {
                    referee, lifetime, ..
                } => {
                    if let Some(lt) = lifetime
                        && lt.as_str() != "'static"
                        && !bound.contains(lt)
                    {
                        let region = self.resolve_operand_lifetime_region(ty, 0, lt);
                        Self::record_free_lifetime(free, lt, region);
                    }
                    ty = *referee;
                }
                TypeReferenceNode::Generic {
                    lifetime_arguments,
                    arguments,
                    ..
                } => {
                    for (slot, lt) in lifetime_arguments.iter().enumerate() {
                        if lt.as_str() != "'static" && !bound.contains(lt) {
                            let region = self.resolve_operand_lifetime_region(ty, slot, lt);
                            Self::record_free_lifetime(free, lt, region);
                        }
                    }
                    for &arg in self.type_reference_table.type_reference_handles(*arguments) {
                        self.collect_type_free_lifetimes(arg, bound, visited_contracts, free);
                    }
                    return;
                }
                TypeReferenceNode::Constrained { base_type, .. } => {
                    ty = *base_type;
                }
                TypeReferenceNode::FixedArray { element_type, .. }
                | TypeReferenceNode::Slice { element_type } => {
                    ty = *element_type;
                }
                TypeReferenceNode::Callable { contract } => {
                    self.collect_contract_free_lifetimes(*contract, bound, visited_contracts, free);
                    return;
                }
                TypeReferenceNode::ConstExpression(_)
                | TypeReferenceNode::Named { .. }
                | TypeReferenceNode::Unit => return,
            }
        }
    }

    fn resolve_operand_lifetime_region(
        &self,
        ty: TypeReferenceHandle,
        slot: usize,
        lt: &Identifier,
    ) -> Option<crate::source_state::type_identity::LifetimeParameterIdentity> {
        let retained = self.type_reference_table.operand_lifetimes(ty);
        retained
            .get(slot)
            .copied()
            .filter(|r| r.declaration.is_valid())
            .or_else(|| {
                let owner = self.type_reference_table.operand_lifetime_owner(ty);
                owner.is_valid().then(|| {
                    crate::source_state::type_identity::lifetime_parameter_identity(
                        self,
                        owner,
                        lt.as_str(),
                    )
                })?
            })
    }

    /// Instantiate one closed row contract for a finite generic value family
    /// by substituting `row` into `contract`'s signature and clearing the
    /// family's static parameters.
    pub fn instantiate_finite_family_row_contract(
        &mut self,
        contract: RuntimeCallableContractHandle,
        family: &FiniteCallableFamily,
        row: &FiniteFamilyRow,
    ) -> Result<RuntimeCallableContractHandle, &'static str> {
        self.instantiate_finite_family_row_contract_with_lifetimes(contract, family, row, &[])
    }

    /// Instantiate one closed row contract for a finite generic value family,
    /// optionally promoting free outer lifetimes into higher-ranked lifetime
    /// parameters owned by the row contract's own signature.
    pub fn instantiate_finite_family_row_contract_with_lifetimes(
        &mut self,
        contract: RuntimeCallableContractHandle,
        family: &FiniteCallableFamily,
        row: &FiniteFamilyRow,
        lifetime_remapping: &[(
            Identifier,
            Option<crate::source_state::type_identity::LifetimeParameterIdentity>,
            Identifier,
        )],
    ) -> Result<RuntimeCallableContractHandle, &'static str> {
        let declared = self.runtime_callable_contracts.get(contract).clone();
        let declared_params = self
            .state_signature_type_parameters(&declared.signature)
            .to_vec();
        let owner = self.symbols.insert_generated_root_from(
            declared.signature.symbol,
            symbols::SymbolKind::CallableContract,
            "$callable",
        );
        let bindings = declared_params
            .iter()
            .zip(family.parameters.iter().zip(&row.values))
            .map(|(param, (fparam, val))| {
                let arg = val.to_type_reference(self, fparam.carrier);
                (param, arg)
            })
            .collect::<Vec<_>>();
        let mut application =
            crate::callables::callable_applications::CallableApplication::for_type_parameters(
                declared.signature.symbol,
                bindings.iter().map(|(param, arg)| (*param, *arg)),
                Some((declared.signature.symbol, owner)),
            );
        application.owned_signature = owner;
        let mut row_lifetime_params: Vec<Identifier> = lifetime_remapping
            .iter()
            .map(|(_, _, to)| to.clone())
            .collect();
        for lt in &declared.signature.lifetime_parameters {
            if !row_lifetime_params.contains(lt) {
                row_lifetime_params.push(lt.clone());
            }
        }
        if !lifetime_remapping.is_empty() {
            application.extend_rigid_lifetime_remapping(
                declared.lexical_owner,
                owner,
                lifetime_remapping.iter().cloned(),
            );
        }
        let destination = self.runtime_callable_contracts.insert(
            crate::source_state::callable_values::RuntimeCallableContract {
                signature: crate::source_state::signature::StateSignature {
                    symbol: owner,
                    lifetime_parameters: row_lifetime_params.clone(),
                    ..Default::default()
                },
                lexical_owner: if lifetime_remapping.is_empty() {
                    declared.lexical_owner
                } else {
                    owner
                },
                resolved_source: None,
            },
        );
        let mut applied = application.signature(self, &declared.signature)?;
        applied.type_parameters = arena::HandleSpan::empty();
        applied.lifetime_parameters = row_lifetime_params;
        self.runtime_callable_contracts
            .get_mut(destination)
            .signature = applied;
        Ok(destination)
    }

    /// Substitute a finite-family contract's signature for a generated runtime
    /// dispatch machine by remapping the contract's family and ordinary
    /// parameter symbols to the dispatch machine's parameter symbols.
    pub fn remap_finite_family_dispatch_signature(
        &mut self,
        contract: RuntimeCallableContractHandle,
        dispatch_machine_symbol: SymbolHandle,
        symbol_pairs: Vec<(SymbolHandle, SymbolHandle)>,
        free_lifetimes: &[(
            Identifier,
            Option<crate::source_state::type_identity::LifetimeParameterIdentity>,
        )],
    ) -> Result<crate::source_state::signature::StateSignature, &'static str> {
        let declared = self.runtime_callable_contracts.get(contract).clone();
        let type_pairs: Vec<(SymbolHandle, TypeReferenceHandle)> = symbol_pairs
            .iter()
            .skip(1)
            .map(|&(from, to)| {
                let name = Identifier::generated(self.symbols.name(to));
                let reference = self
                    .type_reference_table
                    .insert(TypeReferenceNode::Named { symbol: to, name });
                (from, reference)
            })
            .collect();
        let mut application =
            crate::callables::callable_applications::CallableApplication::for_type_parameters(
                declared.signature.symbol,
                std::iter::empty(),
                None,
            );
        application.extend_symbol_remapping(symbol_pairs);
        application.extend_type_remapping(type_pairs);
        if !free_lifetimes.is_empty() {
            application.extend_rigid_lifetime_remapping(
                declared.lexical_owner,
                dispatch_machine_symbol,
                free_lifetimes
                    .iter()
                    .map(|(lt, src)| (lt.clone(), *src, lt.clone())),
            );
        }
        let mut applied = application.signature(self, &declared.signature)?;
        applied.type_parameters = arena::HandleSpan::empty();
        Ok(applied)
    }
}

impl FiniteCallableFamily {
    pub fn row_index(&self, tuple: &[FiniteFamilyValue]) -> Option<usize> {
        self.rows
            .iter()
            .position(|row| row.values.as_slice() == tuple)
    }

    pub fn is_all_const(&self) -> bool {
        self.parameters.iter().all(|param| param.is_const)
    }
}

impl TypedTrees {
    /// Extract the declared finite value-family roster of a runtime callable
    /// contract.
    ///
    /// Returns `Ok(None)` when the contract has no static parameters (an
    /// ordinary closed callable). Returns `Err(reason)` when the contract has
    /// static parameters that do not form a valid explicit finite value family.
    pub fn finite_callable_family(
        &self,
        contract: RuntimeCallableContractHandle,
    ) -> Result<Option<FiniteCallableFamily>, String> {
        if !self.runtime_callable_contracts.is_valid(contract) {
            return Err("runtime callable contract is invalid".to_owned());
        }
        let signature = &self.runtime_callable_contracts.get(contract).signature;
        let raw_params = self.state_signature_type_parameters(signature);
        if raw_params.is_empty() {
            return Ok(None);
        }
        let mut parameters = Vec::with_capacity(raw_params.len());
        for param in raw_params {
            let (is_const, type_reference) = match param.kind {
                TypeParameterKind::Const { type_reference } => (true, type_reference),
                TypeParameterKind::Value { type_reference } => (false, type_reference),
                _ => {
                    return Err(format!(
                        "runtime finite-family callable parameter `{}` must be a value or `const` parameter",
                        param.name.as_str()
                    ));
                }
            };
            let Some(carrier) = self.finite_family_carrier(type_reference) else {
                return Err(format!(
                    "runtime finite-family callable parameter `{}` must have a scalar integer or `bool` carrier",
                    param.name.as_str()
                ));
            };
            parameters.push(FiniteFamilyParameter {
                symbol: param.symbol,
                name: param.name.clone(),
                is_const,
                carrier,
                type_reference,
            });
        }
        let contracts = self.signature_contracts.span_or_empty(signature.contracts);
        let mut found: Option<Vec<FiniteFamilyRow>> = None;
        let mut conjuncts = Vec::new();
        let mut disjuncts = Vec::new();
        let mut parts = Vec::new();
        for clause in contracts {
            if clause.kind != SignatureContractKind::Requires {
                continue;
            }
            for fact in self.proof_facts.span_or_empty(clause.facts) {
                let ProofFact::Expression(root) = fact else {
                    continue;
                };
                conjuncts.clear();
                collect_binary_parts(self, *root, BinaryOperator::And, &mut conjuncts);
                for &conjunct in &conjuncts {
                    disjuncts.clear();
                    collect_binary_parts(self, conjunct, BinaryOperator::Or, &mut disjuncts);
                    let mut rows: Vec<FiniteFamilyRow> = Vec::new();
                    let mut all_valid = !disjuncts.is_empty();
                    for &disjunct in &disjuncts {
                        if let Some(row) =
                            extract_disjunct_tuple(self, disjunct, &parameters, &mut parts)
                        {
                            if !rows.contains(&row) {
                                rows.push(row);
                            }
                        } else {
                            all_valid = false;
                            break;
                        }
                    }
                    if all_valid && !rows.is_empty() {
                        if found.is_some() {
                            return Err(
                                "runtime finite-family callable declares multiple competing finite value rosters"
                                    .to_owned(),
                            );
                        }
                        found = Some(rows);
                    }
                }
            }
        }
        let Some(rows) = found else {
            return Err(
                "runtime machine value with static parameters requires an explicit finite disjunction covering every value parameter"
                    .to_owned(),
            );
        };
        Ok(Some(FiniteCallableFamily { parameters, rows }))
    }

    pub fn finite_family_carrier(
        &self,
        reference: TypeReferenceHandle,
    ) -> Option<FiniteFamilyCarrier> {
        if !self.type_reference_table.contains_type_reference(reference) {
            return None;
        }
        match self.type_reference_table.type_reference(reference) {
            TypeReferenceNode::Named { name, .. } => {
                if name.as_str() == "bool" {
                    Some(FiniteFamilyCarrier::Boolean)
                } else {
                    LandedIntegerType::from_name(name.as_str()).map(FiniteFamilyCarrier::Integer)
                }
            }
            _ => None,
        }
    }

    /// Decode a closed static argument `TypeReferenceHandle` as a
    /// `FiniteFamilyValue` of `carrier`, if it is a closed literal or constant.
    pub fn extract_const_symbol_family_value(
        &self,
        symbol: SymbolHandle,
        carrier: FiniteFamilyCarrier,
    ) -> Option<FiniteFamilyValue> {
        if !symbol.is_valid() {
            return None;
        }
        let decl = self.const_declaration_by_symbol(symbol)?;
        let evaluated = decl.evaluated_value.as_ref()?;
        let encoding = evaluated.encoding()?;
        let decoded = application_identity::const_value::CanonicalConstValue::new(
            "",
            encoding.to_owned(),
            "",
        )
        .decode_encoding()?;
        match (decoded, carrier) {
            (
                application_identity::const_value::DecodedCanonicalConstValue::Boolean(value),
                FiniteFamilyCarrier::Boolean,
            ) => Some(FiniteFamilyValue::Boolean(value)),
            (
                application_identity::const_value::DecodedCanonicalConstValue::Integer {
                    value,
                    ..
                },
                FiniteFamilyCarrier::Integer(landed),
            ) => fits_landed_integer(&value, landed).then_some(FiniteFamilyValue::Integer(value)),
            _ => None,
        }
    }

    pub fn extract_static_family_value(
        &self,
        argument: TypeReferenceHandle,
        carrier: FiniteFamilyCarrier,
    ) -> Option<FiniteFamilyValue> {
        if !self.type_reference_table.contains_type_reference(argument) {
            return None;
        }
        match self.type_reference_table.type_reference(argument) {
            TypeReferenceNode::ConstExpression(expr) => {
                extract_closed_scalar_value(self, *expr, carrier)
            }
            TypeReferenceNode::Named { symbol, name } => {
                match carrier {
                    FiniteFamilyCarrier::Integer(landed) => {
                        if let Some(value) = self
                            .type_reference_table
                            .anonymous_numeric_literal_value(argument)
                        {
                            let big = bignum::BigInt::from_u64(value as u64);
                            return fits_landed_integer(&big, landed)
                                .then_some(FiniteFamilyValue::Integer(big));
                        }
                    }
                    FiniteFamilyCarrier::Boolean => {
                        if name.as_str() == "true" {
                            return Some(FiniteFamilyValue::Boolean(true));
                        }
                        if name.as_str() == "false" {
                            return Some(FiniteFamilyValue::Boolean(false));
                        }
                    }
                }
                self.extract_const_symbol_family_value(*symbol, carrier)
            }
            _ => None,
        }
    }
}

fn collect_binary_parts(
    program: &TypedTrees,
    expression: ExpressionHandle,
    operator: BinaryOperator,
    out: &mut Vec<ExpressionHandle>,
) {
    if !expression.is_valid() || !program.expression_table.expression_is_valid(expression) {
        return;
    }
    if let ExpressionNode::Binary(binary) = program.expression_table.expression(expression)
        && binary.operator == operator
    {
        collect_binary_parts(program, binary.left, operator, out);
        collect_binary_parts(program, binary.right, operator, out);
        return;
    }
    out.push(expression);
}

fn extract_disjunct_tuple(
    program: &TypedTrees,
    disjunct: ExpressionHandle,
    parameters: &[FiniteFamilyParameter],
    parts: &mut Vec<ExpressionHandle>,
) -> Option<FiniteFamilyRow> {
    parts.clear();
    collect_binary_parts(program, disjunct, BinaryOperator::And, parts);
    if parts.len() < parameters.len() {
        return None;
    }
    let mut values: Vec<Option<FiniteFamilyValue>> = vec![None; parameters.len()];
    let mut filled = 0usize;
    for &part in parts.iter() {
        let ExpressionNode::Binary(binary) = program.expression_table.expression(part) else {
            return None;
        };
        if binary.operator != BinaryOperator::Equal {
            return None;
        }
        let (index, val_expr) =
            if let Some(index) = parameter_index(program, binary.left, parameters) {
                (index, binary.right)
            } else {
                let index = parameter_index(program, binary.right, parameters)?;
                (index, binary.left)
            };
        let value = extract_closed_scalar_value(program, val_expr, parameters[index].carrier)?;
        if let Some(existing) = &values[index] {
            if *existing != value {
                return None;
            }
        } else {
            values[index] = Some(value);
            filled += 1;
        }
    }
    if filled != parameters.len() {
        return None;
    }
    let complete = values.into_iter().collect::<Option<Vec<_>>>()?;
    Some(FiniteFamilyRow { values: complete })
}

fn parameter_index(
    program: &TypedTrees,
    expression: ExpressionHandle,
    parameters: &[FiniteFamilyParameter],
) -> Option<usize> {
    if !expression.is_valid() || !program.expression_table.expression_is_valid(expression) {
        return None;
    }
    match program.expression_table.expression(expression) {
        ExpressionNode::Name(path) => {
            if path.symbol.is_valid()
                && let Some(index) = parameters
                    .iter()
                    .position(|param| param.symbol == path.symbol)
            {
                return Some(index);
            }
            let single_name = program.expression_table.name_path_members(path.members);
            if single_name.len() != 1 {
                return None;
            }
            parameters
                .iter()
                .position(|param| param.name == single_name[0])
        }
        _ => None,
    }
}

fn extract_closed_scalar_value(
    program: &TypedTrees,
    expression: ExpressionHandle,
    carrier: FiniteFamilyCarrier,
) -> Option<FiniteFamilyValue> {
    if !expression.is_valid() || !program.expression_table.expression_is_valid(expression) {
        return None;
    }
    match carrier {
        FiniteFamilyCarrier::Boolean => match program.expression_table.expression(expression) {
            ExpressionNode::Boolean(value) => Some(FiniteFamilyValue::Boolean(*value)),
            _ => None,
        },
        FiniteFamilyCarrier::Integer(landed) => {
            let literal = crate::source_state::const_integer::closed_literal(
                &program.expression_table,
                expression,
            )?;
            if let Some(existing) = literal.landing()
                && existing.landed_type != landed
                && !matches!(existing.landed_type, LandedIntegerType::Unbounded(_))
            {
                return None;
            }
            let value = literal.value_bignum()?;
            fits_landed_integer(&value, landed).then_some(FiniteFamilyValue::Integer(value))
        }
    }
}

fn fits_landed_integer(value: &bignum::BigInt, landed: LandedIntegerType) -> bool {
    landed.admits(value)
}
