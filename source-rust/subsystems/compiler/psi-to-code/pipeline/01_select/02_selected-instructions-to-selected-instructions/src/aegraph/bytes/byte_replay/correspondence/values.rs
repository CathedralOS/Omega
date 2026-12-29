// Symbolic equality engine for 64-bit scalar bit patterns used by `correspondence`.
// We represent each `Value` as a normalized sparse polynomial in Z/(2^64) over interned
// opaque `Symbol` atoms (external inputs, vector zero, selects, masks, sign extensions,
// shifts, and bitwise ops). Commutative ring operations (`add`, `sub`, `mul`, `shl`, `madd`)
// expand and reduce directly; bitwise, shift, and extension identities use conservative
// bit-support (`possible_bits`) and interval (`bounds`) proofs over those interned atoms.
//
// Scope boundary: this is a sound, incomplete *sufficient* test—never a decision procedure.
// We cap polynomial size at 64 terms, product expansion at 128 pairs, and monomial degree at
// 32; hitting any budget returns `Err(Unsupported)` and proves nothing. We intern full
// structural `Symbol` terms rather than hashes so collisions cannot forge equality.

use super::{Check, Failure::Unsupported};

#[cfg(test)]
#[path = "values/tests.rs"]
mod tests;

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct Value(Vec<(Vec<usize>, u64)>); // Sorted monomials `(sorted_symbol_ids, nonzero_coeff)` mod 2^64; empty is 0.

impl Value {
    pub(super) fn constant(&self) -> Option<u64> {
        match self.0.as_slice() {
            [] => Some(0),
            [(terms, bits)] if terms.is_empty() => Some(*bits),
            _ => None,
        }
    }

    pub(super) fn literal(bits: u64) -> Self {
        Self(if bits == 0 {
            Vec::new()
        } else {
            vec![(Vec::new(), bits)]
        })
    }

    fn sum(mut self, other: Self) -> Check<Self> {
        self.0.extend(other.0);
        self.reduce()
    }

    fn reduce(mut self) -> Check<Self> {
        self.0.sort_unstable();
        let mut terms: Vec<(Vec<usize>, u64)> = Vec::new();
        for (symbols, coefficient) in self.0 {
            if let Some((prior, value)) = terms.last_mut()
                && *prior == symbols
            {
                *value = value.wrapping_add(coefficient);
            } else {
                terms.push((symbols, coefficient));
            }
        }
        terms.retain(|(_, value)| *value != 0);
        if terms.len() > 64 {
            return Err(Unsupported);
        }
        Ok(Self(terms))
    }

    fn product(self, other: Self) -> Check<Self> {
        if self.0.len() * other.0.len() > 128 {
            return Err(Unsupported);
        }
        let mut terms = Vec::new();
        for (left, factor) in self.0 {
            for (right, multiplier) in &other.0 {
                if left.len() + right.len() > 32 {
                    return Err(Unsupported);
                }
                let mut symbols = left.clone();
                symbols.extend(right);
                symbols.sort_unstable();
                terms.push((symbols, factor.wrapping_mul(*multiplier)));
            }
        }
        Self(terms).reduce()
    }
}

#[derive(PartialEq)]
enum Symbol {
    VectorZero, // Distinct 128-bit zero atom so it never aliases scalar 0.
    Input(u32), // External virtual register ID.
    ImageAddress(std::sync::Arc<str>), // Uninterpreted exact `ImageAddress{...}` reference; never aliases distinct references or scalars.
    ByteViewAddress(Value, Value), // Uninterpreted ordered `(base, offset)` address computation; non-commutative.
    Select(std::sync::Arc<str>, Value, Value), // (canonical_condition, true_arm, false_arm) after arm normalization.
    Unary(&'static str, u8, Value), // ("not"|"mask"|"sign"|"logical"|"arithmetic", width_or_shift, inner).
    Binary(&'static str, Value, Value), // ("and"|"or"|"xor", min_operand, max_operand) in sorted order.
}

#[derive(Default)]
pub(super) struct Algebra(
    Vec<Symbol>,            // Interned symbol table indexed by monomial symbol IDs.
    Vec<(u32, i128, i128)>, // Proven (register, min, max) intervals registered via `range`.
);

impl Algebra {
    pub(super) fn range(&mut self, register: u32, min: i128, max: i128) {
        self.1.push((register, min, max));
    }

    // Only use a smaller logical shift dividend when the entire carrier
    // is known nonnegative. A narrow declared type alone is insufficient.
    fn unsigned_limit(&self, value: &Value) -> u64 {
        // Bound the normalized polynomial, including constant offsets.
        // Restrict its symbols to leaves and masks so symbol_bounds cannot
        // recursively ask for another shift limit inside this calculation.
        if value.0.iter().all(|(symbols, _)| {
            symbols
                .iter()
                .all(|&index| matches!(self.0[index], Symbol::Input(_) | Symbol::Unary("mask", ..)))
        }) && let Some((minimum, maximum)) = self.bounds(value)
            && minimum >= 0
            && let Ok(limit) = u64::try_from(maximum)
        {
            return limit;
        }
        u64::MAX
    }

    fn symbol_bounds(&self, symbol: &Symbol) -> Option<(i128, i128)> {
        match symbol {
            Symbol::Input(register) => self
                .1
                .iter()
                .find_map(|&(source, low, high)| (source == *register).then_some((low, high))),
            Symbol::Unary("mask", width, _) => Some((0, (1i128 << width) - 1)),
            Symbol::Unary("sign", width, _) => {
                let limit = 1i128 << (width - 1);
                Some((-limit, limit - 1))
            }
            Symbol::Unary("arithmetic", count, inner) => {
                // Signed shifts can exploit the immediately preceding sign
                // extension without recursively expanding an expression.
                let width = match inner.0.as_slice() {
                    [(terms, 1)] if terms.len() == 1 => match &self.0[terms[0]] {
                        Symbol::Unary("sign", width, _) => *width,
                        Symbol::Input(_)
                        | Symbol::VectorZero
                        | Symbol::ImageAddress(_)
                        | Symbol::ByteViewAddress(..)
                        | Symbol::Select(..)
                        | Symbol::Unary(..)
                        | Symbol::Binary(..) => 64,
                    },
                    _ => 64,
                };
                let limit = 1i128 << (width - 1);
                Some((-limit >> count, (limit - 1) >> count))
            }
            Symbol::Binary("and", left, right) => left
                .constant()
                .or_else(|| right.constant())
                .map(|mask| (0, i128::from(mask))),
            Symbol::Unary("logical", count, inner) => {
                Some((0, i128::from(self.unsigned_limit(inner) >> count)))
            }
            // Either arm may be chosen. Bound the carrier without rewriting
            // the condition or replacing either operand. unsigned_limit only
            // inspects leaves and masks, so nested selects stop here.
            Symbol::Select(_, left, right) => {
                let maximum = self.unsigned_limit(left).max(self.unsigned_limit(right));
                (maximum < u64::MAX).then_some((0, i128::from(maximum)))
            }
            Symbol::VectorZero
            | Symbol::ImageAddress(_)
            | Symbol::ByteViewAddress(..)
            | Symbol::Unary(..)
            | Symbol::Binary(..) => None,
        }
    }

    // Use only explicit masks and constants. In particular, an entry range
    // or an inferred input bound cannot discharge an erased obligation.
    pub(super) fn masked_bounds(&self, value: &Value) -> Option<(i128, i128)> {
        for (terms, _) in &value.0 {
            for &index in terms {
                if !matches!(self.0[index], Symbol::Unary("mask", ..)) {
                    return None;
                }
            }
        }
        self.bounds(value)
    }

    // Bound a polynomial without using the production interval engine.
    // Signed representatives of the coefficients give the same low word.
    // Any wide arithmetic overflow leaves the proof open.
    fn bounds(&self, value: &Value) -> Option<(i128, i128)> {
        // Distribution loses the dependence between 255*a and -a*b.
        // Factor one common symbol before bounding the remaining sum.
        if value.0.len() > 1
            && let Some(&common) = value.0[0]
                .0
                .iter()
                .find(|symbol| value.0.iter().all(|(terms, _)| terms.contains(symbol)))
        {
            let mut rest = value.clone();
            for (symbols, _) in &mut rest.0 {
                symbols.remove(symbols.iter().position(|&term| term == common)?);
            }
            let factor = self.symbol_bounds(&self.0[common])?;
            return Self::interval_product(factor, self.bounds(&rest)?);
        }
        let (mut minimum, mut maximum) = (0i128, 0i128);
        for (symbols, bits) in &value.0 {
            let coefficient = i128::from(*bits as i64);
            let (mut low, mut high) = (coefficient, coefficient);
            for &index in symbols {
                let (min, max) = self.symbol_bounds(&self.0[index])?;
                (low, high) = Self::interval_product((low, high), (min, max))?;
            }
            minimum = minimum.checked_add(low)?;
            maximum = maximum.checked_add(high)?;
        }
        Some((minimum, maximum))
    }

    fn interval_product(
        (low, high): (i128, i128),
        (minimum, maximum): (i128, i128),
    ) -> Option<(i128, i128)> {
        let products = [
            low.checked_mul(minimum)?,
            low.checked_mul(maximum)?,
            high.checked_mul(minimum)?,
            high.checked_mul(maximum)?,
        ];
        Some((*products.iter().min()?, *products.iter().max()?))
    }

    fn intern(&mut self, symbol: Symbol) -> Value {
        let index = self
            .0
            .iter()
            .position(|prior| *prior == symbol)
            .unwrap_or_else(|| {
                self.0.push(symbol);
                self.0.len() - 1
            });
        Value(vec![(vec![index], 1)])
    }

    pub(super) fn vector_zero(&mut self) -> Value {
        self.intern(Symbol::VectorZero)
    }

    pub(super) fn input(&mut self, register: u32) -> Value {
        self.intern(Symbol::Input(register))
    }

    pub(super) fn image_address(&mut self, reference: &str) -> Value {
        self.intern(Symbol::ImageAddress(reference.into()))
    }

    pub(super) fn byte_view_address(&mut self, base: Value, offset: Value) -> Value {
        self.intern(Symbol::ByteViewAddress(base, offset))
    }

    pub(super) fn apply(&mut self, name: &str, arguments: &[Value]) -> Check<Value> {
        let literal = Value::literal;
        let integer = |prefix: &str| name.strip_prefix(prefix)?.strip_suffix('}');
        let field = |prefix: &str| name.strip_prefix(prefix)?.strip_suffix(')');
        let signed = |bits: &str| {
            bits.parse::<i32>()
                .map(|value| i64::from(value) as u64)
                .map_err(|_| Unsupported)
        };
        let shift = |bits: &str| {
            bits.parse::<u8>()
                .ok()
                .filter(|count| (1..64).contains(count))
                .ok_or(Unsupported)
        };
        match arguments {
            [] => {
                let bits = if let Some(bits) = field("Const(") {
                    bits.parse().ok()
                } else if let Some(bits) = integer("MaterializeI64{value:Unsigned(") {
                    bits.strip_suffix(')').and_then(|value| value.parse().ok())
                } else {
                    integer("MaterializeI64{value:Signed(")
                        .and_then(|bits| bits.strip_suffix(')'))
                        .and_then(|value| value.parse::<i64>().ok())
                        .map(|value| value as u64)
                };
                bits.map(literal).ok_or(Unsupported)
            }
            [value] => {
                if name == "CopyI64" {
                    return Ok(value.clone());
                }
                if let Some(bits) =
                    integer("WrappingAddI64Immediate{offset:").or_else(|| field("AddImm(_,"))
                {
                    return value.clone().sum(literal(signed(bits)?));
                }
                if let Some(bits) = field("SubImm(_,").or_else(|| {
                    integer("WrappingSubtractI64Immediate{immediate:Unsigned(")?.strip_suffix(')')
                }) {
                    return value.clone().sum(literal(
                        u64::from(bits.parse::<u32>().map_err(|_| Unsupported)?).wrapping_neg(),
                    ));
                }
                if let Some(bits) = field("MulImm(_,")
                    .or_else(|| integer("WrappingMultiplyI64Immediate{immediate:"))
                {
                    return value.clone().product(literal(signed(bits)?));
                }
                if let Some(count) =
                    field("ShlImm(_,").or_else(|| integer("ShiftLeftI64Immediate{shift:"))
                {
                    return value.clone().product(literal(1 << shift(count)?));
                }
                // The unsigned field starts at the least significant
                // bit after a logical shift. Neither field may wrap.
                if let Some((offset, width)) = field("ExtractBits(_,")
                    .and_then(|fields| fields.split_once(','))
                    .or_else(|| integer("ExtractBitsU64{shift:")?.split_once(",width:"))
                {
                    let offset = shift(offset)?;
                    let width = shift(width)?;
                    if offset + width > 64 {
                        return Err(super::Failure::Invalid("field exceeds carrier"));
                    }
                    let shifted = self.unary("logical", offset, value)?;
                    return self.unary("mask", width, &shifted);
                }
                let (operation, amount) = match name {
                    "Not(_)" | "BitwiseNotI64" => ("not", 0),
                    "ZeroExtendU8" | "Zext(_,8)" => ("mask", 8),
                    "ZeroExtendU16" | "Zext(_,16)" => ("mask", 16),
                    "ZeroExtendU32" | "Zext(_,32)" => ("mask", 32),
                    "SignExtendI8" | "Sext(_,8)" => ("sign", 8),
                    "SignExtendI16" | "Sext(_,16)" => ("sign", 16),
                    "SignExtendI32" | "Sext(_,32)" => ("sign", 32),
                    _ => {
                        if let Some(count) =
                            field("AndMask(_,").or_else(|| integer("BitwiseAndI64Mask{width:"))
                        {
                            ("mask", shift(count)?)
                        } else if let Some(count) =
                            field("ShrUImm(_,").or_else(|| integer("ShiftRightU64Immediate{shift:"))
                        {
                            ("logical", shift(count)?)
                        } else if let Some(count) =
                            field("ShrSImm(_,").or_else(|| integer("ShiftRightI64Immediate{shift:"))
                        {
                            ("arithmetic", shift(count)?)
                        } else {
                            return Err(Unsupported);
                        }
                    }
                };
                self.unary(operation, amount, value)
            }
            [left, right] => {
                if name.starts_with("Select") {
                    let (condition, transform) =
                        if let Some(condition) = integer("SelectI64{condition:") {
                            (condition, "None")
                        } else if let Some(body) = integer("SelectTransformedI64{condition:") {
                            let (condition, operation) =
                                body.split_once(",transform:").ok_or(Unsupported)?;
                            if !matches!(operation, "Increment" | "Negate") {
                                return Err(Unsupported);
                            }
                            (condition, operation)
                        } else {
                            let body = integer("Select{transform:")
                                .and_then(|body| body.strip_suffix(",true_val:_,false_val:_"))
                                .ok_or(Unsupported)?;
                            let (operation, condition) =
                                body.split_once(",cond:").ok_or(Unsupported)?;
                            let transform = match operation {
                                "None" => "None",
                                "Some(Increment)" => "Increment",
                                "Some(Negate)" => "Negate",
                                _ => return Err(Unsupported),
                            };
                            (condition, transform)
                        };
                    // CSINC and CSNEG change only the false arm, modulo 2^64.
                    // Apply the operation before comparing or swapping arms.
                    let otherwise = match transform {
                        "Increment" => right.clone().sum(literal(1))?,
                        "Negate" => right.clone().product(literal(u64::MAX))?,
                        _ => right.clone(),
                    };
                    let (canonical, invert) = match condition {
                        "Equal" | "U64LessOrEqual" | "I64LessOrEqual" | "U64LessThan"
                        | "I64LessThan" => (condition, false),
                        "NotEqual" => ("Equal", true),
                        "U64GreaterThan" => ("U64LessOrEqual", true),
                        "I64GreaterThan" => ("I64LessOrEqual", true),
                        "U64GreaterOrEqual" => ("U64LessThan", true),
                        "I64GreaterOrEqual" => ("I64LessThan", true),
                        _ => return Err(Unsupported),
                    };
                    if *left == otherwise {
                        return Ok(left.clone());
                    }
                    let (taken, other) = if invert {
                        (otherwise, left.clone())
                    } else {
                        (left.clone(), otherwise)
                    };
                    return Ok(self.intern(Symbol::Select(
                        std::sync::Arc::from(canonical),
                        taken,
                        other,
                    )));
                }
                let operation = match name {
                    "WrappingAddI64" | "Add(_,_)" => return left.clone().sum(right.clone()),
                    "WrappingSubtractI64" | "Sub(_,_)" => {
                        return left.clone().sum(right.clone().product(literal(u64::MAX))?);
                    }
                    "WrappingMultiplyI64" | "Mul(_,_)" => {
                        return left.clone().product(right.clone());
                    }
                    "BitwiseAndI64" | "And(_,_)" => "and",
                    "BitwiseOrI64" | "Or(_,_)" => "or",
                    "BitwiseXorI64" | "Xor(_,_)" => "xor",
                    _ if name.starts_with("ShiftedAlu") => {
                        let (operation, direction, count) =
                            if let Some(fields) = integer("ShiftedAlu{op:") {
                                let (operation, tail) =
                                    fields.split_once(",dir:").ok_or(Unsupported)?;
                                let (direction, count) =
                                    tail.split_once(",lhs:_,rhs:_,shift:").ok_or(Unsupported)?;
                                (operation, direction, count)
                            } else {
                                let fields = integer("ShiftedAluI64{op:").ok_or(Unsupported)?;
                                let (operation, tail) =
                                    fields.split_once(",shift_kind:").ok_or(Unsupported)?;
                                let (direction, count) =
                                    tail.split_once(",shift:").ok_or(Unsupported)?;
                                (operation, direction, count)
                            };
                        let amount = shift(count)?;
                        let shifted = match direction {
                            "Left" => right.clone().product(literal(1 << amount))?,
                            "RightUnsigned" => self.unary("logical", amount, right)?,
                            "RightSigned" => self.unary("arithmetic", amount, right)?,
                            _ => return Err(Unsupported),
                        };
                        let basic = match operation {
                            "Add" => "Add(_,_)",
                            "Subtract" => "Sub(_,_)",
                            "BitwiseAnd" => "And(_,_)",
                            "BitwiseOr" => "Or(_,_)",
                            "BitwiseXor" => "Xor(_,_)",
                            _ => return Err(Unsupported),
                        };
                        return self.apply(basic, &[left.clone(), shifted]);
                    }
                    _ => {
                        let count = integer("AddShiftedLeft{base:_,index:_,shift:")
                            .or_else(|| integer("AddShiftedLeftI64{shift:"))
                            .ok_or(Unsupported)?;
                        return left
                            .clone()
                            .sum(right.clone().product(literal(1 << shift(count)?))?);
                    }
                };
                let (first, second) = if left <= right {
                    (left, right)
                } else {
                    (right, left)
                };
                if let (Some(left), Some(right)) = (first.constant(), second.constant()) {
                    return Ok(literal(match operation {
                        "and" => left & right,
                        "or" => left | right,
                        "xor" => left ^ right,
                        _ => return Err(Unsupported),
                    }));
                }
                if first == second || first.constant() == Some(0) {
                    return Ok(match (operation, first == second) {
                        ("and", false) | ("xor", true) => literal(0),
                        _ => second.clone(),
                    });
                }
                if operation == "xor" {
                    for (mask, operand) in [(first, second), (second, first)] {
                        if mask.constant() == Some(u64::MAX) {
                            return self.unary("not", 0, operand);
                        }
                    }
                }
                if operation == "and"
                    && let Some(mask) = first.constant()
                {
                    let support = self.possible_bits(second);
                    if mask & support == 0 {
                        return Ok(literal(0));
                    }
                    if !mask & support == 0 {
                        return Ok(second.clone());
                    }
                }
                if operation == "and"
                    && let Some(bits) = first.constant()
                    && bits & bits.wrapping_add(1) == 0
                {
                    return if bits == u64::MAX {
                        Ok(second.clone())
                    } else {
                        self.unary("mask", bits.trailing_ones() as u8, second)
                    };
                }
                if matches!(operation, "or" | "xor")
                    && self.possible_bits(first) & self.possible_bits(second) == 0
                {
                    return first.clone().sum(second.clone());
                }
                Ok(self.intern(Symbol::Binary(operation, first.clone(), second.clone())))
            }
            [left, right, addend]
                if matches!(name, "MultiplyAddI64" | "Madd{lhs:_,rhs:_,addend:_}") =>
            {
                left.clone().product(right.clone())?.sum(addend.clone())
            }
            _ => Err(Unsupported),
        }
    }

    // Below the first overlapping bit no carry is possible. At that
    // bit and above, conservatively allow every bit of the sum.
    pub(super) fn sum_support(left: u64, right: u64) -> u64 {
        let overlap = left & right;
        left | right | overlap.isolate_lowest_one().wrapping_neg()
    }

    fn possible_bits(&self, value: &Value) -> u64 {
        if let Some(bits) = value.constant() {
            return bits;
        }
        if value.0.len() > 1 {
            let mut union = 0;
            for term in &value.0 {
                let support = self.possible_bits(&Value(vec![term.clone()]));
                union = Self::sum_support(union, support);
            }
            return union;
        }
        if let [(symbols, coefficient)] = value.0.as_slice()
            && let [index] = symbols.as_slice()
        {
            // Reduction may combine two shifts of the same symbol into
            // one coefficient. Expand its set bits without distributing
            // through the symbol. A carry can affect all higher bits.
            if !coefficient.is_power_of_two() {
                let unit = self.possible_bits(&Value(vec![(symbols.clone(), 1)]));
                let mut remaining = *coefficient;
                let mut union = 0;
                while remaining != 0 {
                    let shifted = unit << remaining.trailing_zeros();
                    union = Self::sum_support(union, shifted);
                    remaining &= remaining - 1;
                }
                return union;
            }
            if let Symbol::Binary("and", left, right) = &self.0[*index]
                && let Some(mask) = left.constant().or_else(|| right.constant())
            {
                return mask << coefficient.trailing_zeros();
            }
            let bits = match self.symbol_bounds(&self.0[*index]) {
                Some((0, 0)) => 0,
                Some((minimum, maximum))
                    if minimum >= 0 && maximum <= i128::from(u64::MAX) && maximum > 0 =>
                {
                    u64::MAX >> (maximum as u64).leading_zeros()
                }
                _ => u64::MAX,
            };
            return bits << coefficient.trailing_zeros();
        }
        u64::MAX
    }

    fn unary(&mut self, operation: &'static str, amount: u8, value: &Value) -> Check<Value> {
        // Arithmetic and logical right shifts fill with the same zero bits
        // only when the complete dividend has a proved clear sign bit.
        let operation =
            if operation == "arithmetic" && self.unsigned_limit(value) <= i64::MAX as u64 {
                "logical"
            } else {
                operation
            };
        // For unsigned division by 2^amount, a zero upper bound proves
        // the exact quotient. Normalize it before comparing proof subjects.
        if operation == "logical" && self.unsigned_limit(value) >> amount == 0 {
            return Ok(Value::literal(0));
        }
        // The sign fill of an arithmetic shift affects only the high
        // count bits. A low field ending before them reads identical bits.
        if operation == "mask"
            && let [(symbols, 1)] = value.0.as_slice()
            && let [index] = symbols.as_slice()
            && let Symbol::Unary("arithmetic", count, inner) = &self.0[*index]
            && amount + count <= 64
        {
            let shifted = self.unary("logical", *count, &inner.clone())?;
            return self.unary(operation, amount, &shifted);
        }
        if operation == "logical"
            && let [(symbols, 1)] = value.0.as_slice()
            && let [index] = symbols.as_slice()
            && let Symbol::Unary("logical", count, inner) = &self.0[*index]
        {
            let total = amount + count;
            return if total >= 64 {
                Ok(Value::literal(0))
            } else {
                self.unary(operation, total, &inner.clone())
            };
        }
        if matches!(operation, "mask" | "sign")
            && let Some((low, high)) = self.bounds(value)
        {
            let limit = 1i128 << (amount - u8::from(operation == "sign"));
            let minimum = if operation == "sign" { -limit } else { 0 };
            if low >= minimum && high < limit {
                return Ok(value.clone());
            }
        }
        // A second extension reads only the low bits. Prior extension
        // above that width cannot influence any of those bits.
        if matches!(operation, "mask" | "sign")
            && let [(symbols, 1)] = value.0.as_slice()
            && let [index] = symbols.as_slice()
            && let Symbol::Unary("mask" | "sign", width, inner) = &self.0[*index]
            && *width >= amount
        {
            return self.unary(operation, amount, &inner.clone());
        }
        if let Some(bits) = value.constant() {
            return Ok(Value::literal(match operation {
                "not" => !bits,
                "mask" => bits & ((1 << amount) - 1),
                "sign" => (((bits << (64 - amount)) as i64) >> (64 - amount)) as u64,
                "logical" => bits >> amount,
                "arithmetic" => ((bits as i64) >> amount) as u64,
                _ => return Err(Unsupported),
            }));
        }
        Ok(self.intern(Symbol::Unary(operation, amount, value.clone())))
    }
}
