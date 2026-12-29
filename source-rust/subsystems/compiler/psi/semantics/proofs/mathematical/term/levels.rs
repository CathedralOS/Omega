// Iterative universe-level operations, normal-form canonicalization, and ordering/equality checks for `Level`.

use super::Level;
use std::fmt;
use std::hash::{Hash, Hasher};

impl Level {
    /// Required parameter prefix; this does not validate a universe scope.
    #[inline]
    pub fn parameter_arity(&self) -> u32 {
        match self {
            Level::Constant(_) => 0,
            Level::Parameter(index) => index.saturating_add(1),
            Level::Successor(_) | Level::Maximum(_, _) => self.parameter_arity_compound(),
        }
    }

    #[cold]
    #[inline(never)]
    fn parameter_arity_compound(&self) -> u32 {
        let mut current = self;
        let mut pending: Vec<&Level> = Vec::new();
        let mut arity = 0;
        loop {
            match current {
                Level::Parameter(index) => arity = arity.max(index.saturating_add(1)),
                Level::Successor(inner) => {
                    current = inner;
                    continue;
                }
                Level::Maximum(left, right) => {
                    pending.push(right);
                    current = left;
                    continue;
                }
                Level::Constant(_) => {}
            }
            match pending.pop() {
                Some(next) => current = next,
                None => return arity,
            }
        }
    }

    /// Substitute exact universe actuals without resizing or cumulativity.
    pub fn instantiate(&self, arguments: &[Level]) -> Result<Level, u32> {
        instantiate_level(self, arguments)
    }

    /// Closed constants fold, with the original checked overflow boundary.
    pub fn successor(self) -> Option<Level> {
        match self {
            Level::Constant(value) => value.checked_add(1).map(Level::Constant),
            Level::Parameter(_) | Level::Successor(_) | Level::Maximum(_, _) => {
                Some(Level::Successor(Box::new(self)))
            }
        }
    }

    pub fn maximum(self, other: Level) -> Level {
        match (self, other) {
            (Level::Constant(left), Level::Constant(right)) => Level::Constant(left.max(right)),
            (left, right) => Level::Maximum(Box::new(left), Box::new(right)),
        }
    }
}

fn map_parameters<E>(
    root: &Level,
    parameter: &mut impl FnMut(u32) -> Result<Level, E>,
) -> Result<Level, E> {
    match root {
        Level::Constant(value) => return Ok(Level::Constant(*value)),
        Level::Parameter(index) => return parameter(*index),
        Level::Successor(inner) => match inner.as_ref() {
            Level::Constant(value) => {
                return Ok(Level::Successor(Box::new(Level::Constant(*value))));
            }
            Level::Parameter(index) => {
                return Ok(Level::Successor(Box::new(parameter(*index)?)));
            }
            Level::Successor(_) | Level::Maximum(_, _) => {}
        },
        Level::Maximum(left, right) => match (left.as_ref(), right.as_ref()) {
            (Level::Constant(left_value), Level::Constant(right_value)) => {
                return Ok(Level::Maximum(
                    Box::new(Level::Constant(*left_value)),
                    Box::new(Level::Constant(*right_value)),
                ));
            }
            (Level::Constant(left_value), Level::Parameter(right_param)) => {
                return Ok(Level::Maximum(
                    Box::new(Level::Constant(*left_value)),
                    Box::new(parameter(*right_param)?),
                ));
            }
            (Level::Parameter(left_param), Level::Constant(right_value)) => {
                return Ok(Level::Maximum(
                    Box::new(parameter(*left_param)?),
                    Box::new(Level::Constant(*right_value)),
                ));
            }
            (Level::Parameter(left_param), Level::Parameter(right_param)) => {
                let left = parameter(*left_param)?;
                let right = parameter(*right_param)?;
                return Ok(Level::Maximum(Box::new(left), Box::new(right)));
            }
            (
                Level::Constant(..)
                | Level::Parameter(..)
                | Level::Successor(..)
                | Level::Maximum(..),
                Level::Constant(..)
                | Level::Parameter(..)
                | Level::Successor(..)
                | Level::Maximum(..),
            ) => {}
        },
    }
    enum Work<'a> {
        Visit(&'a Level),
        Successor,
        Maximum,
    }
    let mut pending = vec![Work::Visit(root)];
    let mut values = Vec::new();
    while let Some(work) = pending.pop() {
        match work {
            Work::Visit(level) => match level {
                Level::Constant(value) => values.push(Level::Constant(*value)),
                Level::Parameter(index) => values.push(parameter(*index)?),
                Level::Successor(inner) => {
                    pending.push(Work::Successor);
                    pending.push(Work::Visit(inner));
                }
                Level::Maximum(left, right) => {
                    pending.push(Work::Maximum);
                    pending.push(Work::Visit(right));
                    pending.push(Work::Visit(left));
                }
            },
            Work::Successor => {
                let inner = values.pop().expect("successor has one rebuilt child");
                values.push(Level::Successor(Box::new(inner)));
            }
            Work::Maximum => {
                let right = values.pop().expect("maximum has a right child");
                let left = values.pop().expect("maximum has a left child");
                values.push(Level::Maximum(Box::new(left), Box::new(right)));
            }
        }
    }
    debug_assert_eq!(values.len(), 1);
    Ok(values.pop().expect("a level has one rebuilt root"))
}

// All compound `Level` traversals (`Clone`, `PartialEq`, `Hash`, `Debug`, `Drop`,
// `parameter_arity`, and `map_parameters`) use explicit worklists rather than
// recursion so deeply nested `Successor`/`Maximum` trees cannot overflow the call stack,
// while leaf `Constant`/`Parameter` cases stay inline on the fast path.
impl Clone for Level {
    #[inline]
    fn clone(&self) -> Self {
        match self {
            Level::Constant(value) => Level::Constant(*value),
            Level::Parameter(index) => Level::Parameter(*index),
            Level::Successor(_) | Level::Maximum(_, _) => self.clone_compound(),
        }
    }
}

impl Level {
    #[cold]
    #[inline(never)]
    fn clone_compound(&self) -> Self {
        map_parameters(self, &mut |index| {
            Ok::<_, std::convert::Infallible>(Level::Parameter(index))
        })
        .expect("copying level syntax cannot refuse")
    }

    #[cold]
    #[inline(never)]
    fn eq_compound(&self, other: &Self) -> bool {
        let mut current = (self, other);
        let mut pending: Vec<(&Level, &Level)> = Vec::new();
        loop {
            match current {
                (Level::Constant(left), Level::Constant(right))
                | (Level::Parameter(left), Level::Parameter(right)) => {
                    if left != right {
                        return false;
                    }
                }
                (Level::Successor(left), Level::Successor(right)) => {
                    current = (left, right);
                    continue;
                }
                (Level::Maximum(ll, lr), Level::Maximum(rl, rr)) => {
                    pending.push((lr, rr));
                    current = (ll, rl);
                    continue;
                }
                _ => return false,
            }
            let Some(next) = pending.pop() else {
                return true;
            };
            current = next;
        }
    }

    #[cold]
    #[inline(never)]
    fn hash_compound<H: Hasher>(&self, state: &mut H) {
        let mut current = self;
        let mut pending: Vec<&Level> = Vec::new();
        loop {
            std::mem::discriminant(current).hash(state);
            match current {
                Level::Constant(value) | Level::Parameter(value) => value.hash(state),
                Level::Successor(inner) => {
                    current = inner;
                    continue;
                }
                Level::Maximum(left, right) => {
                    pending.push(right);
                    current = left;
                    continue;
                }
            }
            match pending.pop() {
                Some(next) => current = next,
                None => return,
            }
        }
    }

    #[cold]
    #[inline(never)]
    fn drop_compound(&mut self) {
        fn detach(level: &mut Level, pending: &mut Vec<Level>) {
            let mut detach_child = |child: &mut Level| {
                // A leaf has no subtree to detach and can drop in its existing box.
                if matches!(child, Level::Successor(_) | Level::Maximum(_, _)) {
                    pending.push(std::mem::replace(child, Level::Constant(0)));
                }
            };
            match level {
                Level::Successor(inner) => detach_child(inner),
                Level::Maximum(left, right) => {
                    detach_child(right);
                    detach_child(left);
                }
                Level::Constant(_) | Level::Parameter(_) => {}
            }
        }
        let mut pending = Vec::new();
        detach(self, &mut pending);
        while let Some(mut level) = pending.pop() {
            detach(&mut level, &mut pending);
        }
    }
}

impl PartialEq for Level {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        if std::ptr::eq(self, other) {
            return true;
        }
        match (self, other) {
            (Level::Constant(left), Level::Constant(right))
            | (Level::Parameter(left), Level::Parameter(right)) => left == right,
            (Level::Successor(_), Level::Successor(_))
            | (Level::Maximum(_, _), Level::Maximum(_, _)) => self.eq_compound(other),
            _ => false,
        }
    }
}
impl Eq for Level {}

impl Hash for Level {
    #[inline]
    fn hash<H: Hasher>(&self, state: &mut H) {
        match self {
            Level::Constant(value) | Level::Parameter(value) => {
                std::mem::discriminant(self).hash(state);
                value.hash(state);
            }
            Level::Successor(_) | Level::Maximum(_, _) => self.hash_compound(state),
        }
    }
}

impl fmt::Debug for Level {
    fn fmt(&self, output: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Level::Constant(value) => {
                return output.debug_tuple("Constant").field(value).finish();
            }
            Level::Parameter(index) => {
                return output.debug_tuple("Parameter").field(index).finish();
            }
            Level::Successor(_) | Level::Maximum(_, _) => {}
        }
        enum Work<'a> {
            Visit(&'a Level, usize),
            Text(&'static str),
            Indent(usize),
        }
        let pretty = output.alternate();
        let mut pending = vec![Work::Visit(self, 0)];
        while let Some(work) = pending.pop() {
            match work {
                Work::Text(text) => output.write_str(text)?,
                Work::Indent(count) => {
                    for _ in 0..count {
                        output.write_str(" ")?;
                    }
                }
                Work::Visit(level, indent) => {
                    let name = match level {
                        Level::Constant(_) => "Constant",
                        Level::Parameter(_) => "Parameter",
                        Level::Successor(_) => "Successor",
                        Level::Maximum(_, _) => "Maximum",
                    };
                    write!(output, "{name}(")?;
                    if pretty {
                        output.write_str("\n")?;
                    }
                    pending.push(Work::Text(")"));
                    if pretty {
                        pending.push(Work::Indent(indent));
                    }
                    match level {
                        Level::Constant(value) | Level::Parameter(value) => {
                            if pretty {
                                for _ in 0..indent + 4 {
                                    output.write_str(" ")?;
                                }
                            }
                            write!(output, "{value:?}")?;
                            if pretty {
                                output.write_str(",\n")?;
                            }
                        }
                        Level::Successor(inner) => {
                            if pretty {
                                pending.push(Work::Text(",\n"));
                            }
                            pending.push(Work::Visit(inner, indent + 4));
                            if pretty {
                                pending.push(Work::Indent(indent + 4));
                            }
                        }
                        Level::Maximum(left, right) => {
                            if pretty {
                                pending.push(Work::Text(",\n"));
                            }
                            pending.push(Work::Visit(right, indent + 4));
                            if pretty {
                                pending.push(Work::Indent(indent + 4));
                            }
                            pending.push(Work::Text(if pretty { ",\n" } else { ", " }));
                            pending.push(Work::Visit(left, indent + 4));
                            if pretty {
                                pending.push(Work::Indent(indent + 4));
                            }
                        }
                    }
                }
            }
        }
        Ok(())
    }
}

impl Drop for Level {
    #[inline]
    fn drop(&mut self) {
        if !matches!(self, Level::Constant(_) | Level::Parameter(_)) {
            self.drop_compound();
        }
    }
}

const INLINE_LEVEL_PARAMS: usize = 4;

struct NormalLevel {
    constant: u64, // Constant floor; zeroed in `normal_form` when dominated by `max_param_offset` so equal levels compare identically.
    max_param_offset: u64, // Largest `+k` offset seen on any parameter; tracks whether parameters dominate `constant`.
    inline: [(u32, u64); INLINE_LEVEL_PARAMS], // Sorted `(param, max_offset)` pairs; active only while `spill.is_empty()`.
    inline_len: usize, // Valid prefix length of `inline` (`0..=INLINE_LEVEL_PARAMS`).
    spill: Vec<(u32, u64)>, // Sorted `(param, max_offset)` pairs once distinct parameters exceed `INLINE_LEVEL_PARAMS`.
}

impl NormalLevel {
    #[inline]
    fn new() -> Self {
        Self {
            constant: 0,
            max_param_offset: 0,
            inline: [(0, 0); INLINE_LEVEL_PARAMS],
            inline_len: 0,
            spill: Vec::new(),
        }
    }

    #[inline]
    fn offsets(&self) -> &[(u32, u64)] {
        if self.spill.is_empty() {
            &self.inline[..self.inline_len]
        } else {
            &self.spill
        }
    }

    #[inline]
    fn record_param(&mut self, parameter: u32, offset: u64) {
        self.constant = self.constant.max(offset);
        self.max_param_offset = self.max_param_offset.max(offset);
        if self.spill.is_empty() {
            if self.inline_len == 0 {
                self.inline[0] = (parameter, offset);
                self.inline_len = 1;
                return;
            }
            let last_index = self.inline_len - 1;
            let (last_parameter, last_offset) = self.inline[last_index];
            if parameter >= last_parameter {
                if parameter == last_parameter {
                    if offset > last_offset {
                        self.inline[last_index].1 = offset;
                    }
                } else if self.inline_len < INLINE_LEVEL_PARAMS {
                    self.inline[self.inline_len] = (parameter, offset);
                    self.inline_len += 1;
                } else {
                    self.spill.reserve(INLINE_LEVEL_PARAMS + 1);
                    self.spill.extend_from_slice(&self.inline);
                    self.spill.push((parameter, offset));
                }
                return;
            }
            let (first_parameter, first_offset) = self.inline[0];
            let lookup = if parameter <= first_parameter {
                if parameter == first_parameter {
                    if offset > first_offset {
                        self.inline[0].1 = offset;
                    }
                    return;
                }
                Err(0)
            } else if last_index <= 1 {
                Err(1)
            } else {
                match self.inline[1..last_index]
                    .binary_search_by_key(&parameter, |&(entry_param, _)| entry_param)
                {
                    Ok(index) => Ok(1 + index),
                    Err(index) => Err(1 + index),
                }
            };
            match lookup {
                Ok(index) => {
                    if offset > self.inline[index].1 {
                        self.inline[index].1 = offset;
                    }
                }
                Err(index) => {
                    if self.inline_len < INLINE_LEVEL_PARAMS {
                        self.inline.copy_within(index..self.inline_len, index + 1);
                        self.inline[index] = (parameter, offset);
                        self.inline_len += 1;
                    } else {
                        self.spill.reserve(INLINE_LEVEL_PARAMS + 1);
                        self.spill.extend_from_slice(&self.inline[..index]);
                        self.spill.push((parameter, offset));
                        self.spill.extend_from_slice(&self.inline[index..]);
                    }
                }
            }
        } else {
            if let Some((last_parameter, last_offset)) = self.spill.last_mut() {
                match (*last_parameter).cmp(&parameter) {
                    std::cmp::Ordering::Less => {
                        self.spill.push((parameter, offset));
                        return;
                    }
                    std::cmp::Ordering::Equal => {
                        if offset > *last_offset {
                            *last_offset = offset;
                        }
                        return;
                    }
                    std::cmp::Ordering::Greater => {}
                }
            }
            let last_index = self.spill.len() - 1;
            let lookup = if parameter <= self.spill[0].0 {
                if parameter == self.spill[0].0 {
                    Ok(0)
                } else {
                    Err(0)
                }
            } else if last_index <= 1 {
                Err(1)
            } else {
                match self.spill[1..last_index]
                    .binary_search_by_key(&parameter, |&(entry_param, _)| entry_param)
                {
                    Ok(index) => Ok(1 + index),
                    Err(index) => Err(1 + index),
                }
            };
            match lookup {
                Ok(index) => {
                    if offset > self.spill[index].1 {
                        self.spill[index].1 = offset;
                    }
                }
                Err(index) => self.spill.insert(index, (parameter, offset)),
            }
        }
    }

    #[inline]
    fn floor(&self) -> u64 {
        self.constant.max(self.max_param_offset)
    }
}

impl PartialEq for NormalLevel {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        self.constant == other.constant && self.offsets() == other.offsets()
    }
}

impl Eq for NormalLevel {}

fn normal_form(root: &Level) -> NormalLevel {
    let mut form = NormalLevel::new();
    let mut pending: Vec<(&Level, u64)> = Vec::new();
    let mut current = (root, 0u64);
    loop {
        let (level, offset) = current;
        match level {
            Level::Constant(value) => form.constant = form.constant.max(u64::from(*value) + offset),
            Level::Parameter(index) => form.record_param(*index, offset),
            Level::Successor(inner) => {
                current = (inner, offset + 1);
                continue;
            }
            Level::Maximum(left, right) => {
                pending.push((right, offset));
                current = (left, offset);
                continue;
            }
        }
        match pending.pop() {
            Some(next) => current = next,
            None => break,
        }
    }
    // Because every parameter ranges over >= 0, `max(p + k, c)` equals `p + k`
    // whenever `k >= c`. Clearing the dominated constant makes normal forms unique.
    if !form.offsets().is_empty() && form.max_param_offset >= form.constant {
        form.constant = 0;
    }
    form
}

pub(crate) fn levels_equal(mut left: &Level, mut right: &Level) -> bool {
    if std::ptr::eq(left, right) {
        return true;
    }
    while let (Level::Successor(left_inner), Level::Successor(right_inner)) = (left, right) {
        left = left_inner;
        right = right_inner;
    }
    match (left, right) {
        (Level::Constant(left_value), Level::Constant(right_value))
        | (Level::Parameter(left_value), Level::Parameter(right_value)) => {
            left_value == right_value
        }
        (Level::Constant(_), Level::Parameter(_)) | (Level::Parameter(_), Level::Constant(_)) => {
            false
        }
        _ => normal_form(left) == normal_form(right),
    }
}

pub(crate) fn level_leq(mut left: &Level, mut right: &Level) -> bool {
    if std::ptr::eq(left, right) {
        return true;
    }
    while let (Level::Successor(left_inner), Level::Successor(right_inner)) = (left, right) {
        left = left_inner;
        right = right_inner;
    }
    match (left, right) {
        (Level::Constant(left_value), Level::Constant(right_value)) => {
            return left_value <= right_value;
        }
        (Level::Constant(0), _) => return true,
        (Level::Parameter(left_param), Level::Parameter(right_param)) => {
            return left_param == right_param;
        }
        (
            Level::Constant(..) | Level::Parameter(..) | Level::Successor(..) | Level::Maximum(..),
            Level::Constant(..) | Level::Parameter(..) | Level::Successor(..) | Level::Maximum(..),
        ) => {}
    }
    let left = normal_form(left);
    let right = normal_form(right);
    if left.floor() > right.floor() {
        return false;
    }
    let right_offsets = right.offsets();
    let mut right_index = 0;
    for &(param, left_offset) in left.offsets() {
        while right_index < right_offsets.len() && right_offsets[right_index].0 < param {
            right_index += 1;
        }
        if right_index >= right_offsets.len()
            || right_offsets[right_index].0 != param
            || left_offset > right_offsets[right_index].1
        {
            return false;
        }
        right_index += 1;
    }
    true
}

pub(crate) fn instantiate_level(level: &Level, arguments: &[Level]) -> Result<Level, u32> {
    map_parameters(level, &mut |index| {
        arguments
            .get(usize::try_from(index).unwrap_or(usize::MAX))
            .cloned()
            .ok_or(index)
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn normal_level_handles_inline_and_spill_parameter_sets() {
        // 6 distinct parameters spill beyond INLINE_LEVEL_PARAMS (4) in both orders.
        let mut left_term = Level::Parameter(5);
        for parameter in [3, 1, 4, 0, 2] {
            left_term = left_term.maximum(Level::Parameter(parameter));
        }
        let mut right_term = Level::Parameter(0);
        for parameter in 1..=5 {
            right_term = right_term.maximum(Level::Parameter(parameter));
        }
        assert!(levels_equal(&left_term, &right_term));
        assert!(level_leq(&left_term, &right_term));
        assert!(level_leq(&right_term, &left_term));
        assert_eq!(left_term.parameter_arity(), 6);

        let boosted = right_term
            .clone()
            .maximum(Level::Parameter(3).successor().unwrap());
        assert!(level_leq(&left_term, &boosted));
        assert!(!level_leq(&boosted, &left_term));
    }
}
