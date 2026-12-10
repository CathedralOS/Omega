use semantic_vocabulary::ValueId;

pub enum UnchangedScalarOrigin<Identity> {
    Known(Identity),
    Incoming(Vec<ValueId>),
}

pub fn unchanged_scalar_identity<Identity: Clone + Eq>(
    value: ValueId,
    mut origin: impl FnMut(ValueId) -> Option<UnchangedScalarOrigin<Identity>>,
) -> Option<Identity> {
    fn resolve<Identity: Clone + Eq>(
        value: ValueId,
        origin: &mut impl FnMut(ValueId) -> Option<UnchangedScalarOrigin<Identity>>,
        active: &mut Vec<ValueId>,
        completed: &mut Vec<(ValueId, Option<Identity>)>,
    ) -> Option<Identity> {
        if let Some((_, result)) = completed.iter().find(|(known, _)| *known == value) {
            return result.clone();
        }
        if active.contains(&value) {
            return None;
        }
        active.push(value);
        let result = (|| match origin(value)? {
            UnchangedScalarOrigin::Known(identity) => Some(identity),
            UnchangedScalarOrigin::Incoming(values) => {
                let mut values = values.into_iter();
                let first = resolve(values.next()?, origin, active, completed)?;
                for value in values {
                    if resolve(value, origin, active, completed)? != first {
                        return None;
                    }
                }
                Some(first)
            }
        })();
        active.pop();
        completed.push((value, result.clone()));
        result
    }
    // Fast-path direct origins (`None`, `Known`, or empty `Incoming`) without
    // allocating cycle-tracking or memoization tables.
    let values = match origin(value)? {
        UnchangedScalarOrigin::Known(identity) => return Some(identity),
        UnchangedScalarOrigin::Incoming(values) => values,
    };
    let mut values = values.into_iter();
    let first_incoming = values.next()?;
    // Fast-path single-predecessor direct hops (`value -> next -> Known(id)` or `None`),
    // avoiding `active` and `completed` allocations on simple SSA copies.
    if values.as_slice().is_empty() {
        if first_incoming == value {
            return None;
        }
        let nested = match origin(first_incoming)? {
            UnchangedScalarOrigin::Known(identity) => return Some(identity),
            UnchangedScalarOrigin::Incoming(nested) => nested,
        };
        let mut nested = nested.into_iter();
        let first_nested = nested.next()?;
        let mut active = vec![value, first_incoming];
        let mut completed = Vec::new();
        let first = resolve(first_nested, &mut origin, &mut active, &mut completed)?;
        for incoming in nested {
            if resolve(incoming, &mut origin, &mut active, &mut completed)? != first {
                return None;
            }
        }
        return Some(first);
    }
    let mut active = vec![value];
    let mut completed = Vec::new();
    let first = resolve(first_incoming, &mut origin, &mut active, &mut completed)?;
    for incoming in values {
        if resolve(incoming, &mut origin, &mut active, &mut completed)? != first {
            return None;
        }
    }
    Some(first)
}
