// We close semantic formals and native-only direct callback arguments into a contiguous native parameter telescope and project foreign scalar formals onto their native ordinals.

use crate::{
    BoundaryNativeParameterGeometry, BoundaryNativeParameterOrigin, BoundaryNativeParameterShape,
    NativeCallbackDemand, NativeParameterId, NativePlace,
};
use semantic_vocabulary::ScalarType;
use target::NativeTarget;
use terminal_psi::CallingDirectCallback;

pub struct NativeParameterTelescope {
    pub parameters: Vec<BoundaryNativeParameterGeometry>,
}

impl BoundaryNativeParameterShape {
    // @Incomplete: 32-bit targets (e.g. wasm32) cannot pass direct callbacks
    // until non-8/8 function-pointer shapes are admitted here.
    pub fn function_pointer(target: NativeTarget) -> Result<Self, String> {
        if target.pointer_size != 8 || target.pointer_alignment != 8 {
            return Err(format!(
                "direct callback parameters currently require an admitted 8/8 target function-pointer shape, got {}/{}",
                target.pointer_size, target.pointer_alignment
            ));
        }
        Ok(Self::TargetFunctionPointer {
            byte_size: 8,
            alignment: 8,
        })
    }
}

struct FreshParameterIdIndex {
    // Open-addressed FNV-1a table storing indices into `parameters`; empty
    // until `parameters.len() > LINEAR_THRESHOLD` so small signatures skip allocating.
    buckets: Vec<u32>,
}

impl FreshParameterIdIndex {
    const EMPTY: u32 = u32::MAX;
    const LINEAR_THRESHOLD: usize = 8;

    fn new() -> Self {
        Self {
            buckets: Vec::new(),
        }
    }

    fn hash_id(id: NativeParameterId) -> u64 {
        let mut hash: u64 = 0xcbf2_9ce4_8422_2325;
        for byte in id.get().to_le_bytes() {
            hash ^= u64::from(byte);
            hash = hash.wrapping_mul(0x0000_0100_0000_01b3);
        }
        hash
    }

    fn rebuild(&mut self, parameters: &[BoundaryNativeParameterGeometry], capacity: usize) {
        let table_len = capacity.next_power_of_two().max(32);
        self.buckets.clear();
        self.buckets.resize(table_len, Self::EMPTY);
        let mask = table_len - 1;
        for (index, parameter) in parameters.iter().enumerate() {
            let mut slot = (Self::hash_id(parameter.identity) as usize) & mask;
            while self.buckets[slot] != Self::EMPTY {
                slot = (slot + 1) & mask;
            }
            self.buckets[slot] = index as u32;
        }
    }

    fn check_and_record(
        &mut self,
        parameters: &[BoundaryNativeParameterGeometry],
        identity: NativeParameterId,
        ordinal: u32,
    ) -> Result<(), String> {
        if self.buckets.is_empty() {
            if parameters.len() <= Self::LINEAR_THRESHOLD {
                return validate_fresh_native_parameter_identity(
                    parameters.iter().map(|prior| prior.identity),
                    identity,
                    ordinal,
                );
            }
            self.rebuild(parameters, parameters.len() * 2);
        }
        // Integer 0.7 load-factor check without floating-point or division.
        if (parameters.len() + 1) * 10 >= self.buckets.len() * 7 {
            self.rebuild(parameters, self.buckets.len() * 2);
        }
        let mask = self.buckets.len() - 1;
        let mut slot = (Self::hash_id(identity) as usize) & mask;
        loop {
            let existing = self.buckets[slot];
            if existing == Self::EMPTY {
                self.buckets[slot] = parameters.len() as u32;
                return Ok(());
            }
            if parameters[existing as usize].identity == identity {
                return Err(format!(
                    "boundary runtime parameter {ordinal} collides with an earlier exact parameter on one compact native-parameter report identity"
                ));
            }
            slot = (slot + 1) & mask;
        }
    }
}

impl NativeParameterTelescope {
    pub fn close(
        semantic: impl IntoIterator<Item = BoundaryNativeParameterGeometry>,
        callbacks: impl IntoIterator<Item = CallingDirectCallback>,
        target: NativeTarget,
    ) -> Result<Self, String> {
        let semantic = semantic.into_iter();
        let callbacks = callbacks.into_iter();
        let mut parameters = Vec::<BoundaryNativeParameterGeometry>::with_capacity(
            semantic
                .size_hint()
                .0
                .saturating_add(callbacks.size_hint().0),
        );
        let mut fresh_ids = FreshParameterIdIndex::new();
        for parameter in semantic {
            if !matches!(
                parameter.origin,
                BoundaryNativeParameterOrigin::SemanticFormal { .. }
            ) {
                return Err(
                    "native telescope semantic input contains a native-only parameter".into(),
                );
            }
            fresh_ids.check_and_record(
                &parameters,
                parameter.identity,
                parameter.native_ordinal,
            )?;
            parameters.push(parameter);
        }
        for callback in callbacks {
            fresh_ids.check_and_record(&parameters, callback.identity, callback.native_ordinal)?;
            parameters.push(BoundaryNativeParameterGeometry {
                identity: callback.identity,
                native_ordinal: callback.native_ordinal,
                shape: BoundaryNativeParameterShape::function_pointer(target)?,
                origin: BoundaryNativeParameterOrigin::PrivateCallback {
                    binder: callback.binder,
                    requirement: callback.requirement,
                },
            });
        }
        if parameters.len() > 1
            && !parameters.is_sorted_by_key(|parameter| parameter.native_ordinal)
        {
            parameters.sort_unstable_by_key(|parameter| parameter.native_ordinal);
        }
        for (expected, parameter) in parameters.iter().enumerate() {
            if usize::try_from(parameter.native_ordinal).ok() != Some(expected) {
                return Err(format!(
                    "native parameter telescope has position {} where contiguous position {expected} is required",
                    parameter.native_ordinal
                ));
            }
        }
        Ok(Self { parameters })
    }

    pub fn direct_demands(&self) -> impl Iterator<Item = NativeCallbackDemand> + '_ {
        self.parameters
            .iter()
            .filter_map(|parameter| match parameter.origin {
                BoundaryNativeParameterOrigin::PrivateCallback { requirement, .. } => {
                    Some(NativeCallbackDemand {
                        destination: NativePlace::Parameter(parameter.identity),
                        requirement,
                    })
                }
                BoundaryNativeParameterOrigin::SemanticFormal { .. } => None,
            })
    }
}

pub fn validate_fresh_native_parameter_identity(
    prior: impl IntoIterator<Item = NativeParameterId>,
    identity: NativeParameterId,
    ordinal: u32,
) -> Result<(), String> {
    if prior.into_iter().any(|candidate| candidate == identity) {
        return Err(format!(
            "boundary runtime parameter {ordinal} collides with an earlier exact parameter on one compact native-parameter report identity"
        ));
    }
    Ok(())
}

impl crate::BoundaryCallingApplication {
    /// Project the foreign frame's scalar formals onto their checked native ordinals.
    pub fn foreign_scalar_parameters(
        &self,
        formal_count: usize,
        formals: &[(usize, ScalarType)],
    ) -> Result<Vec<Option<ScalarType>>, String> {
        let rows = self
            .signature
            .native_parameters
            .span(self.signature.native_parameter_rows)
            .ok_or("foreign frame scalar transport has stale native telescope storage")?;
        let count = self.plan.plan().call.parameters.len();
        if rows.len() != count {
            return Err("foreign frame scalar transport has an incomplete native telescope".into());
        }
        let mut result = vec![None; count];
        let mut native_seen = super::CompactSeenSet::new(count);
        let mut scalar_seen = super::CompactSeenSet::new(formals.len());
        let sorted_formals: Option<Vec<(usize, usize)>> = (rows.len() > 1 && formals.len() > 8)
            .then(|| {
                let mut pairs: Vec<_> = formals
                    .iter()
                    .enumerate()
                    .map(|(index, &(position, _))| (position, index))
                    .collect();
                if !pairs.is_sorted() {
                    pairs.sort_unstable();
                }
                pairs
            });
        for row in rows {
            let ordinal = usize::try_from(row.native_ordinal)
                .map_err(|_| "foreign frame native ordinal overflows")?;
            let was_seen = native_seen
                .mark(ordinal)
                .ok_or("foreign frame native ordinal is outside its calling plan")?;
            if was_seen {
                return Err("foreign frame native ordinal is repeated".into());
            }
            let BoundaryNativeParameterOrigin::SemanticFormal { formal_ordinal } = row.origin
            else {
                continue;
            };
            let formal = usize::try_from(formal_ordinal)
                .map_err(|_| "foreign frame semantic ordinal overflows")?;
            if formal >= formal_count {
                return Err("foreign frame semantic ordinal is outside its declaration".into());
            }
            let matched = match &sorted_formals {
                Some(indexed) => {
                    let index_position =
                        indexed.partition_point(|&(position, _)| position < formal);
                    indexed
                        .get(index_position)
                        .filter(|&&(position, _)| position == formal)
                        .map(|&(_, index)| (index, formals[index].1))
                }
                None => formals
                    .iter()
                    .enumerate()
                    .find(|(_, (position, _))| *position == formal)
                    .map(|(index, &(_, scalar))| (index, scalar)),
            };
            if let Some((index, scalar)) = matched {
                if !matches!(scalar_seen.mark(index), Some(false)) {
                    return Err("foreign frame scalar formal has repeated native transport".into());
                }
                result[ordinal] = Some(scalar);
            }
        }
        if scalar_seen.has_unseen() {
            return Err("foreign frame lost a scalar formal's native transport".into());
        }
        Ok(result)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{CallbackRequirementId, StaticMachineBinderId};

    fn target() -> NativeTarget {
        target::TargetProfile::from_omega_target_name(Some("linux_x86_64"))
            .unwrap()
            .native_target()
    }

    fn semantic(
        identity: u64,
        native_ordinal: u32,
        formal_ordinal: u32,
    ) -> BoundaryNativeParameterGeometry {
        BoundaryNativeParameterGeometry {
            identity: NativeParameterId::new(identity).unwrap(),
            native_ordinal,
            shape: BoundaryNativeParameterShape::Semantic(formal_ordinal as u16),
            origin: BoundaryNativeParameterOrigin::SemanticFormal { formal_ordinal },
        }
    }

    fn callback(identity: u64, native_ordinal: u32) -> CallingDirectCallback {
        CallingDirectCallback {
            identity: NativeParameterId::new(identity).unwrap(),
            native_ordinal,
            binder: StaticMachineBinderId::new(identity + 1000).unwrap(),
            requirement: CallbackRequirementId::new(identity + 2000).unwrap(),
        }
    }

    #[test]
    fn mixed_native_order_keeps_semantic_origins_and_all_direct_demands() {
        let closed = NativeParameterTelescope::close(
            [semantic(1, 1, 0), semantic(2, 3, 1)],
            [callback(102, 4), callback(100, 0), callback(101, 2)],
            target(),
        )
        .unwrap();
        assert_eq!(
            closed
                .parameters
                .iter()
                .map(|row| row.identity.get())
                .collect::<Vec<_>>(),
            [100, 1, 101, 2, 102]
        );
        assert_eq!(closed.parameters[1], semantic(1, 1, 0));
        assert_eq!(closed.parameters[3], semantic(2, 3, 1));
        let demands = closed.direct_demands().collect::<Vec<_>>();
        assert_eq!(demands.len(), 3);
        for (demand, identity) in demands.iter().zip([100, 101, 102]) {
            assert_eq!(
                demand.destination,
                NativePlace::Parameter(NativeParameterId::new(identity).unwrap())
            );
            assert_eq!(
                demand.requirement,
                CallbackRequirementId::new(identity + 2000).unwrap()
            );
        }
    }

    #[test]
    fn duplicate_id_ordinal_gap_and_unadmitted_pointer_shape_refuse() {
        let collision =
            NativeParameterTelescope::close([semantic(1, 0, 0)], [callback(1, 1)], target())
                .err()
                .unwrap();
        assert!(collision.contains("compact native-parameter report identity"));
        let gap = NativeParameterTelescope::close([semantic(1, 1, 0)], [], target())
            .err()
            .unwrap();
        assert!(gap.contains("contiguous position 0"));
        let ordinal =
            NativeParameterTelescope::close([semantic(1, 0, 0)], [callback(2, 0)], target())
                .err()
                .unwrap();
        assert!(ordinal.contains("contiguous position 1"));
        let mut invalid = target();
        invalid.pointer_size = 4;
        let pointer = NativeParameterTelescope::close([], [callback(1, 0)], invalid)
            .err()
            .unwrap();
        assert!(pointer.contains("8/8 target function-pointer shape"));
    }

    #[test]
    fn large_telescope_hash_index_accepts_unique_and_rejects_duplicate_identities() {
        let semantics: Vec<_> = (0..24u32)
            .map(|ordinal| semantic(u64::from(ordinal) + 1, ordinal * 2, ordinal))
            .collect();
        let callbacks: Vec<_> = (0..24u32)
            .map(|ordinal| callback(u64::from(ordinal) + 100, ordinal * 2 + 1))
            .collect();
        let closed =
            NativeParameterTelescope::close(semantics.clone(), callbacks.clone(), target())
                .expect("48 unique parameters must close cleanly");
        assert_eq!(closed.parameters.len(), 48);
        assert_eq!(closed.direct_demands().count(), 24);

        let mut dup_callbacks = callbacks;
        dup_callbacks[20].identity = NativeParameterId::new(15).unwrap();
        let error = NativeParameterTelescope::close(semantics, dup_callbacks, target())
            .err()
            .expect("duplicate identity above threshold must be rejected");
        assert!(
            error.contains("compact native-parameter report identity"),
            "unexpected error: {error}"
        );
    }
}
