// We define the source-free public boundary value graph and classify its recursive shapes into target ABI classes for a selected `CallingPolicy`.

use crate::{CallingPolicy, ValueClass, ValueShape};

/// The ABI position of an opaque value in the published movement plan.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum BoundaryOpaqueRepresentationMovementRole {
    Parameter {
        formal_ordinal: u32,
        native_ordinal: u32,
    },
    Result,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum BoundaryValueClass {
    Integer,
    Float,
    Reference,
    FixedArray {
        element: u16,
        length: u16,
        element_stride: Option<u16>,
    },
    Record {
        first_field: u16,
        field_count: u16,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryValueShape {
    pub class: BoundaryValueClass,
    pub byte_size: u16, // Semantic storage size in bytes; must match the published ABI shape.
    pub alignment: u16, // Semantic alignment in bytes; must be a nonzero power of two.
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryValueField {
    pub shape: u16,       // Index into `BoundaryValueGraph::shapes`.
    pub byte_offset: u16, // Offset from the enclosing record's byte 0.
}

impl BoundaryValueShape {
    pub const fn class(self) -> BoundaryValueClass {
        self.class
    }

    pub const fn byte_size(self) -> u16 {
        self.byte_size
    }

    pub const fn alignment(self) -> u16 {
        self.alignment
    }
}

impl BoundaryValueField {
    pub const fn shape(self) -> u16 {
        self.shape
    }

    pub const fn byte_offset(self) -> u16 {
        self.byte_offset
    }
}

pub struct BoundaryValueGraph<'a> {
    pub shapes: &'a [BoundaryValueShape], // Flat node table indexed by `u16` shape roots.
    pub fields: &'a [BoundaryValueField], // Contiguous field spans sliced by `Record { first_field, field_count }`.
}

impl BoundaryValueGraph<'_> {
    pub fn classify(&self, root: u16, policy: CallingPolicy) -> Result<ValueShape, String> {
        let shape = self
            .shapes
            .get(usize::from(root))
            .ok_or_else(|| format!("shape root {root} is outside the normalized graph"))?;
        let class = match shape.class {
            BoundaryValueClass::Integer | BoundaryValueClass::Reference => ValueClass::Integer,
            BoundaryValueClass::Float => ValueClass::Float,
            BoundaryValueClass::FixedArray { .. } | BoundaryValueClass::Record { .. } => {
                classify_boundary_aggregate(self, root, policy)?
            }
        };
        Ok(ValueShape {
            class,
            byte_size: u32::from(shape.byte_size),
            alignment: shape.alignment,
        })
    }

    pub fn validate_abi_shape(
        &self,
        root: u16,
        abi: ValueShape,
        policy: CallingPolicy,
    ) -> Result<(), String> {
        let shape = self
            .shapes
            .get(usize::from(root))
            .ok_or_else(|| format!("shape root {root} is outside the normalized graph"))?;
        if abi.byte_size != u32::from(shape.byte_size) || abi.alignment != shape.alignment {
            return Err(format!(
                "ABI shape {}/{} does not preserve semantic size/alignment {}/{}",
                abi.byte_size, abi.alignment, shape.byte_size, shape.alignment
            ));
        }
        let expected = self.classify(root, policy)?.class;
        if abi.class != expected {
            return Err(format!(
                "policy published ABI class {:?}, but its recursive public shape requires {:?} under {:?}",
                abi.class, expected, policy
            ));
        }
        Ok(())
    }
}

fn classify_boundary_aggregate(
    signature: &BoundaryValueGraph<'_>,
    root: u16,
    policy: CallingPolicy,
) -> Result<ValueClass, String> {
    // Microsoft x64 never splits aggregates into SSE/HFA register banks; they
    // travel as integer-sized words (1/2/4/8 bytes) or caller-copied pointers.
    if policy == CallingPolicy::MicrosoftX64 {
        return Ok(ValueClass::Integer);
    }
    let shape = signature
        .shapes
        .get(usize::from(root))
        .ok_or_else(|| format!("shape root {root} is outside the normalized graph"))?;
    let mut classifier = crate::structural_shapes::LeafClassifier::new(
        ValueShape::integer(u32::from(shape.byte_size), shape.alignment),
        policy,
    );
    collect_boundary_scalar_leaves(signature, root, 0, &mut classifier, 0)?;
    classifier.finish().map_err(str::to_owned)
}

fn collect_boundary_scalar_leaves(
    signature: &BoundaryValueGraph<'_>,
    root: u16,
    base_offset: u16,
    classifier: &mut crate::structural_shapes::LeafClassifier,
    depth: usize,
) -> Result<(), String> {
    // Bounds recursion so a cyclic or malformed serialized graph cannot blow the stack.
    if depth > 32 {
        return Err("boundary shape nesting exceeds 32 levels".to_owned());
    }
    let shape = signature
        .shapes
        .get(usize::from(root))
        .ok_or_else(|| format!("shape root {root} is outside the normalized graph"))?;
    match shape.class {
        BoundaryValueClass::Integer | BoundaryValueClass::Reference => {
            classifier.push(u32::from(base_offset), u32::from(shape.byte_size), false);
        }
        BoundaryValueClass::Float => {
            classifier.push(u32::from(base_offset), u32::from(shape.byte_size), true);
        }
        BoundaryValueClass::FixedArray {
            element,
            length,
            element_stride,
        } => {
            let element_shape = signature
                .shapes
                .get(usize::from(element))
                .ok_or_else(|| format!("array element shape {element} is outside the graph"))?;
            let stride = match element_stride {
                Some(stride) => {
                    if stride < element_shape.byte_size {
                        return Err(format!(
                            "fixed-array element stride {stride} is smaller than element size {}",
                            element_shape.byte_size
                        ));
                    }
                    if element_shape.alignment == 0 || stride % element_shape.alignment != 0 {
                        return Err(format!(
                            "fixed-array element stride {stride} is not a multiple of element alignment {}",
                            element_shape.alignment
                        ));
                    }
                    stride
                }
                None => element_shape.byte_size,
            };
            for index in 0..length {
                let offset = stride
                    .checked_mul(index)
                    .and_then(|offset| base_offset.checked_add(offset))
                    .ok_or_else(|| "fixed-array leaf offset overflows u16".to_owned())?;
                collect_boundary_scalar_leaves(signature, element, offset, classifier, depth + 1)?;
            }
        }
        BoundaryValueClass::Record {
            first_field,
            field_count,
        } => {
            let start = usize::from(first_field);
            let end = start
                .checked_add(usize::from(field_count))
                .ok_or_else(|| "record field range overflows".to_owned())?;
            let fields = signature
                .fields
                .get(start..end)
                .ok_or_else(|| "record field range is outside the normalized graph".to_owned())?;
            for field in fields {
                let offset = base_offset
                    .checked_add(field.byte_offset)
                    .ok_or_else(|| "record field offset overflows u16".to_owned())?;
                collect_boundary_scalar_leaves(
                    signature,
                    field.shape,
                    offset,
                    classifier,
                    depth + 1,
                )?;
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::{BoundaryValueClass, BoundaryValueField, BoundaryValueGraph, BoundaryValueShape};
    use crate::{CallingPolicy, SystemVEightbyteClass, ValueClass, ValueShape};

    fn value_graph<'a>(
        shapes: &'a [BoundaryValueShape],
        fields: &'a [BoundaryValueField],
    ) -> BoundaryValueGraph<'a> {
        BoundaryValueGraph { shapes, fields }
    }

    fn shape(class: BoundaryValueClass, byte_size: u16, alignment: u16) -> BoundaryValueShape {
        BoundaryValueShape {
            class,
            byte_size,
            alignment,
        }
    }

    fn four_f32_array() -> [BoundaryValueShape; 2] {
        [
            shape(BoundaryValueClass::Float, 4, 4),
            shape(
                BoundaryValueClass::FixedArray {
                    element: 0,
                    length: 4,
                    element_stride: None,
                },
                16,
                4,
            ),
        ]
    }

    #[test]
    fn darwin_scalar_and_integer_composite_contracts_keep_distinct_identity_in_registers() {
        let plan = |shape| {
            crate::evaluate_ordinary_boundary_entry_plan(
                CallingPolicy::DarwinAapcs64,
                &crate::CallSignature {
                    parameters: vec![shape],
                    result: None,
                },
            )
            .unwrap()
        };
        let scalar = plan(ValueShape::integer(4, 2));
        let record = plan(ValueShape::integer_aggregate(4, 2));
        assert_eq!(
            scalar.plan().call.parameters[0].locations,
            record.plan().call.parameters[0].locations
        );
        assert_ne!(
            scalar.contract_commitment_digest(),
            record.contract_commitment_digest()
        );
    }

    #[test]
    fn darwin_integer_records_keep_composite_stack_slots_between_packed_scalars() {
        let shapes = [
            shape(BoundaryValueClass::Integer, 1, 1),
            shape(BoundaryValueClass::Integer, 2, 2),
            shape(
                BoundaryValueClass::Record {
                    first_field: 0,
                    field_count: 2,
                },
                4,
                2,
            ),
        ];
        let fields = [
            BoundaryValueField {
                shape: 1,
                byte_offset: 0,
            },
            BoundaryValueField {
                shape: 0,
                byte_offset: 2,
            },
        ];
        let graph = value_graph(&shapes, &fields);
        let scalar = graph.classify(0, CallingPolicy::DarwinAapcs64).unwrap();
        let record = graph.classify(2, CallingPolicy::DarwinAapcs64).unwrap();
        assert_eq!(record, ValueShape::integer_aggregate(4, 2));
        assert_eq!(
            graph.classify(2, CallingPolicy::Aapcs64).unwrap(),
            ValueShape::integer(4, 2)
        );
        assert!(
            graph
                .validate_abi_shape(2, ValueShape::integer(4, 2), CallingPolicy::DarwinAapcs64)
                .is_err()
        );
        assert!(
            graph
                .validate_abi_shape(
                    0,
                    ValueShape::integer_aggregate(1, 1),
                    CallingPolicy::DarwinAapcs64
                )
                .is_err()
        );
        let mut parameters = vec![ValueShape::integer(8, 8); 8];
        parameters.extend([scalar, scalar, record, scalar, record]);
        let signature = crate::CallSignature {
            parameters,
            result: Some(record),
        };
        let plan = crate::evaluate_call_plan(CallingPolicy::DarwinAapcs64, &signature).unwrap();
        for (placement, offset) in plan.parameters[8..].iter().zip([0, 1, 8, 16, 24]) {
            assert!(
                matches!(placement.locations.as_slice(), [crate::ValueLocation::Stack {stack_byte_offset, ..}] if *stack_byte_offset == offset)
            );
        }
        assert_eq!(
            plan.result.unwrap().locations,
            [crate::ValueLocation::register(
                crate::MachineRegister::Aarch64X(0),
                0,
                4
            )]
        );
    }

    #[test]
    fn darwin_integer_composites_preserve_register_exhaustion_and_large_result_rules() {
        let record = ValueShape::integer_aggregate(16, 16);
        for count in [1, 6, 7] {
            let mut parameters = vec![ValueShape::integer(8, 8); count];
            parameters.extend([record, ValueShape::integer(1, 1)]);
            let plan = crate::evaluate_call_plan(
                CallingPolicy::DarwinAapcs64,
                &crate::CallSignature {
                    parameters,
                    result: Some(ValueShape::integer_aggregate(24, 8)),
                },
            )
            .unwrap();
            if count < 7 {
                assert_eq!(
                    plan.parameters[count].locations,
                    [
                        crate::ValueLocation::register(
                            crate::MachineRegister::Aarch64X(count as u8),
                            0,
                            8
                        ),
                        crate::ValueLocation::register(
                            crate::MachineRegister::Aarch64X(count as u8 + 1),
                            8,
                            8
                        ),
                    ]
                );
            } else {
                assert_eq!(
                    plan.parameters[count].locations,
                    [
                        crate::ValueLocation::stack(0, 0, 8, 8),
                        crate::ValueLocation::stack(8, 8, 8, 8),
                    ]
                );
                assert_eq!(
                    plan.parameters[count + 1].locations,
                    [crate::ValueLocation::stack(16, 0, 1, 1)]
                );
            }
            assert!(matches!(
                plan.result.unwrap().locations.as_slice(),
                [crate::ValueLocation::Indirect {
                    pointer: crate::IndirectPointerLocation::Register(
                        crate::MachineRegister::Aarch64X(8)
                    ),
                    byte_size: 24,
                    ..
                }]
            ));
        }
    }

    #[test]
    fn darwin_stacked_float_aggregates_keep_natural_packing() {
        let mut parameters = vec![ValueShape::float(4); 8];
        parameters.extend([
            ValueShape::homogeneous_float_aggregate(4, 3),
            ValueShape::float(4),
        ]);
        let signature = crate::CallSignature {
            parameters,
            result: None,
        };
        let plan = crate::evaluate_call_plan(CallingPolicy::DarwinAapcs64, &signature).unwrap();
        assert_eq!(
            plan.parameters[8].locations,
            [crate::ValueLocation::stack(0, 0, 12, 4)]
        );
        assert_eq!(
            plan.parameters[9].locations,
            [crate::ValueLocation::stack(12, 0, 4, 4)]
        );
    }

    #[test]
    fn recursive_array_classification_is_policy_specific() {
        let shapes = four_f32_array();
        let graph = value_graph(&shapes, &[]);
        let hfa = ValueShape::homogeneous_float_aggregate(4, 4);
        for (policy, expected) in [
            (CallingPolicy::Aapcs64, hfa),
            (CallingPolicy::SystemVAMD64, hfa),
            (CallingPolicy::MicrosoftX64, ValueShape::integer(16, 4)),
        ] {
            assert_eq!(graph.classify(1, policy).unwrap(), expected);
            graph
                .validate_abi_shape(1, expected, policy)
                .expect("exact policy class");
        }
    }

    #[test]
    fn large_homogeneous_float_values_follow_each_policys_memory_cutoff() {
        let shapes = [
            shape(BoundaryValueClass::Float, 8, 8),
            shape(
                BoundaryValueClass::FixedArray {
                    element: 0,
                    length: 4,
                    element_stride: None,
                },
                32,
                8,
            ),
        ];
        let graph = value_graph(&shapes, &[]);
        for (policy, expected) in [
            (
                CallingPolicy::Aapcs64,
                ValueShape::homogeneous_float_aggregate(8, 4),
            ),
            (CallingPolicy::SystemVAMD64, ValueShape::integer(32, 8)),
            (CallingPolicy::MicrosoftX64, ValueShape::integer(32, 8)),
        ] {
            let classified = graph.classify(1, policy).unwrap();
            assert_eq!(classified, expected);
            graph.validate_abi_shape(1, classified, policy).unwrap();
            crate::evaluate_ordinary_boundary_entry_plan(
                policy,
                &crate::CallSignature {
                    parameters: vec![classified],
                    result: Some(classified),
                },
            )
            .expect("classification must be a realizable ordinary argument/result shape");
        }
        assert!(
            graph
                .validate_abi_shape(
                    1,
                    ValueShape::homogeneous_float_aggregate(8, 4),
                    CallingPolicy::SystemVAMD64
                )
                .is_err()
        );
    }

    #[test]
    fn authored_policy_cannot_publish_a_preclassified_shape_for_the_wrong_abi() {
        let shapes = four_f32_array();
        let graph = value_graph(&shapes, &[]);
        let error = graph
            .validate_abi_shape(1, ValueShape::integer(16, 4), CallingPolicy::Aapcs64)
            .expect_err("AAPCS64 policy must preserve the HFA classification");
        assert!(
            error.contains("requires HomogeneousFloatAggregate"),
            "{error}"
        );
        assert_eq!(
            graph.validate_abi_shape(1, ValueShape::integer(8, 8), CallingPolicy::Aapcs64),
            Err("ABI shape 8/8 does not preserve semantic size/alignment 16/4".to_owned())
        );
    }

    #[test]
    fn nested_record_classification_preserves_leaf_offsets_and_eightbyte_order() {
        let shapes = [
            shape(BoundaryValueClass::Float, 8, 8),
            shape(BoundaryValueClass::Integer, 8, 8),
            shape(
                BoundaryValueClass::Record {
                    first_field: 0,
                    field_count: 2,
                },
                16,
                8,
            ),
            shape(
                BoundaryValueClass::Record {
                    first_field: 2,
                    field_count: 1,
                },
                16,
                8,
            ),
        ];
        let mut fields = [
            BoundaryValueField {
                shape: 0,
                byte_offset: 0,
            },
            BoundaryValueField {
                shape: 1,
                byte_offset: 8,
            },
            BoundaryValueField {
                shape: 2,
                byte_offset: 0,
            },
        ];
        let graph = value_graph(&shapes, &fields);
        let mixed = ValueShape {
            class: ValueClass::SystemVAggregate {
                first: SystemVEightbyteClass::Sse,
                second: SystemVEightbyteClass::Integer,
            },
            byte_size: 16,
            alignment: 8,
        };
        assert_eq!(
            graph.classify(3, CallingPolicy::SystemVAMD64).unwrap(),
            mixed
        );
        for policy in [CallingPolicy::Aapcs64, CallingPolicy::MicrosoftX64] {
            assert_eq!(
                graph.classify(3, policy).unwrap(),
                ValueShape::integer(16, 8)
            );
        }
        fields[0].byte_offset = 8;
        fields[1].byte_offset = 0;
        let graph = value_graph(&shapes, &fields);
        assert_eq!(
            graph
                .classify(3, CallingPolicy::SystemVAMD64)
                .unwrap()
                .class,
            ValueClass::SystemVAggregate {
                first: SystemVEightbyteClass::Integer,
                second: SystemVEightbyteClass::Sse,
            }
        );
        assert!(
            graph
                .validate_abi_shape(3, mixed, CallingPolicy::SystemVAMD64)
                .is_err()
        );
    }

    #[test]
    fn malformed_shape_links_and_cross_eightbyte_leaves_reject() {
        let mut shapes = [
            shape(BoundaryValueClass::Float, 8, 8),
            shape(
                BoundaryValueClass::Record {
                    first_field: 0,
                    field_count: 1,
                },
                16,
                8,
            ),
        ];
        let fields = [BoundaryValueField {
            shape: 0,
            byte_offset: 4,
        }];
        let graph = value_graph(&shapes, &fields);
        assert_eq!(
            graph.classify(1, CallingPolicy::SystemVAMD64),
            Err("aggregate has a scalar leaf crossing a SysV eightbyte boundary".to_owned())
        );
        assert_eq!(
            graph.classify(2, CallingPolicy::Aapcs64),
            Err("shape root 2 is outside the normalized graph".to_owned())
        );
        let graph = value_graph(&shapes, &[]);
        assert_eq!(
            graph.classify(1, CallingPolicy::Aapcs64),
            Err("record field range is outside the normalized graph".to_owned())
        );
        shapes[1].class = BoundaryValueClass::FixedArray {
            element: 2,
            length: 1,
            element_stride: None,
        };
        let graph = value_graph(&shapes, &[]);
        assert_eq!(
            graph.classify(1, CallingPolicy::Aapcs64),
            Err("array element shape 2 is outside the graph".to_owned())
        );
        shapes[1].class = BoundaryValueClass::FixedArray {
            element: 1,
            length: 1,
            element_stride: None,
        };
        let graph = value_graph(&shapes, &[]);
        assert_eq!(
            graph.classify(1, CallingPolicy::Aapcs64),
            Err("boundary shape nesting exceeds 32 levels".to_owned())
        );
    }

    #[test]
    fn strided_fixed_arrays_classify_accurately_and_poison_hfa() {
        // Positive twin 1: strided `[u32; 2]` with stride = 8 (16B, align 4).
        let strided_u32 = [
            shape(BoundaryValueClass::Integer, 4, 4),
            shape(
                BoundaryValueClass::FixedArray {
                    element: 0,
                    length: 2,
                    element_stride: Some(8),
                },
                16,
                4,
            ),
        ];
        let u32_graph = value_graph(&strided_u32, &[]);
        assert_eq!(
            u32_graph.classify(1, CallingPolicy::MicrosoftX64).unwrap(),
            ValueShape::integer(16, 4)
        );
        assert_eq!(
            u32_graph.classify(1, CallingPolicy::Aapcs64).unwrap(),
            ValueShape::integer(16, 4)
        );
        assert_eq!(
            u32_graph.classify(1, CallingPolicy::DarwinAapcs64).unwrap(),
            ValueShape::integer_aggregate(16, 4)
        );
        assert_eq!(
            u32_graph.classify(1, CallingPolicy::SystemVAMD64).unwrap(),
            ValueShape::integer(16, 4)
        );

        // Positive twin 2: strided `[f32; 2]` with stride = 8 (16B, align 4):
        // leaves at byte 0 and byte 8 -> SysV SSE+SSE aggregate, non-HFA on AAPCS64.
        let strided_f32_pair = [
            shape(BoundaryValueClass::Float, 4, 4),
            shape(
                BoundaryValueClass::FixedArray {
                    element: 0,
                    length: 2,
                    element_stride: Some(8),
                },
                16,
                4,
            ),
        ];
        let f32_pair_graph = value_graph(&strided_f32_pair, &[]);
        assert_eq!(
            f32_pair_graph
                .classify(1, CallingPolicy::MicrosoftX64)
                .unwrap(),
            ValueShape::integer(16, 4)
        );
        assert_eq!(
            f32_pair_graph.classify(1, CallingPolicy::Aapcs64).unwrap(),
            ValueShape::integer(16, 4)
        );
        assert_eq!(
            f32_pair_graph
                .classify(1, CallingPolicy::DarwinAapcs64)
                .unwrap(),
            ValueShape::integer_aggregate(16, 4)
        );
        assert_eq!(
            f32_pair_graph
                .classify(1, CallingPolicy::SystemVAMD64)
                .unwrap(),
            ValueShape {
                class: ValueClass::SystemVAggregate {
                    first: SystemVEightbyteClass::Sse,
                    second: SystemVEightbyteClass::Sse,
                },
                byte_size: 16,
                alignment: 4,
            }
        );

        // Negative twin: strided `[f32; 4]` with stride = 8 (32B, align 4) MUST NOT
        // classify as AAPCS64 HFA.
        let strided_f32_quad = [
            shape(BoundaryValueClass::Float, 4, 4),
            shape(
                BoundaryValueClass::FixedArray {
                    element: 0,
                    length: 4,
                    element_stride: Some(8),
                },
                32,
                4,
            ),
        ];
        let f32_quad_graph = value_graph(&strided_f32_quad, &[]);
        assert_eq!(
            f32_quad_graph.classify(1, CallingPolicy::Aapcs64).unwrap(),
            ValueShape::integer(32, 4)
        );
        assert_eq!(
            f32_quad_graph
                .classify(1, CallingPolicy::DarwinAapcs64)
                .unwrap(),
            ValueShape::integer_aggregate(32, 4)
        );
        assert!(
            f32_quad_graph
                .validate_abi_shape(
                    1,
                    ValueShape::homogeneous_float_aggregate(4, 4),
                    CallingPolicy::Aapcs64
                )
                .is_err()
        );

        // Negative twins: stride < element.byte_size and unaligned stride reject.
        let bad_small = [
            shape(BoundaryValueClass::Integer, 4, 4),
            shape(
                BoundaryValueClass::FixedArray {
                    element: 0,
                    length: 2,
                    element_stride: Some(2),
                },
                4,
                4,
            ),
        ];
        assert!(
            value_graph(&bad_small, &[])
                .classify(1, CallingPolicy::Aapcs64)
                .unwrap_err()
                .contains("smaller than element size")
        );
        let bad_unaligned = [
            shape(BoundaryValueClass::Integer, 4, 4),
            shape(
                BoundaryValueClass::FixedArray {
                    element: 0,
                    length: 2,
                    element_stride: Some(6),
                },
                12,
                4,
            ),
        ];
        assert!(
            value_graph(&bad_unaligned, &[])
                .classify(1, CallingPolicy::Aapcs64)
                .unwrap_err()
                .contains("not a multiple of element alignment")
        );
    }

    #[test]
    fn laid_out_target_sum_graphs_classify_overlapping_cases_and_poison_hfa() {
        // 8B TargetSum: u8 tag at 0, f32 payload at 4 (same eightbyte 0 -> INTEGER on SysV, never HFA).
        let sum_8b_shapes = [
            shape(BoundaryValueClass::Integer, 1, 1),
            shape(BoundaryValueClass::Float, 4, 4),
            shape(
                BoundaryValueClass::Record {
                    first_field: 0,
                    field_count: 2,
                },
                8,
                4,
            ),
        ];
        let sum_8b_fields = [
            BoundaryValueField {
                shape: 0,
                byte_offset: 0,
            },
            BoundaryValueField {
                shape: 1,
                byte_offset: 4,
            },
        ];
        let graph_8b = value_graph(&sum_8b_shapes, &sum_8b_fields);
        assert_eq!(
            graph_8b.classify(2, CallingPolicy::MicrosoftX64).unwrap(),
            ValueShape::integer(8, 4)
        );
        assert_eq!(
            graph_8b.classify(2, CallingPolicy::SystemVAMD64).unwrap(),
            ValueShape::integer(8, 4)
        );
        assert_eq!(
            graph_8b.classify(2, CallingPolicy::Aapcs64).unwrap(),
            ValueShape::integer(8, 4)
        );
        assert_eq!(
            graph_8b.classify(2, CallingPolicy::DarwinAapcs64).unwrap(),
            ValueShape::integer_aggregate(8, 4)
        );

        // 16B TargetSum: u8 tag at 0, f64 payload at 8 -> [INTEGER, SSE] on SysV, never HFA on AAPCS64.
        let sum_16b_float_shapes = [
            shape(BoundaryValueClass::Integer, 1, 1),
            shape(BoundaryValueClass::Float, 8, 8),
            shape(
                BoundaryValueClass::Record {
                    first_field: 0,
                    field_count: 2,
                },
                16,
                8,
            ),
        ];
        let sum_16b_float_fields = [
            BoundaryValueField {
                shape: 0,
                byte_offset: 0,
            },
            BoundaryValueField {
                shape: 1,
                byte_offset: 8,
            },
        ];
        let graph_16b_float = value_graph(&sum_16b_float_shapes, &sum_16b_float_fields);
        assert_eq!(
            graph_16b_float
                .classify(2, CallingPolicy::SystemVAMD64)
                .unwrap(),
            ValueShape {
                class: ValueClass::SystemVAggregate {
                    first: SystemVEightbyteClass::Integer,
                    second: SystemVEightbyteClass::Sse,
                },
                byte_size: 16,
                alignment: 8,
            }
        );
        assert_eq!(
            graph_16b_float.classify(2, CallingPolicy::Aapcs64).unwrap(),
            ValueShape::integer(16, 8)
        );
        assert_eq!(
            graph_16b_float
                .classify(2, CallingPolicy::DarwinAapcs64)
                .unwrap(),
            ValueShape::integer_aggregate(16, 8)
        );
        assert_eq!(
            graph_16b_float
                .classify(2, CallingPolicy::MicrosoftX64)
                .unwrap(),
            ValueShape::integer(16, 8)
        );

        // 16B TargetSum with overlapping Case A (f64 at 8) and Case B (u64 at 8):
        // INTEGER dominates SSE in eightbyte 1 on SysV AMD64.
        let sum_16b_mixed_shapes = [
            shape(BoundaryValueClass::Integer, 1, 1),
            shape(BoundaryValueClass::Float, 8, 8),
            shape(BoundaryValueClass::Integer, 8, 8),
            shape(
                BoundaryValueClass::Record {
                    first_field: 0,
                    field_count: 3,
                },
                16,
                8,
            ),
        ];
        let sum_16b_mixed_fields = [
            BoundaryValueField {
                shape: 0,
                byte_offset: 0,
            },
            BoundaryValueField {
                shape: 1,
                byte_offset: 8,
            },
            BoundaryValueField {
                shape: 2,
                byte_offset: 8,
            },
        ];
        let graph_16b_mixed = value_graph(&sum_16b_mixed_shapes, &sum_16b_mixed_fields);
        assert_eq!(
            graph_16b_mixed
                .classify(3, CallingPolicy::SystemVAMD64)
                .unwrap(),
            ValueShape::integer(16, 8)
        );
        assert!(
            graph_16b_mixed
                .validate_abi_shape(
                    3,
                    ValueShape {
                        class: ValueClass::SystemVAggregate {
                            first: SystemVEightbyteClass::Integer,
                            second: SystemVEightbyteClass::Sse,
                        },
                        byte_size: 16,
                        alignment: 8,
                    },
                    CallingPolicy::SystemVAMD64,
                )
                .is_err()
        );

        // 24B TargetSum (> 16B): indirect on AAPCS64/Win64, MEMORY (Integer) on SysV.
        let sum_24b_shapes = [
            shape(BoundaryValueClass::Integer, 1, 1),
            shape(BoundaryValueClass::Float, 8, 8),
            shape(
                BoundaryValueClass::Record {
                    first_field: 0,
                    field_count: 3,
                },
                24,
                8,
            ),
        ];
        let sum_24b_fields = [
            BoundaryValueField {
                shape: 0,
                byte_offset: 0,
            },
            BoundaryValueField {
                shape: 1,
                byte_offset: 8,
            },
            BoundaryValueField {
                shape: 1,
                byte_offset: 16,
            },
        ];
        let graph_24b = value_graph(&sum_24b_shapes, &sum_24b_fields);
        assert_eq!(
            graph_24b.classify(2, CallingPolicy::SystemVAMD64).unwrap(),
            ValueShape::integer(24, 8)
        );
        assert_eq!(
            graph_24b.classify(2, CallingPolicy::Aapcs64).unwrap(),
            ValueShape::integer(24, 8)
        );
        assert_eq!(
            graph_24b.classify(2, CallingPolicy::DarwinAapcs64).unwrap(),
            ValueShape::integer_aggregate(24, 8)
        );
        assert_eq!(
            graph_24b.classify(2, CallingPolicy::MicrosoftX64).unwrap(),
            ValueShape::integer(24, 8)
        );
    }
}
