// Public pattern macros grouping structural type shapes and byte-sequence view carriers across crates.

#[macro_export]
macro_rules! record_or_mixed_shape_pattern {
    ($fields:ident) => {
        $crate::StructuralTypeShape::Record {
            fields: $fields,
            ..
        } | $crate::StructuralTypeShape::Mixed {
            fields: $fields,
            ..
        } | $crate::StructuralTypeShape::TargetSum {
            fields: $fields,
            ..
        }
    };
}

#[macro_export]
macro_rules! record_or_fixed_array_shape_pattern {
    () => {
        $crate::StructuralTypeShape::Record { .. } | $crate::StructuralTypeShape::FixedArray { .. }
    };
}

#[macro_export]
macro_rules! byte_sequence_view_carrier_pattern {
    () => {
        $crate::ByteSequenceCarrier::BorrowedView { .. }
            | $crate::ByteSequenceCarrier::BoundedView { .. }
    };
}

#[macro_export]
macro_rules! sum_or_mixed_shape_pattern {
    () => {
        $crate::StructuralTypeShape::Sum { .. }
            | $crate::StructuralTypeShape::Mixed { .. }
            | $crate::StructuralTypeShape::TargetSum { .. }
    };
    ($cases:ident) => {
        $crate::StructuralTypeShape::Sum { cases: $cases }
            | $crate::StructuralTypeShape::Mixed { cases: $cases, .. }
            | $crate::StructuralTypeShape::TargetSum { cases: $cases, .. }
    };
}
