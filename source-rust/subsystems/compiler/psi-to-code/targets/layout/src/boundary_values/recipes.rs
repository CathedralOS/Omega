//! Scratch tables used only while native layout prepares a boundary signature.

use arena::{Arena, Handle, HandleSpan};
use std::sync::Arc;

#[derive(Default)]
pub struct BoundaryValueRecipes {
    pub(super) values: Arena<BoundaryValueRecipe>,
    pub(super) fields: Arena<BoundaryFieldRecipe>,
}

#[derive(Default)]
pub enum BoundaryValueRecipe {
    #[default]
    Absent,
    Integer {
        byte_size: u16,
    },
    Float {
        byte_size: u16,
    },
    Reference {
        descriptor: bool, // `true` for fat pointer+length descriptors (slices/views), `false` for thin pointers.
    },
    FixedArray {
        element: Handle<Self>,
        length: u64,
        element_stride: Option<u64>,
    },
    Record {
        name: Arc<str>,
        fields: HandleSpan<BoundaryFieldRecipe>,
        storage: Option<BoundaryRecordStorage>,
    },
    TargetSum {
        name: Arc<str>,
        tag_byte_offset: u64,
        tag_byte_size: u64,
        fields: HandleSpan<BoundaryFieldRecipe>,
        storage: BoundaryRecordStorage,
    },
    Opaque {
        name: Arc<str>,
        carrier_name: Arc<str>,
        selection_ordinal: usize,
        carrier: Handle<Self>,
    },
}

#[derive(Default)]
pub struct BoundaryFieldRecipe {
    pub value: Handle<BoundaryValueRecipe>,
    pub byte_offset: Option<u64>, // `None` packs with natural alignment; `Some` pins an authored storage offset.
}

pub struct BoundaryRecordStorage {
    pub byte_size: u64,
    pub byte_alignment: u64,
}
