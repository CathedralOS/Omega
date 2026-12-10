//! Linear memory arena, null guard, static data allocation, shadow stack, and heap cursor.
//!
//! Memory map (`wasm32` / `wasm64`, per SPEC.md Â§6.2):
//! - `0x0000..0x0400` : null guard region (unmapped/zero-init trap guard)
//! - `0x0400..__data_end` : aligned static constants and byte literals
//! - `__stack_limit..__stack_base` : 16-byte aligned 1 MiB downward-growing shadow stack
//!   (`global 0 $__stack_pointer` initialized to `__stack_base`)
//! - `__heap_base..` : `align_up(__stack_base, 65536)` initial heap cursor
//!   (`global 1 $__heap_cursor` initialized to `__heap_base`)

use crate::wasm::codec::{ConstExpr, DataSegment, Global, GlobalType, Limits, MemoryType, ValType};
use target::WASM_SHADOW_STACK_RESERVE_BYTES;

pub const NULL_GUARD_END: u64 = 0x0400;
pub const WASM_PAGE_BYTES: u64 = 65_536;
pub const SHADOW_STACK_ALIGN: u64 = 16;

/// Reserved global indices within the emitted Wasm module.
pub const GLOBAL_STACK_POINTER: u32 = 0;
pub const GLOBAL_HEAP_CURSOR: u32 = 1;
/// Reserved global index for M3 shared-memory once-only passive data initialization.
pub const GLOBAL_INIT_ONCE: u32 = 2;

#[derive(Debug, Clone)]
pub struct MemoryArena {
    pub is_memory64: bool,
    pub is_shared: bool,
    pub max_pages: Option<u64>,
    static_bytes: Vec<u8>,
    interned_blobs: Vec<(Vec<u8>, u64)>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct MemoryLayout {
    pub is_memory64: bool,
    pub is_shared: bool,
    pub data_start: u64,
    pub data_end: u64,
    pub stack_limit: u64,
    pub stack_base: u64,
    pub heap_base: u64,
    pub initial_pages: u64,
    pub max_pages: Option<u64>,
}

impl MemoryArena {
    pub fn new(is_memory64: bool, is_shared: bool, max_pages: Option<u64>) -> Self {
        Self {
            is_memory64,
            is_shared,
            max_pages,
            static_bytes: Vec::new(),
            interned_blobs: Vec::new(),
        }
    }

    pub fn addr_val_type(&self) -> ValType {
        if self.is_memory64 {
            ValType::I64
        } else {
            ValType::I32
        }
    }

    /// Allocates or deduplicates immutable static bytes starting at `0x0400`.
    pub fn intern_static(&mut self, bytes: &[u8], align: u64) -> u64 {
        let align = align.max(1);
        let lookup = if align <= 16 {
            Some(
                self.interned_blobs
                    .binary_search_by(|(existing, _)| existing.as_slice().cmp(bytes)),
            )
        } else {
            None
        };
        if let Some(Ok(idx)) = lookup {
            let addr = self.interned_blobs[idx].1;
            if addr.is_multiple_of(align) {
                return addr;
            }
        }
        let cur = NULL_GUARD_END + self.static_bytes.len() as u64;
        let aligned = align_up(cur, align);
        let pad = (aligned - cur) as usize;
        if pad > 0 {
            self.static_bytes.resize(self.static_bytes.len() + pad, 0);
        }
        self.static_bytes.extend_from_slice(bytes);
        if let Some(Err(insert_at)) = lookup {
            self.interned_blobs
                .insert(insert_at, (bytes.to_vec(), aligned));
        }
        aligned
    }

    /// Computes final linear-memory region boundaries.
    pub fn finalize_layout(&self) -> MemoryLayout {
        let data_start = NULL_GUARD_END;
        let data_end = NULL_GUARD_END + self.static_bytes.len() as u64;
        let flag_reserve_end = if self.is_shared {
            align_up(data_end, 4) + 4
        } else {
            data_end
        };
        let stack_limit = align_up(flag_reserve_end, SHADOW_STACK_ALIGN);
        let stack_base = stack_limit + WASM_SHADOW_STACK_RESERVE_BYTES;
        let heap_base = align_up(stack_base, WASM_PAGE_BYTES);
        // Reserve at least 1 initial writable heap page past __heap_base.
        let initial_pages = (heap_base / WASM_PAGE_BYTES) + 1;
        let max_pages = self
            .max_pages
            .map(|m| m.max(initial_pages))
            .or_else(|| self.is_shared.then_some(initial_pages.max(256)));
        MemoryLayout {
            is_memory64: self.is_memory64,
            is_shared: self.is_shared,
            data_start,
            data_end,
            stack_limit,
            stack_base,
            heap_base,
            initial_pages,
            max_pages,
        }
    }

    pub fn memory_type(&self, layout: &MemoryLayout) -> MemoryType {
        MemoryType {
            limits: Limits {
                min: layout.initial_pages,
                max: layout.max_pages,
                is_memory64: layout.is_memory64,
                is_shared: layout.is_shared,
            },
        }
    }

    pub fn globals(&self, layout: &MemoryLayout) -> Vec<Global> {
        let addr_ty = self.addr_val_type();
        let make_addr_const = |v: u64| {
            if self.is_memory64 {
                ConstExpr::i64(v as i64)
            } else {
                ConstExpr::i32(v as i32)
            }
        };
        let mut globals = vec![
            Global {
                ty: GlobalType {
                    val_type: addr_ty,
                    mutable: true,
                },
                init: make_addr_const(layout.stack_base),
            },
            Global {
                ty: GlobalType {
                    val_type: addr_ty,
                    mutable: true,
                },
                init: make_addr_const(layout.heap_base),
            },
        ];
        if self.is_shared {
            globals.push(Global {
                ty: GlobalType {
                    val_type: ValType::I32,
                    mutable: true,
                },
                init: ConstExpr::i32(0),
            });
        }
        globals
    }

    pub fn shared_init_flag_addr(&self, layout: &MemoryLayout) -> u64 {
        let end = layout.data_end;
        let aligned = (end + 3) & !3;
        aligned.max(NULL_GUARD_END)
    }

    pub fn passive_segment_targets(&self) -> Vec<(u64, u32)> {
        if self.static_bytes.is_empty() {
            Vec::new()
        } else {
            vec![(NULL_GUARD_END, self.static_bytes.len() as u32)]
        }
    }

    pub fn data_segments(&self) -> Vec<DataSegment> {
        if self.static_bytes.is_empty() {
            return Vec::new();
        }
        if self.is_shared {
            vec![DataSegment::Passive {
                bytes: self.static_bytes.clone(),
            }]
        } else {
            let offset = if self.is_memory64 {
                ConstExpr::i64(NULL_GUARD_END as i64)
            } else {
                ConstExpr::i32(NULL_GUARD_END as i32)
            };
            vec![DataSegment::Active {
                mem_idx: 0,
                offset,
                bytes: self.static_bytes.clone(),
            }]
        }
    }

    pub fn static_data_len(&self) -> usize {
        self.static_bytes.len()
    }
}

pub const fn align_up(value: u64, align: u64) -> u64 {
    if align <= 1 {
        return value;
    }
    let rem = value % align;
    if rem == 0 {
        value
    } else {
        value + (align - rem)
    }
}
