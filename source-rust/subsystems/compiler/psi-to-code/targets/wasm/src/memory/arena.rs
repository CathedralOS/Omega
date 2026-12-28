// Support module in `wasm::memory` that interns immutable static data, partitions
// linear memory into null guard / static data / shadow stack / heap, and builds
// the corresponding Wasm memory limits, globals, and data segments.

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
    static_bytes: Vec<u8>, // Backing buffer placed at `NULL_GUARD_END` in linear memory.
    // Sorted by `(byte_len, static_bytes[offset..offset + byte_len])` so interning
    // deduplicates zero-copy against `static_bytes` with no secondary `Vec<u8>` copies.
    interned_blobs: Vec<(u32, u32)>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct MemoryLayout {
    pub is_memory64: bool,
    pub is_shared: bool,
    pub data_start: u64,        // Always `NULL_GUARD_END` (`0x0400`).
    pub data_end: u64,          // Exclusive end of interned static bytes.
    pub stack_limit: u64, // Lowest valid shadow-stack address (16-byte aligned; past shared init flag if shared).
    pub stack_base: u64, // Initial `$__stack_pointer` (`stack_limit + WASM_SHADOW_STACK_RESERVE_BYTES`).
    pub heap_base: u64,  // Initial `$__heap_cursor` (`align_up(stack_base, 64 KiB)`).
    pub initial_pages: u64, // Minimum pages in the Wasm memory section; always includes >= 1 heap page.
    pub max_pages: Option<u64>, // Required by Wasm threads when `is_shared` is true (defaults to >= 256).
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
        let static_bytes = &self.static_bytes;
        let lookup = if align <= 16 {
            Some(self.interned_blobs.binary_search_by(|&(offset, byte_len)| {
                let start = offset as usize;
                let len = byte_len as usize;
                len.cmp(&bytes.len())
                    .then_with(|| static_bytes[start..start + len].cmp(bytes))
            }))
        } else {
            None
        };
        if let Some(Ok(blob_index)) = lookup {
            let address = NULL_GUARD_END + u64::from(self.interned_blobs[blob_index].0);
            if address.is_multiple_of(align) {
                return address;
            }
        }
        let current = NULL_GUARD_END + self.static_bytes.len() as u64;
        let aligned = align_up(current, align);
        let pad = (aligned - current) as usize;
        if pad > 0 {
            self.static_bytes.resize(self.static_bytes.len() + pad, 0);
        }
        let blob_offset = self.static_bytes.len();
        self.static_bytes.extend_from_slice(bytes);
        if let Some(Err(insert_at)) = lookup
            && let (Ok(offset_u32), Ok(len_u32)) =
                (u32::try_from(blob_offset), u32::try_from(bytes.len()))
        {
            self.interned_blobs.insert(insert_at, (offset_u32, len_u32));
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
            .map(|maximum| maximum.max(initial_pages))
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
        let address_type = self.addr_val_type();
        let make_addr_const = |address: u64| {
            if self.is_memory64 {
                ConstExpr::i64(address as i64)
            } else {
                ConstExpr::i32(address as i32)
            }
        };
        let mut globals = vec![
            Global {
                ty: GlobalType {
                    val_type: address_type,
                    mutable: true,
                },
                init: make_addr_const(layout.stack_base),
            },
            Global {
                ty: GlobalType {
                    val_type: address_type,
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

    #[cfg(test)]
    pub fn static_data_len(&self) -> usize {
        self.static_bytes.len()
    }
}

pub const fn align_up(value: u64, align: u64) -> u64 {
    if align <= 1 {
        return value;
    }
    let remainder = value % align;
    if remainder == 0 {
        value
    } else {
        value + (align - remainder)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn intern_static_deduplicates_zero_copy_and_respects_alignment() {
        let mut arena = MemoryArena::new(false, false, None);
        let address_alpha = arena.intern_static(b"hello", 1);
        assert_eq!(address_alpha, NULL_GUARD_END);
        assert_eq!(arena.static_data_len(), 5);

        // Identical slice with compatible alignment reuses existing address without growing static_bytes.
        let address_alpha_dup = arena.intern_static(b"hello", 4);
        assert_eq!(address_alpha_dup, address_alpha);
        assert_eq!(arena.static_data_len(), 5);

        // Distinct 1-byte slice at unaligned offset 1029.
        let address_odd = arena.intern_static(b"x", 1);
        assert_eq!(address_odd, NULL_GUARD_END + 5);
        assert_eq!(arena.static_data_len(), 6);

        // Same bytes requiring stricter alignment (8) cannot reuse offset 1029; allocates at 1032.
        let address_odd_aligned = arena.intern_static(b"x", 8);
        assert_eq!(address_odd_aligned, NULL_GUARD_END + 8);
        assert_eq!(arena.static_data_len(), 9);
    }
}
