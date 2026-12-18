// Encodes and replays Mach-O `LC_DYLD_EXPORTS_TRIE` byte streams with
// fixed-point ULEB128 child offsets and full-coverage structural validation.

use crate::dyld_linking::{uleb128_len, write_uleb128};
use diagnostics::Diagnostic;

const NO_EDGE: u32 = u32::MAX;

#[derive(Clone, Copy)]
struct Node {
    address: Option<u64>, // Exported image-relative offset if this node terminates a symbol.
    first_edge: u32,      // Head index into `raw_edges`, or `NO_EDGE`.
    child_count: u16,     // Number of outgoing single-byte edges (capped at `u8::MAX`).
    fixed_len: u8,        // Serialized byte length of terminal payload + child count byte.
    edge_start: u32,      // Starting index of this node's sorted edges in `sorted_edges`.
}

impl Node {
    fn empty() -> Self {
        Self {
            address: None,
            first_edge: NO_EDGE,
            child_count: 0,
            fixed_len: 2,
            edge_start: 0,
        }
    }
}

#[derive(Clone, Copy)]
struct RawEdge {
    byte: u8,
    child: u32,
    next_edge: u32,
}

#[derive(Clone, Copy)]
struct ValidateFrame {
    offset: usize,
    edge_start: usize,
    edge_end: usize,
    parent_prefix_len: usize,
}

fn invalid(reason: &str) -> Diagnostic {
    Diagnostic::error(format!("Mach-O component export trie: {reason}"))
        .with_refusal_kind(diagnostics::NativeRefusalKind::MachoImageEmissionFailed)
}

pub(super) fn encode(exports: &[(&[u8], u64)]) -> Result<Vec<u8>, Diagnostic> {
    let mut nodes = Vec::with_capacity(exports.len().saturating_add(1));
    let mut raw_edges: Vec<RawEdge> = Vec::with_capacity(exports.len());
    nodes.push(Node::empty());
    for &(name, address) in exports {
        if name.is_empty() || name.contains(&0) {
            return Err(invalid(
                "export name is absent or outside the supported byte extent",
            ));
        }
        let mut node_index = 0usize;
        for &byte in name {
            let mut edge_cursor = nodes[node_index].first_edge;
            let mut found_child = None;
            while edge_cursor != NO_EDGE {
                let edge = raw_edges[edge_cursor as usize];
                if edge.byte == byte {
                    found_child = Some(edge.child as usize);
                    break;
                }
                edge_cursor = edge.next_edge;
            }
            let next = if let Some(child_index) = found_child {
                child_index
            } else {
                let child_index = nodes.len();
                let child_u32 = u32::try_from(child_index)
                    .map_err(|_| invalid("export trie node count overflows"))?;
                let edge_index = u32::try_from(raw_edges.len())
                    .map_err(|_| invalid("export trie edge count overflows"))?;
                nodes.push(Node::empty());
                let previous_first = nodes[node_index].first_edge;
                raw_edges.push(RawEdge {
                    byte,
                    child: child_u32,
                    next_edge: previous_first,
                });
                nodes[node_index].first_edge = edge_index;
                nodes[node_index].child_count = nodes[node_index]
                    .child_count
                    .checked_add(1)
                    .ok_or_else(|| invalid("node child count overflows"))?;
                child_index
            };
            node_index = next;
        }
        if nodes[node_index].address.replace(address).is_some() {
            return Err(invalid("duplicate exported name"));
        }
        let terminal_len = 1 + uleb128_len(address);
        nodes[node_index].fixed_len = (uleb128_len(terminal_len as u64) + terminal_len + 1) as u8;
    }

    let mut sorted_edges: Vec<(u8, u32)> = Vec::with_capacity(raw_edges.len());
    for node in &mut nodes {
        if usize::from(node.child_count) > usize::from(u8::MAX) {
            return Err(invalid("node child count overflows"));
        }
        let start = sorted_edges.len();
        node.edge_start = start as u32;
        let mut edge_cursor = node.first_edge;
        while edge_cursor != NO_EDGE {
            let edge = raw_edges[edge_cursor as usize];
            sorted_edges.push((edge.byte, edge.child));
            edge_cursor = edge.next_edge;
        }
        let end = sorted_edges.len();
        if !sorted_edges[start..end].is_sorted_by_key(|(byte, _)| *byte) {
            sorted_edges[start..end].sort_unstable_by_key(|(byte, _)| *byte);
        }
    }

    // Child offsets are ULEB128-encoded inside parent nodes, so growing a child
    // offset can widen its parent's encoding and shift later nodes. Offsets
    // only increase monotonically, so iterating reaches the exact fixed point
    // in at most a few passes (bounded by `nodes.len() * 10 + 1`).
    let mut offsets = vec![0usize; nodes.len()];
    let mut next = vec![0usize; nodes.len()];
    let mut total_bytes = 0usize;
    let mut converged = false;
    for _ in 0..nodes.len().saturating_mul(10).saturating_add(1) {
        let mut cursor = 0usize;
        for (slot, node) in next.iter_mut().zip(&nodes) {
            *slot = cursor;
            cursor += usize::from(node.fixed_len);
            let start = node.edge_start as usize;
            let end = start + usize::from(node.child_count);
            for &(_, child) in &sorted_edges[start..end] {
                cursor += 2 + uleb128_len(offsets[child as usize] as u64);
            }
        }
        if next == offsets {
            total_bytes = cursor;
            converged = true;
            break;
        }
        std::mem::swap(&mut offsets, &mut next);
    }
    if !converged {
        return Err(invalid(
            "child-offset layout did not reach its finite fixed point",
        ));
    }

    let mut bytes = Vec::with_capacity(total_bytes);
    for node in &nodes {
        if let Some(address) = node.address {
            let terminal_len = 1 + uleb128_len(address);
            write_uleb128(&mut bytes, terminal_len as u64);
            write_uleb128(&mut bytes, 0); // Regular symbol, no reexport/resolver flags.
            write_uleb128(&mut bytes, address);
        } else {
            bytes.push(0);
        }
        bytes.push(node.child_count as u8);
        let start = node.edge_start as usize;
        let end = start + usize::from(node.child_count);
        for &(edge, child) in &sorted_edges[start..end] {
            bytes.push(edge);
            bytes.push(0);
            write_uleb128(&mut bytes, offsets[child as usize] as u64);
        }
    }
    debug_assert_eq!(bytes.len(), total_bytes);
    Ok(bytes)
}

fn unsigned(bytes: &[u8], cursor: &mut usize) -> Result<u64, Diagnostic> {
    let mut value = 0u64;
    for shift in (0..70).step_by(7) {
        let byte = *bytes
            .get(*cursor)
            .ok_or_else(|| invalid("truncated ULEB"))?;
        *cursor += 1;
        if shift == 63 && byte & 0x7e != 0 {
            return Err(invalid("ULEB overflow"));
        }
        value |= u64::from(byte & 0x7f) << shift;
        if byte & 0x80 == 0 {
            if shift != 0 && byte == 0 {
                return Err(invalid("noncanonical ULEB"));
            }
            return Ok(value);
        }
    }
    Err(invalid("ULEB overflow"))
}

pub(super) fn validate(bytes: &[u8], expected: &[(&[u8], u64)]) -> Result<(), Diagnostic> {
    if bytes.is_empty() {
        return Err(invalid("missing root node"));
    }
    let mut visited_inline = [0u64; 4];
    let mut visited_words = if bytes.len() > 256 {
        vec![0u64; bytes.len().div_ceil(u64::BITS as usize)]
    } else {
        Vec::new()
    };
    let mut pending = vec![ValidateFrame {
        offset: 0,
        edge_start: 0,
        edge_end: 0,
        parent_prefix_len: 0,
    }];
    let mut prefix: Vec<u8> = Vec::with_capacity(64);
    let mut extents = Vec::with_capacity(expected.len().saturating_mul(2).max(1));
    let mut actual = Vec::with_capacity(expected.len());
    while let Some(frame) = pending.pop() {
        let offset = frame.offset;
        if offset >= bytes.len() {
            return Err(invalid("child lies outside trie"));
        }
        let word = if visited_words.is_empty() {
            &mut visited_inline[offset >> 6]
        } else {
            &mut visited_words[offset >> 6]
        };
        let bit = 1u64 << (offset & 63);
        if *word & bit != 0 {
            return Err(invalid("cycle or multiply-owned node"));
        }
        *word |= bit;
        prefix.truncate(frame.parent_prefix_len);
        prefix.extend_from_slice(&bytes[frame.edge_start..frame.edge_end]);
        let current_prefix_len = prefix.len();
        let mut cursor = offset;
        let terminal_size = usize::try_from(unsigned(bytes, &mut cursor)?)
            .map_err(|_| invalid("terminal extent overflows"))?;
        let terminal_end = cursor
            .checked_add(terminal_size)
            .filter(|end| *end <= bytes.len())
            .ok_or_else(|| invalid("terminal lies outside trie"))?;
        if terminal_size != 0 {
            let terminal = &bytes[..terminal_end];
            if prefix.is_empty() || unsigned(terminal, &mut cursor)? != 0 {
                return Err(invalid("nonregular or empty export"));
            }
            let address = unsigned(terminal, &mut cursor)?;
            if cursor != terminal_end {
                return Err(invalid("extra terminal payload"));
            }
            actual.push((prefix.clone(), address));
        }
        cursor = terminal_end;
        let count = *bytes
            .get(cursor)
            .ok_or_else(|| invalid("missing child count"))?;
        cursor += 1;
        let mut first_bytes = [0u64; 4];
        for _ in 0..count {
            let start = cursor;
            while *bytes
                .get(cursor)
                .ok_or_else(|| invalid("unterminated edge"))?
                != 0
            {
                cursor += 1;
            }
            if start == cursor {
                return Err(invalid("absent or ambiguous edge"));
            }
            let first = usize::from(bytes[start]);
            let first_bit = 1u64 << (first & 63);
            if first_bytes[first >> 6] & first_bit != 0 {
                return Err(invalid("absent or ambiguous edge"));
            }
            first_bytes[first >> 6] |= first_bit;
            let edge_end = cursor;
            if current_prefix_len + (edge_end - start) > bytes.len() {
                return Err(invalid("expanded name exceeds its byte extent"));
            }
            cursor += 1;
            let child = usize::try_from(unsigned(bytes, &mut cursor)?)
                .map_err(|_| invalid("child offset overflows"))?;
            pending.push(ValidateFrame {
                offset: child,
                edge_start: start,
                edge_end,
                parent_prefix_len: current_prefix_len,
            });
        }
        extents.push((offset, cursor));
    }
    // Every node's serialized `[offset, cursor)` range must partition `0..bytes.len()`
    // with no overlaps, gaps, or unreachable trailing bytes.
    if !extents.is_sorted() {
        extents.sort_unstable();
    }
    let mut end = 0;
    for (start, next) in extents {
        if start != end {
            return Err(invalid("overlapping, unreachable or gapped node bytes"));
        }
        end = next;
    }
    if end != bytes.len() {
        return Err(invalid("unreachable trailing bytes"));
    }
    if !actual.is_sorted() {
        actual.sort_unstable();
    }
    let expected_owned: Vec<(&[u8], u64)>;
    let expected_sorted: &[(&[u8], u64)] = if expected.is_sorted() {
        expected
    } else {
        let mut copy = expected.to_vec();
        copy.sort_unstable();
        expected_owned = copy;
        &expected_owned
    };
    let matches = actual.len() == expected_sorted.len()
        && actual.iter().zip(expected_sorted).all(
            |((act_name, act_addr), &(exp_name, exp_addr))| {
                act_name.as_slice() == exp_name && *act_addr == exp_addr
            },
        );
    if !matches {
        return Err(invalid(
            "names or offsets differ from original selected exports",
        ));
    }
    Ok(())
}
