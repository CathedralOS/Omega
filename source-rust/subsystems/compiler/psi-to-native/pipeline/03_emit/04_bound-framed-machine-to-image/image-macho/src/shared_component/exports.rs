use crate::dyld_linking::write_uleb128;
use diagnostics::Diagnostic;

#[derive(Default)]
struct Node {
    address: Option<u64>,
    children: Vec<(u8, usize)>,
}

fn invalid(reason: &str) -> Diagnostic {
    Diagnostic::error(format!("Mach-O component export trie: {reason}"))
        .with_refusal_kind(diagnostics::NativeRefusalKind::MachoImageEmissionFailed)
}

fn uleb128_len(value: u64) -> usize {
    ((64 - value.leading_zeros()).max(1) as usize).div_ceil(7)
}

pub(super) fn encode(exports: &[(&[u8], u64)]) -> Result<Vec<u8>, Diagnostic> {
    let mut nodes = Vec::with_capacity(exports.len().saturating_add(1));
    nodes.push(Node::default());
    for &(name, address) in exports {
        if name.is_empty() || name.contains(&0) {
            return Err(invalid(
                "export name is absent or outside the supported byte extent",
            ));
        }
        let mut node = 0;
        for &byte in name {
            let next = if let Some((_, index)) =
                nodes[node].children.iter().find(|(edge, _)| *edge == byte)
            {
                *index
            } else {
                let index = nodes.len();
                nodes.push(Node::default());
                nodes[node].children.push((byte, index));
                index
            };
            node = next;
        }
        if nodes[node].address.replace(address).is_some() {
            return Err(invalid("duplicate exported name"));
        }
    }
    for node in &mut nodes {
        if node.children.len() > usize::from(u8::MAX) {
            return Err(invalid("node child count overflows"));
        }
        if !node.children.is_sorted_by_key(|(byte, _)| *byte) {
            node.children.sort_unstable_by_key(|(byte, _)| *byte);
        }
    }

    let mut offsets = vec![0usize; nodes.len()];
    let mut next = vec![0usize; nodes.len()];
    let mut total_bytes = 0usize;
    let mut converged = false;
    for _ in 0..nodes.len().saturating_mul(10).saturating_add(1) {
        let mut cursor = 0usize;
        for (slot, node) in next.iter_mut().zip(&nodes) {
            *slot = cursor;
            let terminal_len = node.address.map_or(0, |addr| 1 + uleb128_len(addr));
            cursor += uleb128_len(terminal_len as u64) + terminal_len + 1;
            for &(_, child) in &node.children {
                cursor += 2 + uleb128_len(offsets[child] as u64);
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
        bytes.push(node.children.len() as u8);
        for &(edge, child) in &node.children {
            bytes.push(edge);
            bytes.push(0);
            write_uleb128(&mut bytes, offsets[child] as u64);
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
    let mut pending = vec![(0usize, Vec::<u8>::new())];
    let mut extents = Vec::new();
    let mut actual = Vec::with_capacity(expected.len());
    while let Some((offset, prefix)) = pending.pop() {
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
            let mut name = Vec::with_capacity(prefix.len() + (cursor - start));
            name.extend_from_slice(&prefix);
            name.extend_from_slice(&bytes[start..cursor]);
            if name.len() > bytes.len() {
                return Err(invalid("expanded name exceeds its byte extent"));
            }
            cursor += 1;
            let child = usize::try_from(unsigned(bytes, &mut cursor)?)
                .map_err(|_| invalid("child offset overflows"))?;
            pending.push((child, name));
        }
        extents.push((offset, cursor));
    }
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
    let mut expected_sorted: Vec<(&[u8], u64)> = expected.to_vec();
    if !expected_sorted.is_sorted() {
        expected_sorted.sort_unstable();
    }
    let matches = actual.len() == expected_sorted.len()
        && actual.iter().zip(&expected_sorted).all(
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
