//! Promote fields of a small, exclusively borrowed record in an ordinary
//! leaf procedure. Only accept a single memory base, fixed whole-word
//! transfers, no pointer escape, and no implicit side effects. The borrow
//! contract supplies the initialized extent and exclusive write access.
use crate::post_alloc_opt::aarch64::decode::{
    PairRegClass, SingleRegClass, encode_ldp_stp, match_signed_offset_pair_op, match_single_mem_op,
    read_u32_le,
};
use crate::post_alloc_opt::spill_reload::SuccessorGraph;
use crate::post_alloc_opt::{ForeignSiteSet, has_instruction_boundary};
use calling_conventions::{
    IndirectPointerLocation, MachineRegister::Aarch64X, ValueClass, ValueLocation,
};
use machine_code::{
    FunctionFragment, FunctionFragmentBranchEvidence as Branch,
    FunctionFragmentControlProvenance as Control,
};
use selected_instructions::SelectedProgramContracts;

const MOV: u32 = 0xaa00_03e0;
fn mov(dst: u32, src: u32) -> u32 {
    MOV | (src << 16) | dst
}
fn transfers(load: bool, base: u32, fields: &[u32]) -> Option<Vec<u8>> {
    let mut bytes = Vec::new();
    for (i, chunk) in fields.chunks(2).enumerate() {
        let w = match *chunk {
            [a, b] => encode_ldp_stp(load, PairRegClass::X, a, b, base, 16 * i as i64)?,
            [a] => 0xf900_0000 | (u32::from(load) << 22) | ((i as u32) << 11) | (base << 5) | a,
            _ => return None,
        };
        bytes.extend_from_slice(&w.to_le_bytes())
    }
    Some(bytes)
}

pub(in crate::post_alloc_opt) fn promote(
    f: &mut FunctionFragment,
    edges: &SuccessorGraph,
    c: &SelectedProgramContracts,
    controls: &mut crate::pgo_layout::ResolvedControls<'_>,
    writable_gprs: u32,
) -> Option<()> {
    let abi = c.function_abi(f.machine)?;
    let [param] = abi.structural_parameters.as_slice() else {
        return None;
    };
    if param.access != terminal_psi::StructuralAccess::MutableBorrow
        || !param.projected_qualifications.is_empty()
        || param.shape.class != ValueClass::BorrowedReference
        || param.shape != param.placement.shape
        || param.shape.alignment < 8
        || !abi.call_plan.policy.is_aapcs64()
        || abi.call_plan.result.is_some()
        || abi.assembly_return.is_some()
        || abi.assembly_hardware_entry.is_some()
        || !abi.assembly_register_versions.is_empty()
        || f.blocks.len() > 64
        || f.byte_count > 4096
    {
        return None;
    }
    let &[
        ValueLocation::Indirect {
            pointer: IndirectPointerLocation::Register(Aarch64X(n @ 0..=7)),
            copy_stack_byte_offset: None,
            byte_size,
            alignment,
        },
    ] = param.placement.locations.as_slice()
    else {
        return None;
    };
    if byte_size != param.shape.byte_size
        || alignment < 8
        || !(16..=56).contains(&byte_size)
        || byte_size % 8 != 0
    {
        return None;
    }
    let base = u32::from(n);
    let count = (byte_size / 8) as usize;
    let volatile = crate::post_alloc_opt::aarch64::arguments::return_scratch(&abi.call_plan);
    // Skip empty entry jumps. Require the constant prefix to execute once
    // and dominate every subsequent block, including all returns.
    let pre = f
        .blocks
        .iter()
        .position(|b| b.instructions.iter().any(|r| !r.bytes.is_empty()))?;
    for b in 0..f.blocks.len() {
        if b <= pre && edges.of(b) != [b as u32 + 1]
            || edges.of(b).iter().any(|&to| to as usize <= pre && b >= pre)
        {
            return None;
        }
    }
    let mut aliases = [None; 32];
    let mut fields = Vec::new();
    let mut sites = ForeignSiteSet::default();
    let mut defined = 0u32;
    let mut copies = Vec::new();
    // Earlier passes can already have promoted every field. Recognize a
    // complete, non-aliasing load suffix and keep it in its original rows.
    let mut resident = Vec::new();
    let mut prefix_loads = Vec::new();
    for (i, row) in f.blocks[pre].instructions.iter().enumerate() {
        if row.bytes.is_empty() {
            continue;
        }
        if let Some(word) = read_u32_le(&row.bytes) {
            if let Some(pair) = match_signed_offset_pair_op(word) {
                resident.extend([pair.rt1, pair.rt2]);
                prefix_loads.extend_from_slice(&row.bytes);
                continue;
            }
            if let Some(single) = match_single_mem_op(word) {
                resident.push(single.rt);
                prefix_loads.extend_from_slice(&row.bytes);
                continue;
            }
        }
        if !resident.is_empty() {
            return None;
        }
        for &bytes in row.bytes.as_chunks::<4>().0 {
            let w = u32::from_le_bytes(bytes);
            let d = w & 31;
            if d == base || d == 31 {
                return None;
            }
            if copies.is_empty() && w & 0xff80_0000 == 0xd280_0000 {
                defined |= 1 << d
            } else if copies.is_empty() && w & 0xff80_0000 == 0xf280_0000 && defined & (1 << d) != 0
            {
            } else if w & 0xffe0_ffe0 == MOV
                && row.bytes.len() == 4
                && volatile & (1 << d) != 0
                && defined & (1 << d) == 0
            {
                let src = (w >> 16) & 31;
                if defined & (1 << src) == 0 || aliases[d as usize].replace(src).is_some() {
                    return None;
                }
                fields.push(d);
                copies.push(i);
            } else {
                return None;
            }
        }
    }
    let already_promoted = !resident.is_empty();
    let reserved = aliases.iter().enumerate().fold(0u32, |mask, (i, a)| {
        mask | if a.is_some() { 1 << i } else { 0 }
    });
    if already_promoted {
        if resident.len() != count
            || !valid_resident(base, &resident, &prefix_loads, reserved | defined)
        {
            return None;
        }
        fields = resident;
    } else {
        if fields.len() < count {
            return None;
        }
        fields.truncate(count);
    }
    let stores = transfers(false, base, &fields)?;
    let mut edits = Vec::new();
    let mut exits = Vec::new();
    let mut writebacks = 0u64;
    let mut loaded = 0u32;
    let mut stored = 0u32;
    for (bi, block) in f.blocks.iter().enumerate() {
        sites.populate_from_rows(&block.instructions);
        if !sites.is_empty() {
            return None;
        }
        let writeback = already_promoted
            && block
                .instructions
                .last()
                .is_some_and(|r| matches!(r.control, Control::Return { .. }));
        if writeback
            && !block.instructions[..block.instructions.len() - 1]
                .iter()
                .flat_map(|r| r.bytes.iter())
                .eq(stores.iter())
        {
            return None;
        }
        if writeback {
            writebacks |= 1 << bi;
        }
        for (ri, row) in block.instructions.iter().enumerate() {
            if row.normalized_foreign_call_fixup.is_some()
                || row.image_address_fixup.is_some()
                || row.internal_machine_fixup.is_some()
            {
                return None;
            }
            if let Some(branch) = row.branch.as_deref() {
                if ri + 1 != block.instructions.len() {
                    return None;
                }
                match branch {
                    Branch::Jump(_)
                        if row.bytes.is_empty() || read_u32_le(&row.bytes)? >> 26 == 5 => {}
                    Branch::Conditional(_) => {
                        let w = read_u32_le(&row.bytes)?;
                        if w & 0xff00_0010 != 0x5400_0000
                            && !(w & 0x7e00_0000 == 0x3400_0000
                                && (reserved | (1 << base)) & (1 << (w & 31)) == 0)
                        {
                            return None;
                        }
                    }
                    _ => return None,
                }
                continue;
            }
            if matches!(row.control, Control::Return { .. })
                && read_u32_le(&row.bytes)? == 0xd65f_03c0
                && ri + 1 == block.instructions.len()
            {
                exits.push((bi, ri));
                continue;
            }
            if has_instruction_boundary(row, &sites) || row.bytes.len() % 4 != 0 {
                return None;
            }
            if bi <= pre || writeback || row.bytes.is_empty() {
                continue;
            }
            let w = read_u32_le(&row.bytes)?;
            let mem = if let Some(m) = match_single_mem_op(w) {
                if m.rn != base || m.class != SingleRegClass::X {
                    return None;
                }
                Some((m.is_load, m.offset, [Some(m.rt), None]))
            } else if let Some(m) = match_signed_offset_pair_op(w) {
                if m.rn != base || m.class != PairRegClass::X {
                    return None;
                }
                Some((m.is_load, m.offset, [Some(m.rt1), Some(m.rt2)]))
            } else {
                None
            };
            if let Some((load, off, regs)) = mem {
                if already_promoted || off < 0 || off % 8 != 0 {
                    return None;
                }
                let mut words = Vec::new();
                for (k, r) in regs.into_iter().flatten().enumerate() {
                    let index = off as usize / 8 + k;
                    let field = *fields.get(index)?;
                    if r == base || reserved & (1 << r) != 0 || (load && defined & (1 << r) != 0) {
                        return None;
                    }
                    if load {
                        loaded |= 1 << index;
                        words.push(mov(r, field))
                    } else {
                        stored |= 1 << index;
                        words.push(mov(field, r))
                    }
                }
                edits.push((bi, ri, words));
                continue;
            }
            // No calls, traps, system, memory or opaque instructions.
            let rm = (w >> 16) & 31;
            let rn = (w >> 5) & 31;
            let rd = w & 31;
            if w & 0xffe0_ffff == 0xeb00_001f | (rn << 5)
                && (reserved | (1 << base)) & ((1 << rm) | (1 << rn)) == 0
            {
                continue;
            }
            let mut new = w;
            if matches!(
                w & 0xff20_0000,
                0x8b00_0000 | 0xcb00_0000 | 0xaa00_0000 | 0xca00_0000
            ) {
                if rn == base || rm == base {
                    return None;
                }
                if let Some(src) = aliases[rm as usize] {
                    new = (new & !(31 << 16)) | (src << 16)
                }
                if let Some(src) = aliases[rn as usize] {
                    new = (new & !(31 << 5)) | (src << 5)
                }
            } else if matches!(
                w & 0xffc0_0000,
                0x9100_0000
                    | 0xd100_0000
                    | 0xf100_0000
                    | 0xd340_0000
                    | 0x9240_0000
                    | 0xd240_0000
                    | 0xb240_0000
            ) {
                if rn == base || rn == 31 || reserved & (1 << rn) != 0 {
                    return None;
                }
            } else if w & 0xffe0_0000 == 0x93c0_0000 || w & 0xffe0_fc00 == 0x9b00_7c00 {
                if (reserved | (1 << base)) & ((1 << rn) | (1 << rm)) != 0 {
                    return None;
                }
            } else {
                return None;
            }
            if (w & 0xffc0_0000 == 0xf100_0000 && rd != 31)
                || (reserved | defined | (1 << base)) & (1 << rd) != 0
                || (rd == 31 && w & 0xffc0_0000 != 0xf100_0000)
            {
                return None;
            }
            if new != w {
                edits.push((bi, ri, vec![new]))
            }
        }
    }
    if exits.is_empty() || (!already_promoted && (loaded != ((1 << count) - 1) || stored != loaded))
    {
        return None;
    }
    let loads = if already_promoted {
        None
    } else {
        Some(transfers(true, base, &fields)?)
    };

    for (b, i, words) in edits {
        f.blocks[b].instructions[i].bytes = words.into_iter().flat_map(u32::to_le_bytes).collect()
    }
    for &i in &copies {
        f.blocks[pre].instructions[i].bytes.clear()
    }
    if let Some(loads) = loads {
        f.blocks[pre].instructions[copies[0]].bytes = loads.into();
    }
    let pinned = fields.iter().fold(1 << base, |m, &r| m | (1 << r));
    let live = coalesce(
        f,
        edges,
        pre,
        volatile & !pinned & !reserved,
        writebacks,
        pinned,
    );
    for i in pre + 1..f.blocks.len() {
        let Some(br) = f.blocks[i].instructions.last() else {
            continue;
        };
        if controls.get(br.instruction).is_none_or(|forms| {
            forms.baseline.alternative != br.alternative || forms.baseline.bytes.len() != 4
        }) {
            continue;
        }
        if let Some((fall, code)) =
            diamond(f, edges, i, &live, pinned, volatile & writable_gprs, pre)
        {
            let br = f.blocks[i].instructions.last_mut().unwrap();
            br.bytes.clear();
            controls.record_fallthrough_guard(br.instruction);
            let rows = &mut f.blocks[fall].instructions;
            let (_, body) = rows.split_last_mut().unwrap();
            for row in body.iter_mut() {
                row.bytes.clear();
            }
            body[0].bytes = code.into_iter().flat_map(u32::to_le_bytes).collect();
            break;
        }
    }
    if already_promoted {
        return Some(());
    }
    for (b, i) in exits {
        f.blocks[b].instructions[i]
            .bytes
            .splice(..0, stores.iter().copied());
    }
    Some(())
}

fn valid_resident(base: u32, fields: &[u32], bytes: &[u8], unavailable: u32) -> bool {
    let mut used = unavailable | (1 << base);
    for &reg in fields {
        if !matches!(reg, 0..=17 | 19..=28) || used & (1 << reg) != 0 {
            return false;
        }
        used |= 1 << reg;
    }
    transfers(true, base, fields).as_deref() == Some(bytes)
}

// The admission scan has restricted body words to register arithmetic,
// immediate arithmetic and bitfield extracts. SP operands are excluded.
fn binary(w: u32) -> bool {
    matches!(w >> 24, 0x8b | 0xcb | 0xaa | 0xca | 0x93 | 0x9b | 0xeb)
}
fn reads(w: u32) -> u32 {
    let mut r = 1 << ((w >> 5) & 31);
    if binary(w) {
        r |= 1 << ((w >> 16) & 31)
    }
    r & 0x7fff_ffff
}
fn rewrite(w: u32, from: u32, to: u32) -> u32 {
    let mut out = w;
    if (w >> 5) & 31 == from {
        out = (out & !(31 << 5)) | (to << 5)
    }
    if binary(w) && (w >> 16) & 31 == from {
        out = (out & !(31 << 16)) | (to << 16)
    }
    out
}
fn coalesce(
    f: &mut FunctionFragment,
    edges: &SuccessorGraph,
    pre: usize,
    available: u32,
    writebacks: u64,
    pinned: u32,
) -> [u32; 64] {
    // Keep branch operands and every value consumed on any successor path.
    let mut uses = [0u32; 64];
    let mut defs = [0u32; 64];
    let mut tail = [0u32; 64];
    for (i, block) in f.blocks.iter().enumerate().skip(pre + 1) {
        // A verified store-only exit consumes all fields and the base.
        // Never decode STP or STR as a register definition.
        if writebacks & (1 << i) != 0 {
            uses[i] = pinned;
            continue;
        }
        for row in &block.instructions {
            if row.branch.is_some() {
                if let Some(w) = read_u32_le(&row.bytes)
                    && w & 0x7e00_0000 == 0x3400_0000
                {
                    tail[i] = 1 << (w & 31);
                }
                continue;
            }
            if !matches!(row.control, Control::None) {
                continue;
            }
            for &bytes in row.bytes.as_chunks::<4>().0 {
                let w = u32::from_le_bytes(bytes);
                uses[i] |= reads(w) & !defs[i];
                defs[i] |= 1 << (w & 31)
            }
        }
    }
    let mut entry = uses;
    loop {
        let mut changed = false;
        for i in (pre + 1..f.blocks.len()).rev() {
            for &to in edges.of(i) {
                tail[i] |= entry[to as usize];
            }
            let new = uses[i] | (tail[i] & !defs[i]);
            changed |= new != entry[i];
            entry[i] = new;
        }
        if !changed {
            break;
        }
    }
    for (bi, block) in f.blocks.iter_mut().enumerate().skip(pre + 1) {
        if writebacks & (1 << bi) != 0 {
            continue;
        }
        let scratch = available & !tail[bi];
        let mut ops = Vec::new();
        for (i, row) in block.instructions.iter().enumerate() {
            if row.branch.is_some() || !matches!(row.control, Control::None) {
                continue;
            }
            for &bytes in row.bytes.as_chunks::<4>().0 {
                ops.push((i, u32::from_le_bytes(bytes)))
            }
        }
        if !ops.iter().any(|&(_, w)| w & 0xffe0_ffe0 == MOV) {
            continue;
        }
        for &(i, _) in &ops {
            block.instructions[i].bytes.clear()
        }
        // Propagate copies until either physical register changes.
        for i in 0..ops.len() {
            let w = ops[i].1;
            if w & 0xffe0_ffe0 != MOV {
                continue;
            }
            let dst = w & 31;
            let src = (w >> 16) & 31;
            if dst == 31 || src == 31 {
                continue;
            }
            for (_, op) in &mut ops[i + 1..] {
                *op = rewrite(*op, dst, src);
                if *op & 31 == dst || *op & 31 == src {
                    break;
                }
            }
        }
        let mut live = !scratch;
        let mut keep = vec![true; ops.len()];
        for i in (0..ops.len()).rev() {
            let w = ops[i].1;
            let dst = w & 31;
            if dst != 31 && live & (1 << dst) == 0 {
                keep[i] = false;
                continue;
            }
            live = (live & !(1 << dst)) | reads(w);
        }
        let mut pos = 0;
        ops.retain(|_| {
            pos += 1;
            keep[pos - 1]
        });
        // Compute straight into the field register when the source
        // temporary is local and there is no intervening interference.
        for i in (0..ops.len()).rev() {
            let w = ops[i].1;
            if w & 0xffe0_ffe0 != MOV {
                continue;
            }
            let dst = w & 31;
            let src = (w >> 16) & 31;
            if src == dst || dst == 31 || scratch & (1 << src) == 0 {
                continue;
            }
            let Some(j) = (0..i).rev().find(|&j| ops[j].1 & 31 == src) else {
                continue;
            };
            if ops[j + 1..i]
                .iter()
                .any(|&(_, op)| op & 31 == dst || reads(op) & (1 << dst) != 0)
            {
                continue;
            }
            let end = (i + 1..ops.len())
                .find(|&k| ops[k].1 & 31 == src)
                .map_or(ops.len(), |k| k + 1);
            let mut conflict = false;
            let mut blocked = false;
            for &(_, op) in &ops[i + 1..end] {
                if blocked && reads(op) & (1 << src) != 0 {
                    conflict = true
                }
                blocked |= op & 31 == dst;
            }
            if conflict {
                continue;
            }
            ops[j].1 = (ops[j].1 & !31) | dst;
            for (_, op) in &mut ops[j + 1..end] {
                *op = rewrite(*op, src, dst)
            }
            ops.remove(i);
        }
        for (i, w) in ops {
            block.instructions[i]
                .bytes
                .extend_from_slice(&w.to_le_bytes())
        }
    }
    entry
}

// If both arms are pure and reconverge, speculate their integer operations
// and select live results under the original flags. Never speculate a load.
fn diamond(
    f: &FunctionFragment,
    edges: &SuccessorGraph,
    i: usize,
    live: &[u32; 64],
    pinned: u32,
    volatile: u32,
    pre: usize,
) -> Option<(usize, Vec<u32>)> {
    let b = &f.blocks;
    let br = b[i].instructions.last()?;
    let Some(Branch::Conditional(c)) = br.branch.as_deref() else {
        return None;
    };
    if read_u32_le(&br.bytes)? & 0xff00_001f != 0x5400_0000
        || b.get(i + 1)?.block != c.when_fallthrough_block
    {
        return None;
    }
    let fall = i + 1;
    let taken = b.iter().position(|x| x.block == c.when_taken_block)?;
    if taken == fall
        || taken <= pre
        || (0..b.len()).any(|k| k != i && edges.of(k).contains(&(fall as u32)))
    {
        return None;
    }
    let &[join] = edges.of(fall) else { return None };
    if edges.of(taken) != [join]
        || join as usize == taken
        || join as usize == fall
        || join as usize == i
    {
        return None;
    }
    let mut ops = Vec::new();
    let mut writes = u32::MAX;
    let mut paths = Vec::new();
    for arm in [taken, fall] {
        let (last, body) = b[arm].instructions.split_last()?;
        if !matches!(last.branch.as_deref(),Some(Branch::Jump(j)) if j.target_block==b[join as usize].block)
        {
            return None;
        }
        let mut env: [usize; 32] = std::array::from_fn(|j| j);
        let mut changed = 0u32;
        let start = ops.len();
        for r in body {
            if !matches!(r.control, Control::None) {
                return None;
            }
            for &raw in r.bytes.as_chunks::<4>().0 {
                let w = u32::from_le_bytes(raw);
                let d = (w & 31) as usize;
                if d == 31 || w & 0xffc0_0000 == 0xf100_0000 {
                    return None;
                }
                changed |= 1 << d;
                let a = env[((w >> 5) & 31) as usize];
                let z = if binary(w) {
                    env[((w >> 16) & 31) as usize]
                } else {
                    31
                };
                env[d] = 32 + ops.len();
                ops.push((w, a, z));
            }
        }
        if !(2..=20).contains(&(ops.len() - start)) {
            return None;
        }
        writes &= changed;
        paths.push(env);
    }
    let mut remat = Vec::new();
    let mut needed = live[join as usize] | pinned;
    for r in &b[pre].instructions {
        if let Some(w) = read_u32_le(&r.bytes)
            && w & 0xff80_0000 == 0xd280_0000
            && volatile & (1 << (w & 31)) != 0
        {
            let d = (w & 31) as usize;
            if paths.iter().all(|e| e[d] == d)
                && !ops.iter().any(|&(_, a, z)| a == d || z == d)
                && b[pre]
                    .instructions
                    .iter()
                    .flat_map(|r| r.bytes.as_chunks::<4>().0)
                    .filter(|&&raw| u32::from_le_bytes(raw) & 31 == d as u32)
                    .count()
                    == 1
            {
                remat.push(w);
                needed &= !(1 << d);
            }
        }
    }
    let mut pool = (volatile | writes) & 0x1ffb_ffff;
    let mut last = vec![0; 32 + ops.len()];
    for (k, &(_, a, z)) in ops.iter().enumerate() {
        last[a] = k + 1;
        last[z] = k + 1;
    }
    let mut outputs = Vec::new();
    for d in 0..31 {
        if needed & (1 << d) == 0 {
            continue;
        }
        let (a, z) = (paths[0][d], paths[1][d]);
        if a == z {
            pool &= !(1 << d);
            continue;
        }
        outputs.push((d as u32, a, z));
        last[a] = usize::MAX;
        last[z] = usize::MAX;
    }
    let mut regs: Vec<u32> = (0..32).collect();
    let mut free = pool;
    for (d, &end) in last[..31].iter().enumerate() {
        if end > 0 {
            free &= !(1 << d);
        }
    }
    let mut code = Vec::new();
    for (k, (w, a, z)) in ops.into_iter().enumerate() {
        for v in [a, z] {
            if last[v] == k + 1 {
                free |= pool & (1 << regs[v]);
            }
        }
        if free == 0 {
            return None;
        }
        let dst = free.trailing_zeros();
        let mut new = (w & !0x3ff) | (regs[a] << 5) | dst;
        if binary(w) {
            new = (new & !(31 << 16)) | (regs[z] << 16);
        }
        code.push(new);
        regs.push(dst);
        if last[32 + k] != 0 {
            free &= !(1 << dst);
        }
    }
    while !outputs.is_empty() {
        let k = outputs.iter().enumerate().position(|(i, &(d, _, _))| {
            !outputs
                .iter()
                .enumerate()
                .any(|(j, &(_, a, z))| i != j && (regs[a] == d || regs[z] == d))
        })?;
        let (d, a, z) = outputs.remove(k);
        code.push(0x9a80_0000 | (regs[z] << 16) | (regs[a] << 5) | d);
    }
    code.extend(remat);
    Some((fall, code))
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn rewrite_preserves_immediate_and_both_rotate_sources() {
        assert_eq!(rewrite(0x93d1_ce33, 17, 4), 0x93c4_cc93);
        assert_eq!(rewrite(0xd344_1589, 4, 7), 0xd344_1589);
        assert_eq!(reads(mov(2, 5)), 1 << 5);
    }
    #[test]
    fn odd_record_transfer_has_exact_extent() {
        let fields = [9, 10, 11, 12, 13];
        for load in [true, false] {
            let bytes = transfers(load, 3, &fields).unwrap();
            assert_eq!(bytes.len(), 12);
            let last = match_single_mem_op(read_u32_le(&bytes[8..]).unwrap()).unwrap();
            assert_eq!(
                (last.rn, last.rt, last.offset, last.is_load),
                (3, 13, 32, load)
            );
        }
    }

    #[test]
    fn promoted_fields_require_exact_whole_record_loads() {
        let fields = [21, 15, 16, 17, 19];
        let loads = transfers(true, 3, &fields).unwrap();
        assert!(valid_resident(3, &fields, &loads, 1 << 5));
        assert!(!valid_resident(3, &fields, &loads[..8], 0));
        assert!(!valid_resident(4, &fields, &loads, 0));
        assert!(!valid_resident(
            3,
            &fields,
            &transfers(false, 3, &fields).unwrap(),
            0
        ));
        let mut reordered = loads;
        reordered.rotate_left(4);
        assert!(!valid_resident(3, &fields, &reordered, 0));
    }

    #[test]
    fn reject_overlapping_or_reserved_field_registers() {
        for fields in [
            [10, 11, 10],
            [10, 11, 3],
            [18, 10, 11],
            [10, 11, 29],
            [10, 11, 9],
        ] {
            let loads = transfers(true, 3, &fields).unwrap();
            assert!(!valid_resident(3, &fields, &loads, 1 << 9));
        }
    }

    #[test]
    fn diamond_rejects_self_loop_taken_arm_and_accepts_distinct_join() {
        use crate::post_alloc_opt::tests::make_row;
        use machine_code::{
            FunctionFragmentBlockSpan, FunctionFragmentConditionalBranchEvidence,
            FunctionFragmentConditionalBranchPredicate, ResolvedJumpEvidence,
        };
        use selected_instructions::{MachineEncodedEffects, SelectedBlockId};
        use semantic_vocabulary::{EdgeId, MachineId};

        let empty_effects = || MachineEncodedEffects::fallthrough_v1(Vec::new(), Vec::new());

        let make_fragment = |taken_target: u32| {
            // b[0] (pre): empty
            // b[1] (guard): B.EQ b[3] (fallthrough b[2])
            // b[2] (fall): 2 pure ALU ops + B taken_target
            // b[3] (taken): 2 pure ALU ops + B taken_target
            // b[4] (join): RET
            let mut next_inst = 0u32;
            let mut row = |bytes: Vec<u8>, branch: Option<Branch>, control: Control| {
                let mut r = make_row(next_inst, 0, bytes, control);
                r.branch = branch.map(Box::new);
                next_inst += 1;
                r
            };
            let b_eq = 0x5400_0000u32.to_le_bytes().to_vec();
            let b_uncond = 0x1400_0000u32.to_le_bytes().to_vec();
            // ADD X1, X1, #1; ADD X1, X1, #2
            let add1 = 0x9100_0421u32.to_le_bytes().to_vec();
            let add2 = 0x9100_0821u32.to_le_bytes().to_vec();
            // ADD X1, X1, #3; ADD X1, X1, #4
            let add3 = 0x9100_0c21u32.to_le_bytes().to_vec();
            let add4 = 0x9100_1021u32.to_le_bytes().to_vec();
            let ret = 0xd65f_03c0u32.to_le_bytes().to_vec();

            let jump_to = |src: u32, dst: u32| {
                Some(Branch::Jump(ResolvedJumpEvidence {
                    source_block: SelectedBlockId(src),
                    target_edge: None,
                    target_block: SelectedBlockId(dst),
                    target_offset: 0,
                    byte_displacement: 0,
                    decoded_effects: std::sync::Arc::new(empty_effects()),
                }))
            };
            let cond = Some(Branch::Conditional(
                FunctionFragmentConditionalBranchEvidence {
                    predicate: FunctionFragmentConditionalBranchPredicate::ZeroV1,
                    source_block: SelectedBlockId(1),
                    when_taken_edge: None,
                    when_taken_block: SelectedBlockId(3),
                    when_taken_offset: 0,
                    when_fallthrough_edge: None,
                    when_fallthrough_block: SelectedBlockId(2),
                    when_fallthrough_offset: 0,
                    byte_displacement: 0,
                    decoded_register_reads: std::sync::Arc::from([]),
                    decoded_effects: std::sync::Arc::new(empty_effects()),
                },
            ));

            let blocks = vec![
                FunctionFragmentBlockSpan {
                    block: SelectedBlockId(0),
                    offset: 0,
                    byte_count: 0,
                    instructions: vec![row(Vec::new(), jump_to(0, 1), Control::None)],
                },
                FunctionFragmentBlockSpan {
                    block: SelectedBlockId(1),
                    offset: 0,
                    byte_count: 4,
                    instructions: vec![row(b_eq, cond, Control::None)],
                },
                FunctionFragmentBlockSpan {
                    block: SelectedBlockId(2),
                    offset: 4,
                    byte_count: 12,
                    instructions: vec![
                        row(add1, None, Control::None),
                        row(add2, None, Control::None),
                        row(b_uncond.clone(), jump_to(2, taken_target), Control::None),
                    ],
                },
                FunctionFragmentBlockSpan {
                    block: SelectedBlockId(3),
                    offset: 16,
                    byte_count: 12,
                    instructions: vec![
                        row(add3, None, Control::None),
                        row(add4, None, Control::None),
                        row(b_uncond, jump_to(3, taken_target), Control::None),
                    ],
                },
                FunctionFragmentBlockSpan {
                    block: SelectedBlockId(4),
                    offset: 28,
                    byte_count: 4,
                    instructions: vec![row(
                        ret,
                        None,
                        Control::Return {
                            psi_return_edge: EdgeId::new(1).unwrap(),
                        },
                    )],
                },
            ];
            FunctionFragment {
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: Default::default(),
                byte_count: 32,
                bytes: Vec::new(),
                blocks,
            }
        };

        let mut live = [0u32; 64];
        live[3] = 1 << 1;
        live[4] = 1 << 1;
        let volatile = (1 << 1) | (1 << 9) | (1 << 10) | (1 << 11) | (1 << 12);

        // Negative: taken == join == 3 (self-loop on taken arm) must be rejected.
        let self_loop = make_fragment(3);
        let self_loop_edges = SuccessorGraph::from_edges(&[&[1], &[3, 2], &[3], &[3], &[]]);
        assert!(diamond(&self_loop, &self_loop_edges, 1, &live, 1 << 1, volatile, 0).is_none());

        // Positive control: distinct join block 4 is still accepted.
        let true_diamond = make_fragment(4);
        let diamond_edges = SuccessorGraph::from_edges(&[&[1], &[3, 2], &[4], &[4], &[]]);
        assert!(diamond(&true_diamond, &diamond_edges, 1, &live, 1 << 1, volatile, 0).is_some());
    }
}
