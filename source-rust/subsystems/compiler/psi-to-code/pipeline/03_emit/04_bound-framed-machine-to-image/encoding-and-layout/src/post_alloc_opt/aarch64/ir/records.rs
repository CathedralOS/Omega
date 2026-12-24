//! Scalar replacement of local stack records in single-entry leaf loops.
//! Track word slices of each doubleword, keeping external memory transfers
//! ordered and full-width. Decline if any value would require a new spill.
use crate::post_alloc_opt::aarch64::decode::{
    MemAccess, MemLoc, PairRegClass, REG_SP, decode_aarch64, encode_ldp_stp, read_u32_le,
};
use crate::post_alloc_opt::aarch64::ramp::registers;
use crate::post_alloc_opt::spill_reload::SuccessorGraph;
use crate::post_alloc_opt::{ForeignSiteSet, has_instruction_boundary};
use machine_code::{
    FunctionFragment, FunctionFragmentBranchEvidence as Branch, FunctionTargetFrameLayout,
};
type Id = usize;
type Location = (usize, usize);
const ZERO: Id = 31;
#[derive(Clone, Copy)]
enum Op {
    Alu(u32, Id, Option<Id>),
    Load(Id, i64),
    Store(Id, i64, Id, Id),
}
struct Graph {
    x: [Id; 32],
    q: [Option<[Id; 2]>; 32],
    slots: Vec<Option<(Id, bool)>>,
    ops: Vec<(Location, Op, Id)>,
    count: usize,
    loc: Location,
}
impl Graph {
    fn emit(&mut self, op: Op, n: usize) -> Id {
        let id = self.count;
        self.count += n;
        self.ops.push((self.loc, op, id));
        id
    }
    fn alu(&mut self, w: u32, a: Id, b: Option<Id>) -> Id {
        // Fuse XOR with extraction of an upper word. When a packed
        // value was just constructed, reuse its high half directly.
        if w == 0xca00_0000
            && let Some(right) = b
        {
            for (other, value) in [(a, right), (right, a)] {
                if let Some((0xd360_fc00, src, None)) = self.def(value) {
                    return self.emit(Op::Alu(0xca40_8000, other, Some(src)), 1);
                }
            }
        }
        for &(_, op, id) in &self.ops {
            if let Op::Alu(word, left, right) = op
                && (word, left, right) == (w, a, b)
            {
                return id;
            }
        }
        self.emit(Op::Alu(w, a, b), 1)
    }
    fn write(&mut self, index: usize, id: Id) -> Option<()> {
        *self.slots.get_mut(index)? = Some((id, false));
        *self.slots.get_mut(index + 1)? = Some((id, true));
        Some(())
    }
    fn def(&self, id: Id) -> Option<(u32, Id, Option<Id>)> {
        self.ops.iter().find_map(|&(_, op, out)| match op {
            Op::Alu(w, a, b) if id == out => Some((w, a, b)),
            Op::Alu(..) | Op::Load(..) | Op::Store(..) => None,
        })
    }
    fn narrow(&self, id: Id, budget: u8) -> bool {
        if budget == 0 {
            return false;
        }
        match self.def(id) {
            Some((w, _, None))
                if w & 0xffc0_0000 == 0xd340_0000
                    && ((w >> 10) & 63) < 32
                    && ((w >> 16) & 63) <= ((w >> 10) & 63) =>
            {
                true
            }
            Some((0xd360_fc00, _, None)) => true,
            Some((0xca40_8000, a, Some(_))) => self.narrow(a, budget - 1),
            Some((0xca00_0000 | 0xaa00_0000, a, Some(b))) => {
                self.narrow(a, budget - 1) && self.narrow(b, budget - 1)
            }
            _ => false,
        }
    }
    fn read32(&mut self, index: usize) -> Option<Id> {
        let (id, high) = (*self.slots.get(index)?)?;
        if !high
            && let Some((0xca40_8000, mask, Some(base))) = self.def(id)
            && let Some(packed) = self.ops.iter().find_map(|&(_, op, val)| match op {
                Op::Alu(0xca00_8000, a, Some(b)) if (a, b) == (base, mask) => Some(val),
                Op::Alu(..) | Op::Load(..) | Op::Store(..) => None,
            })
        {
            return Some(self.alu(0xd360_fc00, packed, None));
        }
        if !high && self.narrow(id, 4) {
            return Some(id);
        }
        Some(self.alu(if high { 0xd360_fc00 } else { 0xd340_7c00 }, id, None))
    }
    fn read(&mut self, index: usize) -> Option<Id> {
        let (a, hi) = (*self.slots.get(index)?)?;
        let (b, upper) = (*self.slots.get(index + 1)?)?;
        if a == b && !hi && upper {
            return Some(a);
        }
        let lo = self.read32(index)?;
        let hi = if upper { self.read32(index + 1)? } else { b };
        // Replacing the upper word by its XOR with a mask can use a
        // shifted XOR directly on the original doubleword.
        if let Some((0xd340_7c00, src, None)) = self.def(lo)
            && let Some((0xca40_8000, b, Some(a))) = self.def(hi)
            && a == src
        {
            return Some(self.alu(0xca00_8000, src, Some(b)));
        }
        Some(self.alu(0xaa00_8000, lo, Some(hi)))
    }
    fn vector(&mut self, load: bool, v: usize, n: usize, off: i64) -> Option<()> {
        // Register 31 is SP in addressing forms but XZR in MOV.
        if n != 31 && self.x[n] == ZERO {
            return None;
        }
        let index = usize::try_from(off).ok()? / 4;
        if load {
            let lanes = if n == 31 {
                [self.read(index)?, self.read(index + 2)?]
            } else {
                let id = self.emit(Op::Load(self.x[n], off), 2);
                [id, id + 1]
            };
            self.q[v] = Some(lanes);
        } else {
            let [lo, hi] = self.q[v]?;
            if n == 31 {
                self.write(index, lo)?;
                self.write(index + 2, hi)?;
            } else {
                self.emit(Op::Store(self.x[n], off, lo, hi), 0);
            }
        }
        Some(())
    }
    fn step(&mut self, w: u32) -> Option<()> {
        let d = (w & 31) as usize;
        let n = ((w >> 5) & 31) as usize;
        let m = ((w >> 16) & 31) as usize;
        let t = ((w >> 10) & 31) as usize;
        let off = i64::from((w >> 10) & 4095);
        let load = w & 0x0040_0000 != 0;
        match w & 0xff80_0000 {
            0x3d80_0000 => return self.vector(load, d, n, off * 16),
            0xad00_0000 if w & 0x0020_0000 == 0 && d != t => {
                let base = i64::from((w >> 15) & 63) * 16;
                self.vector(load, d, n, base)?;
                return self.vector(load, t, n, base + 16);
            }
            _ => {}
        }
        if n == 31 {
            match w & 0xffc0_0000 {
                0x2900_0000 if w & 0x0020_0000 == 0 => {
                    let idx = ((w >> 15) & 63) as usize;
                    *self.slots.get_mut(idx)? = Some((self.x[d], false));
                    *self.slots.get_mut(idx + 1)? = Some((self.x[t], false));
                    return Some(());
                }
                0xf900_0000 => return self.write(off as usize * 2, self.x[d]),
                _ => {}
            }
        }
        match w & 0xffff_fc00 {
            0x9e67_0000 => {
                self.q[d] = Some([self.x[n], ZERO]);
                return Some(());
            }
            0x4e18_1c00 => {
                self.q[d].as_mut()?[1] = self.x[n];
                return Some(());
            }
            _ => {}
        }
        if d == 31 {
            return None;
        }
        let result = if w & 0xffff_fc00 == 0x9e66_0000 {
            self.q[n]?[0]
        } else if w & 0xffff_fc00 == 0x4e18_3c00 {
            self.q[n]?[1]
        } else if w & 0xffe0_ffe0 == 0xaa00_03e0 {
            self.x[m]
        } else if w & 0xffc0_03e0 == 0xb940_03e0 {
            self.read32(off as usize)?
        } else if w & 0xffc0_03e0 == 0xf940_03e0 {
            self.read(off as usize * 2)?
        } else if w & 0xffc0_0000 == 0xd340_0000
            || (w & 0xffc0_0000 == 0x9100_0000 && n != 31 && self.x[n] != ZERO)
        {
            if n == d {
                self.emit(Op::Alu(w & !1023, self.x[n], None), 1)
            } else {
                self.alu(w & !1023, self.x[n], None)
            }
        } else if matches!(
            w & 0xff20_0000,
            0x8b00_0000 | 0xcb00_0000 | 0xca00_0000 | 0xaa00_0000
        ) {
            let op = w & !0x001f_03ff;
            if op == 0xcb00_0000
                && let Some((add, val, None)) = self.def(self.x[m])
                && add & 0xffc0_0000 == 0x9100_0000
                && let Some((0xd340_7c00, wide, None)) = self.def(val)
                && self.x[n] != ZERO
            {
                let diff = self.alu(0xcb20_4000, self.x[n], Some(wide));
                self.alu(add | 0x4000_0000, diff, None)
            } else {
                self.alu(op, self.x[n], Some(self.x[m]))
            }
        } else {
            return None;
        };
        self.x[d] = result;
        Some(())
    }

    fn allocate(&self, mut free: u32, live: u32) -> Option<Vec<(Location, u32)>> {
        // Pin loop-carried outputs and assign dead volatile registers to
        // temporaries. Inputs cannot be clobbered before their last use.
        let mut last = vec![None; self.count];
        let mut pinned = vec![None; self.count];
        let mut reg = vec![31u32; self.count];
        for r in 0..31 {
            reg[r] = r as u32;
            if live & (1 << r) != 0 {
                let id = self.x[r];
                if id != r && (id < 32 || pinned[id].replace(r as u32).is_some()) {
                    return None;
                }
                last[id] = Some(self.ops.len());
                free &= !(1 << r);
            }
        }
        for (i, &(_, op, id)) in self.ops.iter().enumerate().rev() {
            let mut use_id = |x: usize| {
                last[x].get_or_insert(i);
            };
            match op {
                Op::Load(base, _) => use_id(base),
                Op::Store(base, _, a, b) => {
                    use_id(base);
                    use_id(a);
                    use_id(b)
                }
                Op::Alu(_, a, b) => {
                    if last[id].is_some() {
                        last[a].get_or_insert(i);
                        if let Some(x) = b {
                            last[x].get_or_insert(i);
                        }
                    }
                }
            }
        }
        let mut out = Vec::new();
        for (i, &(loc, op, id)) in self.ops.iter().enumerate() {
            let mut release = |x: usize| {
                if x >= 32 && last[x] == Some(i) && reg[x] < 31 {
                    free |= 1 << reg[x]
                }
            };
            match op {
                Op::Load(base, _) => release(base),
                Op::Store(base, _, a, b) => {
                    release(base);
                    release(a);
                    release(b)
                }
                Op::Alu(_, a, b) => {
                    if last[id].is_none() {
                        continue;
                    }
                    release(a);
                    if let Some(x) = b {
                        release(x)
                    }
                }
            }
            let mut take = |id: usize| -> Option<u32> {
                if let Some(r) = pinned[id] {
                    if last[r as usize].is_some_and(|end| end > i) {
                        return None;
                    }
                    return Some(r);
                }
                if last[id].is_none() {
                    return Some(31);
                }
                if free == 0 {
                    return None;
                }
                let r = free.trailing_zeros();
                free &= free - 1;
                Some(r)
            };
            let w = match op {
                Op::Alu(w, a, b) => {
                    reg[id] = take(id)?;
                    w | reg[id] | (reg[a] << 5) | b.map_or(0, |x| reg[x] << 16)
                }
                Op::Load(base, off) => {
                    reg[id] = take(id)?;
                    reg[id + 1] = take(id + 1)?;
                    encode_ldp_stp(true, PairRegClass::X, reg[id], reg[id + 1], reg[base], off)?
                }
                Op::Store(base, off, a, b) => {
                    encode_ldp_stp(false, PairRegClass::X, reg[a], reg[b], reg[base], off)?
                }
            };
            out.push((loc, w));
        }
        // Pull independent additions off the dependency chain of a
        // shifted add. Only commute through an independent instruction.
        for i in 0..out.len().saturating_sub(2) {
            let w = out[i].1;
            if w & 0xffc0_0000 != 0x8b40_0000 {
                continue;
            }
            let tmp = w & 31;
            let a = (w >> 5) & 31;
            let b = (w >> 16) & 31;
            for j in i + 1..=(i + 2).min(out.len() - 1) {
                let add = out[j].1;
                let dst = add & 31;
                if add == 0x8b00_0000 | (tmp << 16) | (dst << 5) | dst
                    && dst != tmp
                    && dst != 31
                    && b != dst
                    && out[i + 1..j].iter().all(|&(_, op)| {
                        let d = decode_aarch64(op);
                        !d.is_barrier
                            && (d.reads | d.writes) & ((1 << tmp) | (1 << dst)) == 0
                            && d.writes & (1 << b) == 0
                    })
                    && out[j + 1..].iter().find_map(|&(_, op)| {
                        let d = decode_aarch64(op);
                        if d.is_barrier || d.reads & (1 << tmp) != 0 {
                            Some(false)
                        } else if d.writes & (1 << tmp) != 0 {
                            Some(true)
                        } else {
                            None
                        }
                    }) == Some(true)
                {
                    out[i].1 = 0x8b00_0000 | (a << 16) | (dst << 5) | dst;
                    out[j].1 = (w & !1023) | (dst << 5) | dst;
                    break;
                }
            }
        }
        Some(out)
    }
}

pub(in crate::post_alloc_opt) fn lower(
    f: &mut FunctionFragment,
    edges: &SuccessorGraph,
    frame: &FunctionTargetFrameLayout,
    gprs: u32,
    vectors: u32,
    writable_gprs: u32,
) -> Option<()> {
    if frame.machine != f.machine
        || frame.contains_call
        || frame.frame_size_bytes > 4096
        || frame.red_zone_resident_bytes != 0
        || !frame.stable_address_loans.is_empty()
        || !frame.callee_save_slots.is_empty()
    {
        return None;
    }
    // The only entry is a straight-line preheader. Tag copies of
    // enregistered stack values so a backedge cannot supply a stale copy.
    let mut tags: [usize; 32] = std::array::from_fn(|i| i);
    let mut next = 32;
    let sites = ForeignSiteSet::default();
    let mut seeds = Vec::new();
    let mut h = 0;
    while let &[to] = edges.of(h) {
        if to as usize != h + 1
            || !matches!(
                f.blocks[h].instructions.last()?.branch.as_deref(),
                Some(Branch::Jump(_))
            )
        {
            return None;
        }
        for row in &f.blocks[h].instructions {
            if row.branch.is_some() {
                if !row.bytes.is_empty()
                    || row.internal_machine_fixup.is_some()
                    || row.normalized_foreign_call_fixup.is_some()
                    || row.image_address_fixup.is_some()
                {
                    return None;
                }
                continue;
            }
            if has_instruction_boundary(row, &sites) {
                return None;
            }
            if row.bytes.is_empty() {
                continue;
            }
            let w = read_u32_le(&row.bytes)?;
            let d = decode_aarch64(w);
            if d.is_barrier || d.writes & REG_SP != 0 {
                return None;
            }
            if d.reads & REG_SP != 0 {
                if w & 0xffc0_03e0 != 0xf900_03e0 || w & 31 == 31 {
                    return None;
                }
                seeds.push((((w >> 10) & 4095) as usize * 2, tags[(w & 31) as usize]));
            }
            if w & 0xffe0_ffe0 == 0xaa00_03e0 && w & 31 != 31 {
                tags[(w & 31) as usize] = tags[((w >> 16) & 31) as usize]
            } else {
                for (r, tag) in tags.iter_mut().enumerate() {
                    if d.writes & (1 << r) != 0 {
                        *tag = next;
                        next += 1
                    }
                }
            }
        }
        h += 1;
    }
    let &[exit, first] = edges.of(h) else {
        return None;
    };
    let (cmp, cond) = crate::post_alloc_opt::aarch64::control::guard(&f.blocks[h])?;
    if f.blocks[h].instructions.len() != 2 || !edges.of(exit as usize).is_empty() {
        return None;
    }
    let mut live = decode_aarch64(cmp).reads;
    for row in &f.blocks[exit as usize].instructions {
        if matches!(
            row.control,
            machine_code::FunctionFragmentControlProvenance::Return { .. }
        ) {
            if read_u32_le(&row.bytes) != Some(0xd65f_03c0)
                || row.internal_machine_fixup.is_some()
                || row.normalized_foreign_call_fixup.is_some()
                || row.image_address_fixup.is_some()
            {
                return None;
            }
            continue;
        }
        if has_instruction_boundary(row, &sites) {
            return None;
        }
        if row.bytes.is_empty() {
            continue;
        }
        let (reads, writes) = registers(read_u32_le(&row.bytes)?)?;
        if (reads | writes) & REG_SP != 0 {
            return None;
        }
        live |= reads;
    }
    let protected = live as u32 | !gprs | !writable_gprs;
    let mut path = Vec::new();
    let mut b = first as usize;
    let mut defined = 0u128;
    let mut code = Vec::new();
    while b != h {
        if b < h || b == exit as usize || path.contains(&b) {
            return None;
        }
        path.push(b);
        let block = &f.blocks[b];
        if !matches!(
            block.instructions.last()?.branch.as_deref(),
            Some(Branch::Jump(_))
        ) {
            return None;
        }
        for (i, row) in block.instructions.iter().enumerate() {
            if row.branch.is_some() {
                if i + 1 != block.instructions.len()
                    || row.internal_machine_fixup.is_some()
                    || row.normalized_foreign_call_fixup.is_some()
                    || row.image_address_fixup.is_some()
                {
                    return None;
                }
                continue;
            }
            if has_instruction_boundary(row, &sites) || row.bytes.len() % 4 != 0 {
                return None;
            }
            for &bytes in row.bytes.as_chunks::<4>().0 {
                let w = u32::from_le_bytes(bytes);
                let (reads, writes) = registers(w)?;
                if writes & REG_SP != 0 {
                    return None;
                }
                live |= reads & !defined;
                defined |= writes;
                code.push(((b, i), w));
            }
        }
        let &[to] = edges.of(b) else { return None };
        b = to as usize;
    }
    if code.len() > 128
        || !code.iter().any(|&(_, w)| w & 0xffc0_03e0 == 0x3d80_03e0)
        || (defined >> 32) as u32 & (!vectors | (live >> 32) as u32) != 0
    {
        return None;
    }
    let mut live = live as u32 | !gprs;
    let mut graph = Graph {
        x: std::array::from_fn(|i| i),
        q: [None; 32],
        slots: vec![None; frame.frame_size_bytes as usize / 4],
        ops: vec![],
        count: 32,
        loc: (0, 0),
    };
    for (idx, tag) in seeds {
        let r = (0..31).find(|&r| tags[r] == tag && defined & (1 << r) == 0)?;
        // Only seed an immutable stack word.
        for &(_, w) in &code {
            if let MemAccess::Store(MemLoc::BaseOffset {
                base: 31,
                offset,
                size,
            }) = decode_aarch64(w).mem
                && offset < idx as i64 * 4 + 8
                && offset + i64::from(size) > idx as i64 * 4
            {
                return None;
            }
        }
        live |= 1 << r;
        graph.write(idx, r)?;
    }
    for &(loc, w) in &code {
        graph.loc = loc;
        graph.step(w)?;
    }
    // An invariant immediate add with no other use of its input may
    // occupy the input register once, before the loop guard.
    let mut setup = Vec::new();
    if h > 0
        && f.blocks[h - 1]
            .instructions
            .iter()
            .any(|r| r.branch.is_none() && !r.bytes.is_empty())
    {
        for r in 0..31 {
            if (protected | defined as u32) & (1 << r) != 0 {
                continue;
            }
            let mut uses = graph.ops.iter().filter(|&&(_, op, _)| match op {
                Op::Alu(_, a, b) => a == r || b == Some(r),
                Op::Load(a, _) => a == r,
                Op::Store(a, _, b, c) => [a, b, c].contains(&r),
            });
            if let Some(&(_, Op::Alu(w, _, None), id)) = uses.next()
                && w & 0xffc0_0000 == 0x9100_0000
                && uses.next().is_none()
                && !graph.x.contains(&id)
            {
                setup.push(w | ((r as u32) << 5) | r as u32);
                for (_, op, _) in &mut graph.ops {
                    let subst = |v: &mut usize| {
                        if *v == id {
                            *v = r
                        }
                    };
                    match op {
                        Op::Alu(_, a, b) => {
                            subst(a);
                            if let Some(x) = b {
                                subst(x)
                            }
                        }
                        Op::Load(a, _) => subst(a),
                        Op::Store(a, _, b, c) => {
                            subst(a);
                            subst(b);
                            subst(c)
                        }
                    }
                }
            }
        }
    }
    let mut result = graph.allocate(gprs & writable_gprs, live)?;
    if result.len() >= code.len() {
        return None;
    }
    if h > 0
        && cond.predicate
            == machine_code::FunctionFragmentConditionalBranchPredicate::U64GreaterOrEqualV1
        && let Some(slot) = f.blocks[h - 1]
            .instructions
            .iter_mut()
            .rev()
            .find(|row| row.branch.is_none() && !row.bytes.is_empty())
    {
        if let Some(init) = advance(&mut result, cmp, live, protected) {
            setup.extend(init)
        }
        slot.bytes
            .extend(setup.into_iter().flat_map(u32::to_le_bytes));
    } else if !setup.is_empty() {
        return None;
    }
    for ((b, i), _) in code {
        f.blocks[b].instructions[i].bytes.clear()
    }
    for ((b, i), w) in result {
        f.blocks[b].instructions[i]
            .bytes
            .extend_from_slice(&w.to_le_bytes())
    }
    Some(())
}

// Recognize paired affine addresses A[i] and A[(i+1) mod N]. The loop
// guard establishes i < N even for nonzero initial indices. Maintain the
// first address by induction, selecting the base at the wrap point.
fn advance(
    out: &mut Vec<(Location, u32)>,
    cmp: u32,
    live: u32,
    protected: u32,
) -> Option<Vec<u32>> {
    if cmp & 0xffc0_001f != 0xf100_001f {
        return None;
    }
    let limit = (cmp >> 10) & 4095;
    let index = (cmp >> 5) & 31;
    if !limit.is_power_of_two() || limit < 2 || index == 31 {
        return None;
    }
    let &[
        (_, inc),
        (_, mask),
        (_, scale),
        (_, addr),
        (_, next_scale),
        (_, next_addr),
        ..,
    ] = out.as_slice()
    else {
        return None;
    };
    let base = (addr >> 5) & 31;
    let ptr = addr & 31;
    let tmp = inc & 31;
    if live & (1 << index) == 0
        || base == 31
        || base == index
        || tmp == ptr
        || live & ((1 << tmp) | (1 << ptr)) != 0
        || [ptr, tmp].contains(&base)
    {
        return None;
    }
    let mul = (scale >> 10) & 63;
    let shift = (addr >> 10) & 63;
    if mul > 11 || shift > 11 {
        return None;
    }
    let stride = (1 + (1 << mul)) << shift;
    if stride > 4095 {
        return None;
    }
    let scale_op = |r, d| 0x8b00_0000u32 | (r << 16) | (mul << 10) | (r << 5) | d;
    let address = |r| 0x8b00_0000u32 | (r << 16) | (shift << 10) | (base << 5) | r;
    if inc != 0x9100_0400 | (index << 5) | tmp
        || mask != 0xd340_0000 | ((limit.trailing_zeros() - 1) << 10) | (tmp << 5) | tmp
        || scale != scale_op(index, ptr)
        || addr != address(ptr)
        || next_scale != scale_op(tmp, tmp)
        || next_addr != address(tmp)
    {
        return None;
    }
    if out.last()?.1 != 0x9100_0400 | (index << 5) | index {
        return None;
    }
    for &(_, w) in &out[6..out.len() - 1] {
        let d = decode_aarch64(w);
        if w & 0xffe0_fc00 == 0xcb20_4000 && ![ptr, base, index].contains(&(w & 31)) {
            continue;
        }
        if d.is_barrier || d.writes & ((1 << ptr) | (1 << base) | (1 << index)) != 0 {
            return None;
        }
    }
    out[0].1 = 0xf100_001f | ((limit - 1) << 10) | (index << 5);
    out[1].1 = 0x9100_0000 | (stride << 10) | (ptr << 5) | tmp;
    out[2].1 = 0x9a80_3000 | (base << 16) | (tmp << 5) | tmp;
    out.drain(3..6);
    out.push((
        out.last()?.0,
        0x9100_0000 | (stride << 10) | (ptr << 5) | ptr,
    ));
    let mut setup = vec![scale, addr];
    if protected & (1 << base) == 0
        && let Some(rebased) = bias(out, ptr, tmp, base, stride)
    {
        setup.push(rebased)
    }

    Some(setup)
}

// When the wrapping base is otherwise dead, bias it down one stride.
// The next record's loads can then use constant displacements directly.
fn bias(out: &mut Vec<(Location, u32)>, ptr: u32, tmp: u32, base: u32, stride: u32) -> Option<u32> {
    use crate::post_alloc_opt::aarch64::decode::match_signed_offset_pair_op;
    let mut patches = Vec::new();
    let mut active = true;
    for (i, &(_, w)) in out.iter().enumerate().skip(3) {
        if w & 0xffe0_fc00 == 0xcb20_4000 {
            if [w & 31, (w >> 5) & 31, (w >> 16) & 31].contains(&base) || active {
                return None;
            }
            continue;
        }
        let d = decode_aarch64(w);
        if d.is_barrier || (d.writes | d.reads) & (1 << base) != 0 {
            return None;
        }
        if !active {
            continue;
        }
        if d.reads & (1 << tmp) != 0 {
            let mem = match_signed_offset_pair_op(w)?;
            if !mem.is_load || mem.class != PairRegClass::X || mem.rn != tmp {
                return None;
            }
            patches.push((
                i,
                encode_ldp_stp(
                    true,
                    PairRegClass::X,
                    mem.rt1,
                    mem.rt2,
                    tmp,
                    mem.offset + i64::from(stride),
                )?,
            ))
        }
        active = d.writes & (1 << tmp) == 0;
    }
    if active || patches.is_empty() {
        return None;
    }
    for (i, w) in patches {
        out[i].1 = w
    }
    out[2].1 = 0x9a80_3000 | (base << 16) | (ptr << 5) | tmp;
    out.remove(1);
    Some(0xd100_0000 | (stride << 10) | (base << 5) | base)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn preserve_overlapping_word_writes() {
        let mut g = Graph {
            x: std::array::from_fn(|n| n),
            q: [None; 32],
            slots: vec![None; 4],
            ops: vec![],
            count: 32,
            loc: (0, 0),
        };
        assert_eq!(g.read(0), None);
        g.write(0, 1).unwrap();
        assert_eq!(g.read(0), Some(1));
        g.write(1, 2).unwrap();
        let packed = g.read(0).unwrap();
        let (op, lo, hi) = g.def(packed).unwrap();
        assert_eq!((op, hi), (0xaa00_8000, Some(2)));
        assert_eq!(g.def(lo), Some((0xd340_7c00, 1, None)));
        assert_eq!(g.read(1), Some(2));
        assert_eq!(g.read(2), None);
        assert!(g.vector(true, 0, 31, 0).is_none());
    }

    #[test]
    fn induction_requires_matching_mask_and_dead_temps() {
        let original: Vec<_> = [
            0x91000401, 0xd3401c21, 0x8b000402, 0x8b021062, 0x8b010421, 0x8b011061, 0x91000400,
        ]
        .into_iter()
        .map(|w| ((0, 0), w))
        .collect();
        let cmp = 0xf104001f;
        assert!(advance(&mut original.clone(), cmp, 1, 8).is_some());
        assert!(advance(&mut original.clone(), cmp, 3, 8).is_none());
        assert!(advance(&mut original.clone(), cmp, 5, 8).is_none());
        assert!(advance(&mut original.clone(), 0xf102001f, 1, 8).is_none());
        assert!(advance(&mut original.clone(), cmp + 1024, 1, 8).is_none());
    }

    #[test]
    fn lower_rejects_loop_body_fixup_or_misaligned_bytes_and_accepts_clean_loop() {
        use crate::post_alloc_opt::tests::make_row;
        use machine_code::{
            FrameUnwindPlan, FunctionFragmentBlockSpan, FunctionFragmentConditionalBranchEvidence,
            FunctionFragmentConditionalBranchPredicate, FunctionFragmentControlProvenance,
            FunctionFragmentImageAddressFixup, ImageAddressFields, OutgoingAbiFrameArea,
            ResolvedJumpEvidence, ReturnAddressFrameCustody, StackProbePlan,
        };
        use register_model::RegisterViewId;
        use selected_instructions::{
            MachineEncodedEffects, SelectedBlockId, SelectedImageAddressReference,
        };
        use semantic_vocabulary::{EdgeId, MachineId};

        let empty_effects = || MachineEncodedEffects::fallthrough_v1(Vec::new(), Vec::new());

        let build_loop = |attach_fixup: bool, add_trailing_byte: bool| {
            let mut next_inst = 0u32;
            let mut row = |bytes: Vec<u8>,
                           branch: Option<Branch>,
                           control: FunctionFragmentControlProvenance| {
                let mut r = make_row(next_inst, 0, bytes, control);
                r.branch = branch.map(Box::new);
                next_inst += 1;
                r
            };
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
                    predicate: FunctionFragmentConditionalBranchPredicate::U64GreaterOrEqualV1,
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
            // b[0]: preheader (elided fallthrough jump to b[1])
            // b[1]: CMP X0, #16; B.HS b[3]
            // b[2]: LDR Q0, [X1, #0]; STR Q0, [SP, #0]; LDR X2, [SP, #0];
            //       ADD X3, X2, #1; STR X3, [SP, #0]; LDR Q0, [SP, #0]; STR Q0, [X1, #0];
            //       ADD X0, X0, #1; B b[1]
            // b[3]: RET
            let cmp = 0xf100_401fu32.to_le_bytes().to_vec(); // CMP X0, #16
            let b_hs = 0x5400_0002u32.to_le_bytes().to_vec(); // B.HS
            let ldr_q0_x1 = 0x3dc0_0020u32.to_le_bytes().to_vec(); // LDR Q0, [X1, #0]
            let str_q0_sp = 0x3d80_03e0u32.to_le_bytes().to_vec(); // STR Q0, [SP, #0]
            let ldr_x2_sp = 0xf940_03e2u32.to_le_bytes().to_vec(); // LDR X2, [SP, #0]
            let mut add_x3 = 0x9100_0443u32.to_le_bytes().to_vec(); // ADD X3, X2, #1
            if add_trailing_byte {
                add_x3.push(0x00);
            }
            let str_x3_sp = 0xf900_03e3u32.to_le_bytes().to_vec(); // STR X3, [SP, #0]
            let ldr_q0_sp = 0x3dc0_03e0u32.to_le_bytes().to_vec(); // LDR Q0, [SP, #0]
            let str_q0_x1 = 0x3d80_0020u32.to_le_bytes().to_vec(); // STR Q0, [X1, #0]
            let add_x0 = 0x9100_0400u32.to_le_bytes().to_vec(); // ADD X0, X0, #1
            let b_loop = 0x1400_0000u32.to_le_bytes().to_vec();
            let ret = 0xd65f_03c0u32.to_le_bytes().to_vec();

            let mut add_x3_row = row(add_x3, None, FunctionFragmentControlProvenance::None);
            if attach_fixup {
                add_x3_row.image_address_fixup =
                    Some(Box::new(FunctionFragmentImageAddressFixup {
                        reference: SelectedImageAddressReference::RetainedEntryStorageStart,
                        fields: ImageAddressFields::Aarch64PageAddress {
                            page_patch_offset: 0,
                            page_offset_patch_offset: 0,
                        },
                    }));
            }

            let blocks = vec![
                FunctionFragmentBlockSpan {
                    block: SelectedBlockId(0),
                    offset: 0,
                    byte_count: 0,
                    instructions: vec![row(
                        Vec::new(),
                        jump_to(0, 1),
                        FunctionFragmentControlProvenance::None,
                    )],
                },
                FunctionFragmentBlockSpan {
                    block: SelectedBlockId(1),
                    offset: 0,
                    byte_count: 8,
                    instructions: vec![
                        row(cmp, None, FunctionFragmentControlProvenance::None),
                        row(b_hs, cond, FunctionFragmentControlProvenance::None),
                    ],
                },
                FunctionFragmentBlockSpan {
                    block: SelectedBlockId(2),
                    offset: 8,
                    byte_count: 36,
                    instructions: vec![
                        row(ldr_q0_x1, None, FunctionFragmentControlProvenance::None),
                        row(str_q0_sp, None, FunctionFragmentControlProvenance::None),
                        row(ldr_x2_sp, None, FunctionFragmentControlProvenance::None),
                        add_x3_row,
                        row(str_x3_sp, None, FunctionFragmentControlProvenance::None),
                        row(ldr_q0_sp, None, FunctionFragmentControlProvenance::None),
                        row(str_q0_x1, None, FunctionFragmentControlProvenance::None),
                        row(add_x0, None, FunctionFragmentControlProvenance::None),
                        row(
                            b_loop,
                            jump_to(2, 1),
                            FunctionFragmentControlProvenance::None,
                        ),
                    ],
                },
                FunctionFragmentBlockSpan {
                    block: SelectedBlockId(3),
                    offset: 44,
                    byte_count: 4,
                    instructions: vec![row(
                        ret,
                        None,
                        FunctionFragmentControlProvenance::Return {
                            psi_return_edge: EdgeId::new(1).unwrap(),
                        },
                    )],
                },
            ];
            FunctionFragment {
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: Default::default(),
                byte_count: 48,
                bytes: Vec::new(),
                blocks,
            }
        };

        let frame = FunctionTargetFrameLayout {
            machine: MachineId::new(1).unwrap(),
            contains_call: false,
            stack_pointer: RegisterViewId(0),
            pre_call_stack_alignment: 16,
            frame_size_bytes: 32,
            abi_stack_alignment_bytes: 16,
            red_zone_resident_bytes: 0,
            outgoing_abi_area: OutgoingAbiFrameArea {
                byte_size: 0,
                shadow_bytes: 0,
            },
            local_storage_slots: Vec::new(),
            stable_address_loans: Vec::new(),
            callee_save_slots: Vec::new(),
            return_address: ReturnAddressFrameCustody::CallerActivationStack {
                post_prologue_offset_bytes: 32,
                size_bytes: 8,
            },
            stack_probe: StackProbePlan {
                interval_bytes: 4096,
                touches: 0,
            },
            unwind: FrameUnwindPlan {
                restores: Vec::new(),
                released_bytes: 32,
                return_address: ReturnAddressFrameCustody::CallerActivationStack {
                    post_prologue_offset_bytes: 32,
                    size_bytes: 8,
                },
            },
            use_vex_xmm_saves: false,
        };
        let edges = SuccessorGraph::from_edges(&[&[1], &[3, 2], &[1], &[]]);
        let gprs = 0x0000_ffff;
        let vectors = 0x0000_00ff;

        // Positive control: clean local-record loop lowers successfully.
        let mut clean = build_loop(false, false);
        assert!(lower(&mut clean, &edges, &frame, gprs, vectors, gprs).is_some());

        // Negative: image_address_fixup on a loop-body instruction must block lowering.
        let mut with_fixup = build_loop(true, false);
        assert!(lower(&mut with_fixup, &edges, &frame, gprs, vectors, gprs).is_none());

        // Negative: non-4-byte-aligned instruction bytes must block lowering.
        let mut misaligned = build_loop(false, true);
        assert!(lower(&mut misaligned, &edges, &frame, gprs, vectors, gprs).is_none());
    }
}
