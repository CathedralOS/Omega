//! Edge-weight model for profile-guided basic-block layout:
//! - Empirical execution counts (`PgoBlockProfile` / `PgoProfile`), parsed from
//!   a deterministic text/JSON edge table or loaded via `OMEGA_PGO_PROFILE=<path>`.
//! - Static branch-weight priors (`FunctionBranchWeights::analyze`) when no
//!   empirical count covers an edge: loop back-edges and intra-loop edges are
//!   hot (`100`), normal fallthrough edges are warm (`10`), and edges into
//!   trap/abort/crash/unreachable/cold-conditional-call blocks are cold (`1`).

use machine_code::{
    FunctionFragment, FunctionFragmentBranchEvidence, FunctionFragmentControlProvenance,
};
use selected_instructions::SelectedBlockId;
use semantic_vocabulary::MachineId;
use std::collections::VecDeque;
use target_vocabulary::CallSiteOwner;

/// Static weight for loop back-edges and intra-loop hot body edges.
pub(crate) const WEIGHT_HOT: u64 = 100;
/// Static weight for ordinary warm edges.
pub(crate) const WEIGHT_WARM: u64 = 10;
/// Static weight for edges targeting cold blocks (traps, crashes, cold calls).
pub(crate) const WEIGHT_COLD: u64 = 1;

/// Environment variable pointing to an optional empirical PGO edge-count file.
pub(crate) const PGO_PROFILE_ENV_VAR: &str = "OMEGA_PGO_PROFILE";

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct PgoProfileParseError {
    pub line: usize,
    pub message: &'static str,
}

impl std::fmt::Display for PgoProfileParseError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "invalid PGO profile at line {}: {}",
            self.line, self.message
        )
    }
}

impl std::error::Error for PgoProfileParseError {}

/// Sorts key/value entries stably by key and keeps the last entry for any
/// duplicate key, matching `BTreeMap::insert` precedence without tree nodes.
fn finalize_sorted_last_wins<K: Ord, V>(entries: &mut Vec<(K, V)>) {
    if entries.len() <= 1 {
        return;
    }
    entries.sort_by(|a, b| a.0.cmp(&b.0));
    let mut write = 0usize;
    let len = entries.len();
    for read in 0..len {
        if read + 1 < len && entries[read].0 == entries[read + 1].0 {
            continue;
        }
        if write != read {
            entries.swap(write, read);
        }
        write += 1;
    }
    entries.truncate(write);
}

/// Empirical basic-block edge execution counts keyed by `(machine_id, src_block, dst_block)`.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub(crate) struct PgoBlockProfile {
    edges: Vec<((u64, u32, u32), u64)>,
}

/// Alias for [`PgoBlockProfile`].
pub(crate) type PgoProfile = PgoBlockProfile;

impl PgoBlockProfile {
    pub(crate) fn empty() -> Self {
        Self::default()
    }

    #[cfg(test)]
    pub(crate) fn is_empty(&self) -> bool {
        self.edges.is_empty()
    }

    #[cfg(test)]
    pub(crate) fn record_edge(
        &mut self,
        machine: MachineId,
        src: SelectedBlockId,
        dst: SelectedBlockId,
        count: u64,
    ) {
        let key = (machine.get(), src.0, dst.0);
        match self
            .edges
            .binary_search_by_key(&key, |&(entry_key, _)| entry_key)
        {
            Ok(pos) => self.edges[pos].1 = count,
            Err(pos) => self.edges.insert(pos, (key, count)),
        }
    }

    pub(crate) fn edge_count(
        &self,
        machine: MachineId,
        src: SelectedBlockId,
        dst: SelectedBlockId,
    ) -> Option<u64> {
        if self.edges.is_empty() {
            return None;
        }
        let key = (machine.get(), src.0, dst.0);
        self.edges
            .binary_search_by_key(&key, |&(entry_key, _)| entry_key)
            .ok()
            .map(|pos| self.edges[pos].1)
    }

    /// Load an empirical PGO profile from `OMEGA_PGO_PROFILE` when set.
    ///
    /// Returns an empty profile when the variable is unset or empty, or if the
    /// path cannot be read or parsed.
    pub(crate) fn from_env() -> Self {
        let Some(path) = std::env::var_os(PGO_PROFILE_ENV_VAR) else {
            return Self::empty();
        };
        if path.is_empty() {
            return Self::empty();
        }
        let Ok(contents) = std::fs::read_to_string(path) else {
            return Self::empty();
        };
        Self::parse(&contents).unwrap_or_else(|_| Self::empty())
    }

    /// Parse a deterministic edge-count table in either line-oriented format or JSON.
    ///
    /// Supported line formats (ignoring blank lines and `#` / `//` comments):
    /// - `<machine> <src> <dst> <count>` (whitespace or comma separated)
    /// - `<machine>:<src>-><dst>=<count>`
    /// - `machine=<m> src=<s> dst=<d> count=<c>`
    ///
    /// Supported JSON formats:
    /// - `[{"machine": 1, "src": 0, "dst": 2, "count": 1000}, ...]`
    /// - `{"edges": [{"machine": 1, "src": 0, "dst": 2, "count": 1000}, ...]}`
    pub(crate) fn parse(text: &str) -> Result<Self, PgoProfileParseError> {
        let trimmed = text.trim();
        if trimmed.is_empty() {
            return Ok(Self::empty());
        }
        if trimmed.starts_with('[') || trimmed.starts_with('{') {
            return parse_json_profile(trimmed);
        }
        let mut profile = Self::empty();
        for (idx, raw_line) in text.lines().enumerate() {
            let line_no = idx + 1;
            let line = strip_comment(raw_line).trim();
            if line.is_empty() {
                continue;
            }
            let (machine, src, dst, count) = parse_text_record(line, line_no)?;
            profile.edges.push(((machine, src, dst), count));
        }
        finalize_sorted_last_wins(&mut profile.edges);
        Ok(profile)
    }
}

fn strip_comment(line: &str) -> &str {
    let hash = line.find('#').unwrap_or(line.len());
    let slash = line.find("//").unwrap_or(line.len());
    &line[..hash.min(slash)]
}

fn parse_text_record(
    line: &str,
    line_no: usize,
) -> Result<(u64, u32, u32, u64), PgoProfileParseError> {
    let err = |message| PgoProfileParseError {
        line: line_no,
        message,
    };

    // Format: `<machine>:<src>-><dst>=<count>`
    if let Some((lhs, count_str)) = line.split_once('=')
        && let Some((machine_str, edge_str)) = lhs.split_once(':')
        && let Some((src_str, dst_str)) = edge_str.split_once("->")
    {
        let machine = machine_str
            .trim()
            .parse::<u64>()
            .map_err(|_| err("invalid machine id"))?;
        let src = src_str
            .trim()
            .parse::<u32>()
            .map_err(|_| err("invalid source block id"))?;
        let dst = dst_str
            .trim()
            .parse::<u32>()
            .map_err(|_| err("invalid destination block id"))?;
        let count = count_str
            .trim()
            .parse::<u64>()
            .map_err(|_| err("invalid edge count"))?;
        return Ok((machine, src, dst, count));
    }

    // Format: `machine=<m> src=<s> dst=<d> count=<c>`
    if line.contains('=') {
        let mut machine = None;
        let mut src = None;
        let mut dst = None;
        let mut count = None;
        for token in line.split(|c: char| c.is_whitespace() || c == ',') {
            if token.is_empty() {
                continue;
            }
            let (key, val) = token
                .split_once('=')
                .ok_or_else(|| err("expected key=value token"))?;
            match key.trim() {
                "machine" | "machine_id" => {
                    machine = Some(
                        val.trim()
                            .parse::<u64>()
                            .map_err(|_| err("invalid machine id"))?,
                    );
                }
                "src" | "src_block" => {
                    src = Some(
                        val.trim()
                            .parse::<u32>()
                            .map_err(|_| err("invalid source block id"))?,
                    );
                }
                "dst" | "dst_block" => {
                    dst = Some(
                        val.trim()
                            .parse::<u32>()
                            .map_err(|_| err("invalid destination block id"))?,
                    );
                }
                "count" | "weight" => {
                    count = Some(
                        val.trim()
                            .parse::<u64>()
                            .map_err(|_| err("invalid edge count"))?,
                    );
                }
                _ => return Err(err("unknown key in profile record")),
            }
        }
        return Ok((
            machine.ok_or_else(|| err("missing machine field"))?,
            src.ok_or_else(|| err("missing src field"))?,
            dst.ok_or_else(|| err("missing dst field"))?,
            count.ok_or_else(|| err("missing count field"))?,
        ));
    }

    // Format: `<machine> <src> <dst> <count>` (whitespace or comma separated)
    let parts: Vec<&str> = line
        .split(|c: char| c.is_whitespace() || c == ',')
        .filter(|s| !s.is_empty())
        .collect();
    if parts.len() != 4 {
        return Err(err("expected 4 fields: <machine> <src> <dst> <count>"));
    }
    let machine = parts[0]
        .parse::<u64>()
        .map_err(|_| err("invalid machine id"))?;
    let src = parts[1]
        .parse::<u32>()
        .map_err(|_| err("invalid source block id"))?;
    let dst = parts[2]
        .parse::<u32>()
        .map_err(|_| err("invalid destination block id"))?;
    let count = parts[3]
        .parse::<u64>()
        .map_err(|_| err("invalid edge count"))?;
    Ok((machine, src, dst, count))
}

fn parse_json_profile(text: &str) -> Result<PgoBlockProfile, PgoProfileParseError> {
    let err = |message| PgoProfileParseError { line: 1, message };
    let bytes = text.as_bytes();
    let mut pos = 0usize;
    let skip_ws = |pos: &mut usize| {
        while *pos < bytes.len() && bytes[*pos].is_ascii_whitespace() {
            *pos += 1;
        }
    };
    let expect_byte = |pos: &mut usize, expected: u8| -> Result<(), PgoProfileParseError> {
        skip_ws(pos);
        if bytes.get(*pos) == Some(&expected) {
            *pos += 1;
            Ok(())
        } else {
            Err(err("unexpected JSON token"))
        }
    };
    let parse_string = |pos: &mut usize| -> Result<&str, PgoProfileParseError> {
        expect_byte(pos, b'"')?;
        let start = *pos;
        while *pos < bytes.len() && bytes[*pos] != b'"' {
            if bytes[*pos] == b'\\' {
                return Err(err("escaped strings are not supported in PGO JSON"));
            }
            *pos += 1;
        }
        if *pos >= bytes.len() {
            return Err(err("unterminated JSON string"));
        }
        let s = &text[start..*pos];
        *pos += 1;
        Ok(s)
    };
    let parse_u64 = |pos: &mut usize| -> Result<u64, PgoProfileParseError> {
        skip_ws(pos);
        let start = *pos;
        while *pos < bytes.len() && bytes[*pos].is_ascii_digit() {
            *pos += 1;
        }
        if *pos == start {
            return Err(err("expected unsigned integer in JSON"));
        }
        text[start..*pos]
            .parse::<u64>()
            .map_err(|_| err("integer overflow in JSON"))
    };

    skip_ws(&mut pos);
    let wrapped = bytes.get(pos) == Some(&b'{');
    if wrapped {
        pos += 1;
        let key = parse_string(&mut pos)?;
        if key != "edges" {
            return Err(err("expected top-level \"edges\" key"));
        }
        expect_byte(&mut pos, b':')?;
    }
    expect_byte(&mut pos, b'[')?;
    let mut profile = PgoBlockProfile::empty();
    skip_ws(&mut pos);
    if bytes.get(pos) != Some(&b']') {
        loop {
            expect_byte(&mut pos, b'{')?;
            let mut machine = None;
            let mut src = None;
            let mut dst = None;
            let mut count = None;
            skip_ws(&mut pos);
            if bytes.get(pos) != Some(&b'}') {
                loop {
                    let key = parse_string(&mut pos)?;
                    expect_byte(&mut pos, b':')?;
                    let val = parse_u64(&mut pos)?;
                    match key {
                        "machine" | "machine_id" => machine = Some(val),
                        "src" | "src_block" => {
                            src = Some(
                                u32::try_from(val).map_err(|_| err("src block id out of range"))?,
                            );
                        }
                        "dst" | "dst_block" => {
                            dst = Some(
                                u32::try_from(val).map_err(|_| err("dst block id out of range"))?,
                            );
                        }
                        "count" | "weight" => count = Some(val),
                        _ => return Err(err("unknown JSON field in edge object")),
                    }
                    skip_ws(&mut pos);
                    if bytes.get(pos) == Some(&b',') {
                        pos += 1;
                    } else {
                        break;
                    }
                }
            }
            expect_byte(&mut pos, b'}')?;
            let m = machine.ok_or_else(|| err("missing \"machine\" field"))?;
            let s = src.ok_or_else(|| err("missing \"src\" field"))?;
            let d = dst.ok_or_else(|| err("missing \"dst\" field"))?;
            let c = count.ok_or_else(|| err("missing \"count\" field"))?;
            profile.edges.push(((m, s, d), c));
            skip_ws(&mut pos);
            if bytes.get(pos) == Some(&b',') {
                pos += 1;
            } else {
                break;
            }
        }
    }
    expect_byte(&mut pos, b']')?;
    if wrapped {
        expect_byte(&mut pos, b'}')?;
    }
    skip_ws(&mut pos);
    if pos != bytes.len() {
        return Err(err("trailing characters after JSON profile"));
    }
    finalize_sorted_last_wins(&mut profile.edges);
    Ok(profile)
}

/// Resolved per-block coldness and per-edge execution weights for one function.
#[derive(Debug, Clone)]
pub(crate) struct FunctionBranchWeights {
    pub(crate) is_cold: Vec<bool>,
    pub(crate) in_loop: Vec<bool>,
    /// Directed CFG edges `(src_idx, dst_idx) -> weight`, sorted by key.
    edge_weights: Vec<((usize, usize), u64)>,
}

impl FunctionBranchWeights {
    pub(crate) fn edge_weight(&self, src: usize, dst: usize) -> u64 {
        self.edge_weights
            .binary_search_by_key(&(src, dst), |&(edge, _)| edge)
            .ok()
            .map_or(WEIGHT_WARM, |pos| self.edge_weights[pos].1)
    }

    pub(crate) fn analyze(fragment: &FunctionFragment, profile: &PgoProfile) -> Self {
        let count = fragment.blocks.len();
        let mut block_index: Vec<(SelectedBlockId, usize)> = fragment
            .blocks
            .iter()
            .enumerate()
            .map(|(idx, block)| (block.block, idx))
            .collect();
        block_index.sort_unstable_by_key(|(id, _)| *id);
        let index_of = |id: SelectedBlockId| -> Option<usize> {
            block_index
                .binary_search_by_key(&id, |(bid, _)| *bid)
                .ok()
                .map(|pos| block_index[pos].1)
        };

        let mut succs: Vec<Vec<usize>> = vec![Vec::new(); count];
        let mut preds: Vec<Vec<usize>> = vec![Vec::new(); count];
        let mut cond_arms: Vec<Option<(usize, usize)>> = vec![None; count];
        let mut has_call = vec![false; count];
        let mut has_return = vec![false; count];
        let mut directly_cold = vec![false; count];

        for (src, block) in fragment.blocks.iter().enumerate() {
            for row in &block.instructions {
                if is_cold_control(&row.control) {
                    directly_cold[src] = true;
                }
                if is_call_control(&row.control) {
                    has_call[src] = true;
                }
                if matches!(
                    row.control,
                    FunctionFragmentControlProvenance::Return { .. }
                        | FunctionFragmentControlProvenance::TailCall { .. }
                ) {
                    has_return[src] = true;
                }
                if let Some(branch) = row.branch.as_deref() {
                    match branch {
                        FunctionFragmentBranchEvidence::Jump(jump) => {
                            if let Some(dst) = index_of(jump.target_block) {
                                succs[src].push(dst);
                                preds[dst].push(src);
                            }
                        }
                        FunctionFragmentBranchEvidence::Conditional(cond) => {
                            let taken = index_of(cond.when_taken_block);
                            let fall = index_of(cond.when_fallthrough_block);
                            if let Some(t) = taken {
                                succs[src].push(t);
                                preds[t].push(src);
                            }
                            if let Some(f) = fall {
                                succs[src].push(f);
                                preds[f].push(src);
                            }
                            if let (Some(t), Some(f)) = (taken, fall) {
                                cond_arms[src] = Some((t, f));
                            }
                        }
                    }
                }
            }
        }
        // Entry block is never cold.
        if count > 0 {
            directly_cold[0] = false;
        }

        // Static cold classification:
        // 1. Direct trap/crash/abort/cleanup/no-normal-invoke blocks.
        // 2. Conditional-only call blocks whose sibling arm is non-call and non-cold
        //    (e.g., `if nb < 16 { refill(); }` in bitstreams / codecs).
        let mut is_cold = directly_cold.clone();
        for blk in 1..count {
            if is_cold[blk] || !has_call[blk] || has_return[blk] || preds[blk].is_empty() {
                continue;
            }
            let only_cold_call_pred = preds[blk].iter().all(|&p| {
                let Some((t, f)) = cond_arms[p] else {
                    return false;
                };
                let sibling = if t == blk { f } else { t };
                sibling != blk && !has_call[sibling] && !directly_cold[sibling]
            });
            if only_cold_call_pred {
                is_cold[blk] = true;
            }
        }

        // Backward fixed-point: a non-entry block whose every successor is cold is also cold.
        loop {
            let mut changed = false;
            for blk in 1..count {
                if !is_cold[blk] && !succs[blk].is_empty() && succs[blk].iter().all(|&s| is_cold[s])
                {
                    is_cold[blk] = true;
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }

        // Loop back-edge & natural loop-body detection via DFS from entry (block 0).
        let mut state = vec![0u8; count]; // 0 = unvisited, 1 = on stack, 2 = done
        let mut back_edges: Vec<(usize, usize)> = Vec::new();
        if count > 0 {
            let mut stack: Vec<(usize, usize)> = vec![(0, 0)];
            state[0] = 1;
            while let Some((u, edge_idx)) = stack.pop() {
                if edge_idx < succs[u].len() {
                    stack.push((u, edge_idx + 1));
                    let v = succs[u][edge_idx];
                    match state[v] {
                        0 => {
                            state[v] = 1;
                            stack.push((v, 0));
                        }
                        1 => {
                            back_edges.push((u, v));
                        }
                        _ => {}
                    }
                } else {
                    state[u] = 2;
                }
            }
        }

        let mut in_loop = vec![false; count];
        for &(tail, header) in &back_edges {
            in_loop[header] = true;
            if !in_loop[tail] {
                in_loop[tail] = true;
                let mut queue = VecDeque::new();
                queue.push_back(tail);
                while let Some(curr) = queue.pop_front() {
                    for &p in &preds[curr] {
                        if !in_loop[p] && p != header {
                            in_loop[p] = true;
                            queue.push_back(p);
                        }
                    }
                }
            }
        }

        // Assign edge weights (empirical profile overrides static priors).
        let mut edge_weights = Vec::with_capacity(count * 2);
        let mut empirical_in_sum: Vec<Option<u64>> = vec![None; count];
        for (src, dsts) in succs.iter().enumerate() {
            let src_id = fragment.blocks[src].block;
            for &dst in dsts {
                let dst_id = fragment.blocks[dst].block;
                let weight = if let Some(emp) = profile.edge_count(fragment.machine, src_id, dst_id)
                {
                    let slot = empirical_in_sum[dst].get_or_insert(0);
                    *slot = slot.saturating_add(emp);
                    emp
                } else if is_cold[dst] {
                    WEIGHT_COLD
                } else if back_edges.contains(&(src, dst)) || (in_loop[src] && in_loop[dst]) {
                    WEIGHT_HOT
                } else {
                    WEIGHT_WARM
                };
                edge_weights.push(((src, dst), weight));
            }
        }
        finalize_sorted_last_wins(&mut edge_weights);

        // Empirical profile overrides static coldness when edge counts cover a branch.
        for blk in 1..count {
            if let Some(in_sum) = empirical_in_sum[blk] {
                if in_sum > 0 {
                    is_cold[blk] = false;
                } else {
                    // Explicitly zero empirical count on a profiled block marks it cold.
                    is_cold[blk] = true;
                }
            }
        }

        Self {
            is_cold,
            in_loop,
            edge_weights,
        }
    }
}

fn is_cold_control(control: &FunctionFragmentControlProvenance) -> bool {
    matches!(
        control,
        FunctionFragmentControlProvenance::OperationTrap { .. }
            | FunctionFragmentControlProvenance::Crash { .. }
            | FunctionFragmentControlProvenance::EliminateEmpty { .. }
            | FunctionFragmentControlProvenance::HostedExitProcess { .. }
            | FunctionFragmentControlProvenance::PrivilegeExit { .. }
            | FunctionFragmentControlProvenance::InternalCall {
                owner: CallSiteOwner::InvokeNoNormal(_) | CallSiteOwner::CleanupAction { .. },
                ..
            }
    )
}

fn is_call_control(control: &FunctionFragmentControlProvenance) -> bool {
    matches!(
        control,
        FunctionFragmentControlProvenance::InternalCall { .. }
            | FunctionFragmentControlProvenance::NormalizedForeignCall { .. }
    )
}
