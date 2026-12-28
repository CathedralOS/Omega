// Empirical PGO edge-count profile parsing (`OMEGA_PGO_PROFILE`) and static loop/cold branch-weight analysis for `pgo_layout`.

use machine_code::{
    FunctionFragment, FunctionFragmentBranchEvidence, FunctionFragmentControlProvenance,
};
use selected_instructions::SelectedBlockId;
use semantic_vocabulary::MachineId;
use target_vocabulary::CallSiteOwner;

/// Static weight for loop back-edges and intra-loop hot body edges.
pub(crate) const WEIGHT_HOT: u64 = 100;
/// Static weight for ordinary warm edges.
pub(crate) const WEIGHT_WARM: u64 = 10;
/// Static weight for edges targeting cold blocks (traps, crashes, aborts, cleanups).
pub(crate) const WEIGHT_COLD: u64 = 1;

/// Environment variable pointing to an optional empirical PGO edge-count file.
pub(crate) const PGO_PROFILE_ENV_VAR: &str = "OMEGA_PGO_PROFILE";

/// Maximum empirical PGO profile file size accepted from `OMEGA_PGO_PROFILE` (64 MiB).
const MAX_PGO_PROFILE_BYTES: u64 = 64 * 1024 * 1024;

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct PgoProfileParseError {
    pub line: usize,
    pub message: &'static str,
}

impl std::fmt::Display for PgoProfileParseError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            formatter,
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
    if !entries.is_sorted_by_key(|(key, _)| key) {
        entries.sort_by(|left, right| left.0.cmp(&right.0));
    }
    let mut write = 0usize;
    let entry_count = entries.len();
    for read in 0..entry_count {
        if read + 1 < entry_count && entries[read].0 == entries[read + 1].0 {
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

    pub(crate) fn is_empty(&self) -> bool {
        self.edges.is_empty()
    }

    #[cfg(test)]
    pub(crate) fn record_edge(
        &mut self,
        machine: MachineId,
        source: SelectedBlockId,
        destination: SelectedBlockId,
        count: u64,
    ) {
        let key = (machine.get(), source.0, destination.0);
        if let Some((last_key, last_count)) = self.edges.last_mut() {
            if key > *last_key {
                self.edges.push((key, count));
                return;
            }
            if key == *last_key {
                *last_count = count;
                return;
            }
        } else {
            self.edges.push((key, count));
            return;
        }
        match self
            .edges
            .binary_search_by_key(&key, |&(entry_key, _)| entry_key)
        {
            Ok(position) => self.edges[position].1 = count,
            Err(position) => self.edges.insert(position, (key, count)),
        }
    }

    pub(crate) fn edge_count(
        &self,
        machine: MachineId,
        source: SelectedBlockId,
        destination: SelectedBlockId,
    ) -> Option<u64> {
        if self.edges.is_empty() {
            return None;
        }
        let key = (machine.get(), source.0, destination.0);
        self.edges
            .binary_search_by_key(&key, |&(entry_key, _)| entry_key)
            .ok()
            .map(|position| self.edges[position].1)
    }

    /// Load an empirical PGO profile from `OMEGA_PGO_PROFILE` when set.
    ///
    /// Returns an empty profile when the variable is unset or empty, or if the
    /// path is not a regular file within the size limit or cannot be parsed.
    pub(crate) fn from_env() -> Self {
        let Some(path) = std::env::var_os(PGO_PROFILE_ENV_VAR) else {
            return Self::empty();
        };
        if path.is_empty() {
            return Self::empty();
        }
        let Some(contents) =
            read_bounded_profile_file(std::path::Path::new(&path), MAX_PGO_PROFILE_BYTES)
        else {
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
        for (line_index, raw_line) in text.lines().enumerate() {
            let line_no = line_index + 1;
            let line = strip_comment(raw_line).trim();
            if line.is_empty() {
                continue;
            }
            let (machine, source, destination, count) = parse_text_record(line, line_no)?;
            profile.edges.push(((machine, source, destination), count));
        }
        finalize_sorted_last_wins(&mut profile.edges);
        Ok(profile)
    }
}

fn read_bounded_profile_file(path: &std::path::Path, max_bytes: u64) -> Option<String> {
    use std::io::Read;

    // Stat before opening so special files (FIFOs, devices, sockets, directories)
    // are rejected without blocking in `open`.
    let pre_meta = std::fs::metadata(path).ok()?;
    if !pre_meta.is_file() || pre_meta.len() > max_bytes {
        return None;
    }
    let file = std::fs::File::open(path).ok()?;
    let open_meta = file.metadata().ok()?;
    if !open_meta.is_file() || open_meta.len() > max_bytes {
        return None;
    }
    let cap = usize::try_from(open_meta.len().min(max_bytes)).ok()?;
    let mut bytes = Vec::with_capacity(cap);
    let mut reader = file.take(max_bytes.saturating_add(1));
    let mut chunk = [0u8; 8192];
    loop {
        match reader.read(&mut chunk) {
            Ok(0) => break,
            Ok(count) => {
                if bytes.len().saturating_add(count) as u64 > max_bytes {
                    return None;
                }
                bytes.extend_from_slice(&chunk[..count]);
            }
            Err(error) if error.kind() == std::io::ErrorKind::Interrupted => continue,
            Err(_) => return None,
        }
    }
    String::from_utf8(bytes).ok()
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
    let make_error = |message| PgoProfileParseError {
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
            .map_err(|_| make_error("invalid machine id"))?;
        let source = src_str
            .trim()
            .parse::<u32>()
            .map_err(|_| make_error("invalid source block id"))?;
        let destination = dst_str
            .trim()
            .parse::<u32>()
            .map_err(|_| make_error("invalid destination block id"))?;
        let count = count_str
            .trim()
            .parse::<u64>()
            .map_err(|_| make_error("invalid edge count"))?;
        return Ok((machine, source, destination, count));
    }

    // Format: `machine=<m> src=<s> dst=<d> count=<c>`
    if line.contains('=') {
        let mut machine = None;
        let mut source = None;
        let mut destination = None;
        let mut count = None;
        for token in line.split(|character: char| character.is_whitespace() || character == ',') {
            if token.is_empty() {
                continue;
            }
            let (key, value) = token
                .split_once('=')
                .ok_or_else(|| make_error("expected key=value token"))?;
            match key.trim() {
                "machine" | "machine_id" => {
                    machine = Some(
                        value
                            .trim()
                            .parse::<u64>()
                            .map_err(|_| make_error("invalid machine id"))?,
                    );
                }
                "src" | "src_block" => {
                    source = Some(
                        value
                            .trim()
                            .parse::<u32>()
                            .map_err(|_| make_error("invalid source block id"))?,
                    );
                }
                "dst" | "dst_block" => {
                    destination = Some(
                        value
                            .trim()
                            .parse::<u32>()
                            .map_err(|_| make_error("invalid destination block id"))?,
                    );
                }
                "count" | "weight" => {
                    count = Some(
                        value
                            .trim()
                            .parse::<u64>()
                            .map_err(|_| make_error("invalid edge count"))?,
                    );
                }
                _ => return Err(make_error("unknown key in profile record")),
            }
        }
        return Ok((
            machine.ok_or_else(|| make_error("missing machine field"))?,
            source.ok_or_else(|| make_error("missing src field"))?,
            destination.ok_or_else(|| make_error("missing dst field"))?,
            count.ok_or_else(|| make_error("missing count field"))?,
        ));
    }

    // Format: `<machine> <src> <dst> <count>` (whitespace or comma separated)
    let mut parts = line
        .split(|character: char| character.is_whitespace() || character == ',')
        .filter(|part| !part.is_empty());
    let (Some(machine_str), Some(src_str), Some(dst_str), Some(count_str), None) = (
        parts.next(),
        parts.next(),
        parts.next(),
        parts.next(),
        parts.next(),
    ) else {
        return Err(make_error(
            "expected 4 fields: <machine> <src> <dst> <count>",
        ));
    };
    let machine = machine_str
        .parse::<u64>()
        .map_err(|_| make_error("invalid machine id"))?;
    let source = src_str
        .parse::<u32>()
        .map_err(|_| make_error("invalid source block id"))?;
    let destination = dst_str
        .parse::<u32>()
        .map_err(|_| make_error("invalid destination block id"))?;
    let count = count_str
        .parse::<u64>()
        .map_err(|_| make_error("invalid edge count"))?;
    Ok((machine, source, destination, count))
}

fn parse_json_profile(text: &str) -> Result<PgoBlockProfile, PgoProfileParseError> {
    let make_error = |message| PgoProfileParseError { line: 1, message };
    let bytes = text.as_bytes();
    let mut position = 0usize;
    let skip_ws = |position: &mut usize| {
        while *position < bytes.len() && bytes[*position].is_ascii_whitespace() {
            *position += 1;
        }
    };
    let expect_byte = |position: &mut usize, expected: u8| -> Result<(), PgoProfileParseError> {
        skip_ws(position);
        if bytes.get(*position) == Some(&expected) {
            *position += 1;
            Ok(())
        } else {
            Err(make_error("unexpected JSON token"))
        }
    };
    let parse_string = |position: &mut usize| -> Result<&str, PgoProfileParseError> {
        expect_byte(position, b'"')?;
        let start = *position;
        while *position < bytes.len() && bytes[*position] != b'"' {
            if bytes[*position] == b'\\' {
                return Err(make_error("escaped strings are not supported in PGO JSON"));
            }
            *position += 1;
        }
        if *position >= bytes.len() {
            return Err(make_error("unterminated JSON string"));
        }
        let parsed = &text[start..*position];
        *position += 1;
        Ok(parsed)
    };
    let parse_u64 = |position: &mut usize| -> Result<u64, PgoProfileParseError> {
        skip_ws(position);
        let start = *position;
        while *position < bytes.len() && bytes[*position].is_ascii_digit() {
            *position += 1;
        }
        if *position == start {
            return Err(make_error("expected unsigned integer in JSON"));
        }
        text[start..*position]
            .parse::<u64>()
            .map_err(|_| make_error("integer overflow in JSON"))
    };

    skip_ws(&mut position);
    let wrapped = bytes.get(position) == Some(&b'{');
    if wrapped {
        position += 1;
        let key = parse_string(&mut position)?;
        if key != "edges" {
            return Err(make_error("expected top-level \"edges\" key"));
        }
        expect_byte(&mut position, b':')?;
    }
    expect_byte(&mut position, b'[')?;
    let mut profile = PgoBlockProfile::empty();
    skip_ws(&mut position);
    if bytes.get(position) != Some(&b']') {
        loop {
            expect_byte(&mut position, b'{')?;
            let mut machine = None;
            let mut source = None;
            let mut destination = None;
            let mut count = None;
            skip_ws(&mut position);
            if bytes.get(position) != Some(&b'}') {
                loop {
                    let key = parse_string(&mut position)?;
                    expect_byte(&mut position, b':')?;
                    let value = parse_u64(&mut position)?;
                    match key {
                        "machine" | "machine_id" => machine = Some(value),
                        "src" | "src_block" => {
                            source = Some(
                                u32::try_from(value)
                                    .map_err(|_| make_error("src block id out of range"))?,
                            );
                        }
                        "dst" | "dst_block" => {
                            destination = Some(
                                u32::try_from(value)
                                    .map_err(|_| make_error("dst block id out of range"))?,
                            );
                        }
                        "count" | "weight" => count = Some(value),
                        _ => return Err(make_error("unknown JSON field in edge object")),
                    }
                    skip_ws(&mut position);
                    if bytes.get(position) == Some(&b',') {
                        position += 1;
                    } else {
                        break;
                    }
                }
            }
            expect_byte(&mut position, b'}')?;
            let machine_id = machine.ok_or_else(|| make_error("missing \"machine\" field"))?;
            let source_block = source.ok_or_else(|| make_error("missing \"src\" field"))?;
            let destination_block =
                destination.ok_or_else(|| make_error("missing \"dst\" field"))?;
            let edge_count = count.ok_or_else(|| make_error("missing \"count\" field"))?;
            profile
                .edges
                .push(((machine_id, source_block, destination_block), edge_count));
            skip_ws(&mut position);
            if bytes.get(position) == Some(&b',') {
                position += 1;
            } else {
                break;
            }
        }
    }
    expect_byte(&mut position, b']')?;
    if wrapped {
        expect_byte(&mut position, b'}')?;
    }
    skip_ws(&mut position);
    if position != bytes.len() {
        return Err(make_error("trailing characters after JSON profile"));
    }
    finalize_sorted_last_wins(&mut profile.edges);
    Ok(profile)
}

/// Storage for resolved CFG edge weights.
///
/// When no empirical profile is active (`Static`), edge weights are computed in
/// O(1) directly from `is_cold` and `in_loop` without allocating, sorting, or
/// binary-searching a per-edge vector.
#[derive(Debug, Clone, Default)]
enum EdgeWeightTable {
    #[default]
    Empty,
    Static,
    Empirical(Vec<((u32, u32), u64)>),
}

/// Resolved per-block coldness and per-edge execution weights for one function.
#[derive(Debug, Clone, Default)]
pub(crate) struct FunctionBranchWeights {
    pub(crate) is_cold: Vec<bool>, // Indexed by block position; entry block (0) is never cold.
    pub(crate) in_loop: Vec<bool>, // Indexed by block position; true for natural loop headers and bodies.
    edge_weights: EdgeWeightTable, // `Static` avoids per-edge allocation when no empirical profile is active.
}

impl FunctionBranchWeights {
    pub(super) fn buffer_bytes(&self) -> usize {
        let edges = match &self.edge_weights {
            EdgeWeightTable::Empty | EdgeWeightTable::Static => 0,
            EdgeWeightTable::Empirical(rows) => rows.capacity() * size_of::<((u32, u32), u64)>(),
        };
        edges + self.is_cold.capacity() + self.in_loop.capacity()
    }
}

const MAX_SAMPLED_WEIGHT: u32 = 1_000_000;
const UNPROFILED_SAMPLED_WEIGHT: u32 = u32::MAX;
const EMPIRICAL_UNPROFILED: u8 = 0;
const EMPIRICAL_ZERO: u8 = 1;
const EMPIRICAL_NONZERO: u8 = 2;

impl FunctionBranchWeights {
    // Use sampled incoming counts where present. Keep the existing layout
    // priors for unprofiled blocks. Bound counts so aggregate cost fits u64.
    pub(crate) fn frequencies(
        &self,
        fragment: &FunctionFragment,
        profile: &PgoProfile,
    ) -> Vec<u64> {
        let mut weights: Vec<_> = (0..fragment.blocks.len())
            .map(|block_index| {
                if self.is_cold[block_index] {
                    WEIGHT_COLD
                } else if self.in_loop[block_index] {
                    WEIGHT_HOT
                } else {
                    WEIGHT_WARM
                }
            })
            .collect();
        if !profile.is_empty()
            && let EdgeWeightTable::Empirical(edges) = &self.edge_weights
        {
            let mut sampled = vec![UNPROFILED_SAMPLED_WEIGHT; weights.len()];
            for &((source, destination), _) in edges {
                if let Some(sample_count) = profile.edge_count(
                    fragment.machine,
                    fragment.blocks[source as usize].block,
                    fragment.blocks[destination as usize].block,
                ) {
                    let add = sample_count.min(u64::from(MAX_SAMPLED_WEIGHT)) as u32;
                    let slot = &mut sampled[destination as usize];
                    *slot = if *slot == UNPROFILED_SAMPLED_WEIGHT {
                        add
                    } else {
                        slot.saturating_add(add).min(MAX_SAMPLED_WEIGHT)
                    };
                }
            }
            for (weight, count) in weights.iter_mut().zip(sampled) {
                if count != UNPROFILED_SAMPLED_WEIGHT {
                    *weight = u64::from(count);
                }
            }
        }
        weights
    }

    #[inline]
    pub(crate) fn edge_weight(&self, source: usize, destination: usize) -> u64 {
        match &self.edge_weights {
            EdgeWeightTable::Empty => WEIGHT_WARM,
            EdgeWeightTable::Static => {
                if source >= self.in_loop.len() || destination >= self.is_cold.len() {
                    return WEIGHT_WARM;
                }
                if self.is_cold[destination] {
                    WEIGHT_COLD
                } else if self.in_loop[source] && self.in_loop[destination] {
                    WEIGHT_HOT
                } else {
                    WEIGHT_WARM
                }
            }
            EdgeWeightTable::Empirical(edges) => {
                let (Ok(source), Ok(destination)) =
                    (u32::try_from(source), u32::try_from(destination))
                else {
                    return WEIGHT_WARM;
                };
                edges
                    .binary_search_by_key(&(source, destination), |&(edge, _)| edge)
                    .ok()
                    .map_or(WEIGHT_WARM, |position| edges[position].1)
            }
        }
    }

    pub(crate) fn analyze(fragment: &FunctionFragment, profile: &PgoProfile) -> Self {
        let mut weights = Self::default();
        weights.analyze_into(fragment, profile);
        weights
    }

    pub(crate) fn analyze_into(&mut self, fragment: &FunctionFragment, profile: &PgoProfile) {
        let count = fragment.blocks.len();
        self.is_cold.clear();
        self.is_cold.resize(count, false);
        self.in_loop.clear();
        self.in_loop.resize(count, false);
        if count == 0 || count >= u32::MAX as usize {
            self.edge_weights = EdgeWeightTable::Empty;
            return;
        }
        let blocks_sorted = fragment.blocks.is_sorted_by_key(|block| block.block);
        let block_index: Vec<(SelectedBlockId, u32)> = if blocks_sorted {
            Vec::new()
        } else {
            let mut positions: Vec<(SelectedBlockId, u32)> = fragment
                .blocks
                .iter()
                .enumerate()
                .map(|(block_pos, block)| (block.block, block_pos as u32))
                .collect();
            positions.sort_unstable_by_key(|(id, _)| *id);
            positions
        };
        let index_of = |id: SelectedBlockId| -> Option<u32> {
            if blocks_sorted {
                let direct = id.0 as usize;
                if fragment
                    .blocks
                    .get(direct)
                    .is_some_and(|block| block.block == id)
                {
                    return Some(direct as u32);
                }
                fragment
                    .blocks
                    .binary_search_by_key(&id, |block| block.block)
                    .ok()
                    .map(|position| position as u32)
            } else {
                block_index
                    .binary_search_by_key(&id, |(block_id, _)| *block_id)
                    .ok()
                    .map(|position| block_index[position].1)
            }
        };

        let mut succ_offsets: Vec<u32> = Vec::with_capacity(count + 1);
        succ_offsets.push(0);
        let mut succ_targets: Vec<u32> = Vec::with_capacity(count.saturating_mul(2));
        let mut any_directly_cold = false;

        for (source, block) in fragment.blocks.iter().enumerate() {
            let mut terminated = false;
            for row in &block.instructions {
                if source > 0 && is_cold_control(&row.control) {
                    self.is_cold[source] = true;
                    any_directly_cold = true;
                }
                if is_exiting_control(&row.control) {
                    terminated = true;
                }
                if let Some(branch) = row.branch.as_deref() {
                    terminated = true;
                    match branch {
                        FunctionFragmentBranchEvidence::Jump(jump) => {
                            if let Some(destination) = index_of(jump.target_block) {
                                succ_targets.push(destination);
                            }
                        }
                        FunctionFragmentBranchEvidence::Conditional(cond) => {
                            if let Some(taken) = index_of(cond.when_taken_block) {
                                succ_targets.push(taken);
                            }
                            if let Some(fall) = index_of(cond.when_fallthrough_block) {
                                succ_targets.push(fall);
                            }
                        }
                    }
                }
            }
            if !terminated && source + 1 < count {
                succ_targets.push((source + 1) as u32);
            }
            let Ok(offset) = u32::try_from(succ_targets.len()) else {
                self.edge_weights = EdgeWeightTable::Empty;
                return;
            };
            succ_offsets.push(offset);
        }

        if succ_targets.is_empty() {
            self.edge_weights = EdgeWeightTable::Empty;
            return;
        }

        // Returning calls can be hot. Seed backward propagation only from
        // explicit cold controls, then consider optional loop arms below.
        let is_cold = &mut self.is_cold;
        let in_loop = &mut self.in_loop;
        let mut pred_csr: Option<(Vec<u32>, Vec<u32>)> = None;

        // O(B + E) Kahn-style backward cold propagation: a non-entry block whose every
        // successor is cold becomes cold as soon as its remaining warm-successor count hits 0.
        if any_directly_cold {
            let (pred_offsets, pred_targets) = pred_csr
                .get_or_insert_with(|| build_predecessor_csr(count, &succ_offsets, &succ_targets));
            propagate_cold_blocks_worklist(
                count,
                &succ_offsets,
                pred_offsets,
                pred_targets,
                is_cold,
            );
        }

        // Loop back-edge & natural loop-body detection via DFS from entry (block 0).
        let mut state = vec![0u8; count]; // 0 = unvisited, 1 = on stack, 2 = done
        let mut back_edges: Vec<(u32, u32)> = Vec::new();
        {
            let mut stack: Vec<(u32, u32)> = Vec::with_capacity(count.min(64));
            stack.push((0, succ_offsets[0]));
            state[0] = 1;
            while let Some((src_block, edge_cursor)) = stack.pop() {
                let end_cursor = succ_offsets[src_block as usize + 1];
                if edge_cursor < end_cursor {
                    stack.push((src_block, edge_cursor + 1));
                    let destination_block = succ_targets[edge_cursor as usize];
                    match state[destination_block as usize] {
                        0 => {
                            state[destination_block as usize] = 1;
                            stack.push((
                                destination_block,
                                succ_offsets[destination_block as usize],
                            ));
                        }
                        1 => {
                            back_edges.push((src_block, destination_block));
                        }
                        2 => {}
                        _ => unreachable!("invalid depth-first traversal state"),
                    }
                } else {
                    state[src_block as usize] = 2;
                }
            }
        }

        // Blocks unreachable from entry must not compete for hot joins.
        for (cold, visit) in is_cold.iter_mut().zip(state) {
            *cold |= visit == 0;
        }

        if !back_edges.is_empty() {
            // Reuse flat CSR predecessors if already built for cold propagation, or build lazily.
            let (pred_offsets, pred_targets) = pred_csr
                .get_or_insert_with(|| build_predecessor_csr(count, &succ_offsets, &succ_targets));

            let mut loop_worklist: Vec<u32> = Vec::new();
            for &(tail, header) in &back_edges {
                in_loop[header as usize] = true;
                if !in_loop[tail as usize] {
                    in_loop[tail as usize] = true;
                    loop_worklist.clear();
                    loop_worklist.push(tail);
                    while let Some(curr) = loop_worklist.pop() {
                        let start = pred_offsets[curr as usize] as usize;
                        let end = pred_offsets[curr as usize + 1] as usize;
                        for &pred_block in &pred_targets[start..end] {
                            if !in_loop[pred_block as usize] && pred_block != header {
                                in_loop[pred_block as usize] = true;
                                loop_worklist.push(pred_block);
                            }
                        }
                    }
                }
            }
            if profile.is_empty() {
                mark_loop_side_paths(
                    fragment,
                    &succ_offsets,
                    &succ_targets,
                    pred_offsets,
                    in_loop,
                    is_cold,
                );
            }
        }

        // Assign edge weights (empirical profile overrides static priors).
        // When no empirical profile is active, `EdgeWeightTable::Static` resolves
        // every edge in O(1) directly from `is_cold` and `in_loop` without
        // allocating or sorting a per-edge vector.
        if profile.is_empty() {
            self.edge_weights = EdgeWeightTable::Static;
        } else {
            let mut edge_weights = match std::mem::take(&mut self.edge_weights) {
                EdgeWeightTable::Empirical(mut existing) => {
                    existing.clear();
                    existing
                }
                EdgeWeightTable::Empty | EdgeWeightTable::Static => {
                    Vec::with_capacity(succ_targets.len())
                }
            };
            let mut empirical_in_state = vec![EMPIRICAL_UNPROFILED; count];
            for source in 0..count {
                let source_id = fragment.blocks[source].block;
                let source_in_loop = in_loop[source];
                let start = succ_offsets[source] as usize;
                let end = succ_offsets[source + 1] as usize;
                for &destination in &succ_targets[start..end] {
                    let destination_index = destination as usize;
                    let destination_id = fragment.blocks[destination_index].block;
                    let weight = if let Some(emp) =
                        profile.edge_count(fragment.machine, source_id, destination_id)
                    {
                        if emp > 0 {
                            empirical_in_state[destination_index] = EMPIRICAL_NONZERO;
                        } else if empirical_in_state[destination_index] == EMPIRICAL_UNPROFILED {
                            empirical_in_state[destination_index] = EMPIRICAL_ZERO;
                        }
                        emp
                    } else if is_cold[destination_index] {
                        WEIGHT_COLD
                    } else if source_in_loop && in_loop[destination_index] {
                        WEIGHT_HOT
                    } else {
                        WEIGHT_WARM
                    };
                    edge_weights.push(((source as u32, destination), weight));
                }
            }

            // Empirical profile overrides static coldness when edge counts cover a branch.
            for blk in 1..count {
                match empirical_in_state[blk] {
                    EMPIRICAL_NONZERO => is_cold[blk] = false,
                    // Explicitly zero empirical count on a profiled block marks it cold.
                    EMPIRICAL_ZERO => is_cold[blk] = true,
                    EMPIRICAL_UNPROFILED => {}
                    _ => unreachable!("invalid empirical count state"),
                }
            }
            finalize_sorted_last_wins(&mut edge_weights);
            self.edge_weights = EdgeWeightTable::Empirical(edge_weights);
        }
    }
}

// A loop arm is optional when its sibling jumps directly to the join.
// For two nonempty arms, prefer the one without calls. Only follow private,
// straight-line blocks, so each block is scanned by at most one fork and
// shared code (including the latch) never becomes part of a cold arm.
fn mark_loop_side_paths(
    fragment: &FunctionFragment,
    succ_offsets: &[u32],
    succ_targets: &[u32],
    pred_offsets: &[u32],
    in_loop: &[bool],
    is_cold: &mut [bool],
) {
    let successors = |block: usize| {
        &succ_targets[succ_offsets[block] as usize..succ_offsets[block + 1] as usize]
    };
    let trace = |mut block: usize| {
        let mut calls = false;
        let mut movable = false;
        while block != 0 && pred_offsets[block + 1] - pred_offsets[block] == 1 {
            let [next] = successors(block) else {
                return None;
            };
            let rows = &fragment.blocks[block].instructions;
            calls |= rows.iter().any(|row| {
                matches!(
                    row.control,
                    FunctionFragmentControlProvenance::InternalCall { .. }
                        | FunctionFragmentControlProvenance::NormalizedForeignCall { .. }
                )
            });
            // The last edge must be an explicit jump (possibly elided).
            // An implicit fallthrough cannot be detached from the join.
            movable = matches!(
                rows.last().and_then(|row| row.branch.as_deref()),
                Some(FunctionFragmentBranchEvidence::Jump(_))
            );
            block = *next as usize;
        }
        Some((block, calls, movable))
    };
    for (source, &inside) in in_loop.iter().enumerate() {
        if !inside || is_cold[source] {
            continue;
        }
        let &[taken, fall] = successors(source) else {
            continue;
        };
        let (taken, fall) = (taken as usize, fall as usize);
        if is_cold[taken] || is_cold[fall] || !in_loop[taken] || !in_loop[fall] {
            continue;
        }
        let (Some((join, taken_calls, taken_movable)), Some((other, fall_calls, fall_movable))) =
            (trace(taken), trace(fall))
        else {
            continue;
        };
        if join != other || !in_loop[join] || join == source || is_cold[join] {
            continue;
        }
        let mut block = if taken_movable && (fall == join || (taken_calls && !fall_calls)) {
            taken
        } else if fall_movable && (taken == join || (fall_calls && !taken_calls)) {
            fall
        } else {
            continue;
        };
        while block != join {
            is_cold[block] = true;
            block = successors(block)[0] as usize;
        }
    }
}

fn build_predecessor_csr(
    count: usize,
    succ_offsets: &[u32],
    succ_targets: &[u32],
) -> (Vec<u32>, Vec<u32>) {
    let mut pred_offsets = vec![0u32; count + 1];
    for &dst_block in succ_targets {
        pred_offsets[dst_block as usize] += 1;
    }
    let mut total = 0u32;
    for offset in &mut pred_offsets[..count] {
        total += *offset;
        *offset = total;
    }
    pred_offsets[count] = total;
    let mut pred_targets = vec![0u32; succ_targets.len()];
    // Reverse in-place scatter restores `pred_offsets[0..=count]` to exact CSR
    // row starts while preserving ascending source order with zero cursor allocation.
    for source_block in (0..count).rev() {
        let start = succ_offsets[source_block] as usize;
        let end = succ_offsets[source_block + 1] as usize;
        for &dst_block in succ_targets[start..end].iter().rev() {
            let slot = pred_offsets[dst_block as usize] - 1;
            pred_offsets[dst_block as usize] = slot;
            pred_targets[slot as usize] = source_block as u32;
        }
    }
    (pred_offsets, pred_targets)
}

fn propagate_cold_blocks_worklist(
    count: usize,
    succ_offsets: &[u32],
    pred_offsets: &[u32],
    pred_targets: &[u32],
    is_cold: &mut [bool],
) {
    let mut remaining_warm_succs = vec![0u32; count];
    let mut worklist: Vec<u32> = Vec::new();
    for block in 0..count {
        remaining_warm_succs[block] = succ_offsets[block + 1] - succ_offsets[block];
        if is_cold[block] {
            worklist.push(block as u32);
        }
    }
    while let Some(cold_blk) = worklist.pop() {
        let start = pred_offsets[cold_blk as usize] as usize;
        let end = pred_offsets[cold_blk as usize + 1] as usize;
        for &pred_blk in &pred_targets[start..end] {
            let pred_index = pred_blk as usize;
            if remaining_warm_succs[pred_index] > 0 {
                remaining_warm_succs[pred_index] -= 1;
                if pred_index > 0 && !is_cold[pred_index] && remaining_warm_succs[pred_index] == 0 {
                    is_cold[pred_index] = true;
                    worklist.push(pred_blk);
                }
            }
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

pub(super) fn is_exiting_control(control: &FunctionFragmentControlProvenance) -> bool {
    matches!(
        control,
        FunctionFragmentControlProvenance::Return { .. }
            | FunctionFragmentControlProvenance::TailCall { .. }
            | FunctionFragmentControlProvenance::EliminateEmpty { .. }
            | FunctionFragmentControlProvenance::OperationTrap { .. }
            | FunctionFragmentControlProvenance::Crash { .. }
            | FunctionFragmentControlProvenance::PrivilegeExit { .. }
            | FunctionFragmentControlProvenance::HostedExitProcess { .. }
            | FunctionFragmentControlProvenance::InternalCall {
                owner: CallSiteOwner::InvokeNoNormal(_),
                ..
            }
    )
}

#[cfg(test)]
mod cold_worklist_tests {
    use super::{build_predecessor_csr, propagate_cold_blocks_worklist};

    #[test]
    fn cold_worklist_propagates_through_chains_and_diamonds_preserving_entry() {
        // B0 (entry) -> {B1, B2}
        // B1 (warm diamond into cold): -> {B3, B4}
        // B2 (mixed): -> {B4, B5(warm exit)}
        // B3 -> B4
        // B4 (directly cold trap)
        // B5 (warm return)
        let succ_offsets: [u32; 7] = [0, 2, 4, 6, 7, 7, 7];
        let succ_targets: [u32; 7] = [1, 2, 3, 4, 4, 5, 4];
        let (pred_offsets, pred_targets) = build_predecessor_csr(6, &succ_offsets, &succ_targets);
        let mut is_cold = [false, false, false, false, true, false];
        propagate_cold_blocks_worklist(
            6,
            &succ_offsets,
            &pred_offsets,
            &pred_targets,
            &mut is_cold,
        );
        assert_eq!(is_cold, [false, true, false, true, true, false]);

        // Even if every successor of entry B0 becomes cold, B0 itself must stay warm.
        let succ_offsets_entry: [u32; 4] = [0, 1, 2, 2];
        let succ_targets_entry: [u32; 2] = [1, 2];
        let (p_off, p_tgt) = build_predecessor_csr(3, &succ_offsets_entry, &succ_targets_entry);
        let mut entry_cold = [false, false, true];
        propagate_cold_blocks_worklist(3, &succ_offsets_entry, &p_off, &p_tgt, &mut entry_cold);
        assert_eq!(entry_cold, [false, true, true]);
    }

    #[test]
    fn inplace_predecessor_csr_preserves_ascending_order_and_profile_parser_checks_arity() {
        // B0 -> {B2, B3}, B1 -> {B2}, B2 -> {B3, B1}, B3 -> {}
        let succ_offsets: [u32; 5] = [0, 2, 3, 5, 5];
        let succ_targets: [u32; 5] = [2, 3, 2, 3, 1];
        let (pred_offsets, pred_targets) = build_predecessor_csr(4, &succ_offsets, &succ_targets);
        assert_eq!(pred_offsets, vec![0, 0, 1, 3, 5]);
        assert_eq!(
            &pred_targets[pred_offsets[0] as usize..pred_offsets[1] as usize],
            &[]
        );
        assert_eq!(
            &pred_targets[pred_offsets[1] as usize..pred_offsets[2] as usize],
            &[2]
        );
        assert_eq!(
            &pred_targets[pred_offsets[2] as usize..pred_offsets[3] as usize],
            &[0, 1]
        );
        assert_eq!(
            &pred_targets[pred_offsets[3] as usize..pred_offsets[4] as usize],
            &[0, 2]
        );

        let parsed = super::PgoBlockProfile::parse("10 0, 2 500\n10 2 3 250\n").unwrap();
        assert_eq!(
            parsed.edge_count(
                semantic_vocabulary::MachineId::new(10).unwrap(),
                selected_instructions::SelectedBlockId(0),
                selected_instructions::SelectedBlockId(2),
            ),
            Some(500)
        );
        assert!(super::PgoBlockProfile::parse("10 0 2\n").is_err());
        assert!(super::PgoBlockProfile::parse("10 0 2 500 999\n").is_err());
    }

    #[test]
    fn bounded_profile_file_reader_enforces_regular_file_and_size_limit() {
        let dir = std::env::temp_dir().join(format!(
            "omega-pgo-profile-read-test-{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();

        // Directory is rejected.
        assert_eq!(super::read_bounded_profile_file(&dir, 64), None);

        // Regular file within limit succeeds.
        let regular = dir.join("profile.txt");
        std::fs::write(&regular, "10 0 2 500\n").unwrap();
        assert_eq!(
            super::read_bounded_profile_file(&regular, 64).as_deref(),
            Some("10 0 2 500\n")
        );

        // Regular file exceeding limit is rejected.
        assert_eq!(super::read_bounded_profile_file(&regular, 4), None);

        // On Unix, a FIFO must be rejected without blocking.
        #[cfg(unix)]
        {
            let fifo = dir.join("profile.fifo");
            let status = std::process::Command::new("mkfifo")
                .arg(&fifo)
                .status()
                .expect("spawn mkfifo");
            assert!(status.success());
            assert_eq!(super::read_bounded_profile_file(&fifo, 64), None);
        }

        let _ = std::fs::remove_dir_all(&dir);
    }
}
