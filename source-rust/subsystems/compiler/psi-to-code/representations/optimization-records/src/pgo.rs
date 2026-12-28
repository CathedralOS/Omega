// Shared empirical PGO edge-count profile (`OMEGA_PGO_PROFILE`).
//
// Loaded once at compilation entry (or constructed directly in tests) and
// carried linearly through native stages via `SelectedProgramContracts`.
// Backed by an `Option<Arc<PgoProfileData>>` so an empty profile is a single
// null pointer (zero allocations, zero atomic traffic) and a populated profile
// clones in O(1) across stages and worker threads.
//
// Edges are stored strictly sorted and deduplicated (last-wins) by
// `(machine, source_block, destination_block)`, enabling O(log N) edge lookup
// and O(log N) contiguous per-machine slice queries.

use std::io::Read;
use std::path::Path;
use std::sync::Arc;

/// Environment variable pointing to an optional empirical PGO edge-count file.
pub const PGO_PROFILE_ENV_VAR: &str = "OMEGA_PGO_PROFILE";

/// Maximum empirical PGO profile file size accepted from `OMEGA_PGO_PROFILE` (64 MiB).
const MAX_PGO_PROFILE_BYTES: u64 = 64 * 1024 * 1024;

/// Maximum per-block or per-edge empirical weight retained by downstream cost models.
pub const MAX_EMPIRICAL_BLOCK_WEIGHT: u64 = 1_000_000;

/// Canonical key for one directed basic-block edge execution count.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct PgoEdgeKey {
    pub machine: u64,
    pub source_block: u32,
    pub destination_block: u32,
}

/// One directed basic-block edge execution count.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct PgoEdgeCount {
    pub key: PgoEdgeKey,
    pub count: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PgoProfileParseError {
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

#[derive(Debug, PartialEq, Eq)]
struct PgoProfileData {
    edges: Box<[PgoEdgeCount]>,
    identity: [u8; 32],
}

/// Empirical basic-block edge execution counts keyed by `(machine, source_block, destination_block)`.
#[derive(Debug, Clone, Default)]
pub struct PgoBlockProfile {
    inner: Option<Arc<PgoProfileData>>,
}

/// Alias for [`PgoBlockProfile`].
pub type PgoProfile = PgoBlockProfile;

impl PartialEq for PgoBlockProfile {
    fn eq(&self, other: &Self) -> bool {
        match (&self.inner, &other.inner) {
            (None, None) => true,
            (Some(left), Some(right)) => {
                Arc::ptr_eq(left, right)
                    || (left.identity == right.identity && left.edges == right.edges)
            }
            (None, Some(_)) | (Some(_), None) => false,
        }
    }
}

impl Eq for PgoBlockProfile {}

/// Sorts edge entries stably by key and keeps the last entry for any duplicate
/// key, matching map-insertion precedence without tree nodes.
fn finalize_sorted_last_wins(entries: &mut Vec<PgoEdgeCount>) {
    if entries.len() <= 1 {
        return;
    }
    if !entries.is_sorted_by_key(|entry| entry.key) {
        entries.sort_by_key(|entry| entry.key);
    }
    let mut write_index = 0usize;
    let entry_count = entries.len();
    for read_index in 0..entry_count {
        if read_index + 1 < entry_count && entries[read_index].key == entries[read_index + 1].key {
            continue;
        }
        if write_index != read_index {
            entries.swap(write_index, read_index);
        }
        write_index += 1;
    }
    entries.truncate(write_index);
}

fn compute_profile_identity(edges: &[PgoEdgeCount]) -> [u8; 32] {
    let mut encoder =
        wire::digest_encoder::DomainDigestEncoder::new(b"omega.pgo-block-profile.v1\0");
    encoder.raw(&(edges.len() as u64).to_le_bytes());
    for entry in edges {
        encoder.raw(&entry.key.machine.to_le_bytes());
        encoder.raw(&entry.key.source_block.to_le_bytes());
        encoder.raw(&entry.key.destination_block.to_le_bytes());
        encoder.raw(&entry.count.to_le_bytes());
    }
    encoder.finish()
}

impl PgoBlockProfile {
    pub const fn empty() -> Self {
        Self { inner: None }
    }

    pub const fn is_empty(&self) -> bool {
        self.inner.is_none()
    }

    pub fn len(&self) -> usize {
        self.inner.as_ref().map_or(0, |data| data.edges.len())
    }

    pub fn edges(&self) -> &[PgoEdgeCount] {
        self.inner.as_deref().map_or(&[], |data| &data.edges)
    }

    /// Construct a canonical profile from arbitrary edge records (last-wins on duplicates).
    pub fn from_entries(mut entries: Vec<PgoEdgeCount>) -> Self {
        if entries.is_empty() {
            return Self::empty();
        }
        finalize_sorted_last_wins(&mut entries);
        let identity = compute_profile_identity(&entries);
        Self {
            inner: Some(Arc::new(PgoProfileData {
                edges: entries.into_boxed_slice(),
                identity,
            })),
        }
    }

    /// Insert or overwrite a single edge record (intended for test builders).
    pub fn record_edge_raw(
        &mut self,
        machine: u64,
        source_block: u32,
        destination_block: u32,
        count: u64,
    ) {
        let mut entries = self.edges().to_vec();
        entries.push(PgoEdgeCount {
            key: PgoEdgeKey {
                machine,
                source_block,
                destination_block,
            },
            count,
        });
        *self = Self::from_entries(entries);
    }

    /// Domain-separated 32-byte commitment for populated profiles (`None` when empty).
    pub fn identity_bytes(&self) -> Option<[u8; 32]> {
        self.inner.as_ref().map(|data| data.identity)
    }

    /// Look up the empirical execution count for one directed edge.
    pub fn edge_count_raw(
        &self,
        machine: u64,
        source_block: u32,
        destination_block: u32,
    ) -> Option<u64> {
        let edges = self.edges();
        if edges.is_empty() {
            return None;
        }
        let target_key = PgoEdgeKey {
            machine,
            source_block,
            destination_block,
        };
        edges
            .binary_search_by_key(&target_key, |entry| entry.key)
            .ok()
            .map(|position| edges[position].count)
    }

    /// Contiguous slice of all recorded edges belonging to `machine`.
    pub fn machine_edges(&self, machine: u64) -> &[PgoEdgeCount] {
        let edges = self.edges();
        if edges.is_empty() {
            return &[];
        }
        let start = edges.partition_point(|entry| entry.key.machine < machine);
        if start >= edges.len() || edges[start].key.machine != machine {
            return &[];
        }
        let tail = &edges[start..];
        let count = tail.partition_point(|entry| entry.key.machine == machine);
        &tail[..count]
    }

    /// Whether the profile contains at least one recorded edge for `machine`.
    pub fn has_machine(&self, machine: u64) -> bool {
        !self.machine_edges(machine).is_empty()
    }

    /// Peak edge execution count recorded for `machine`, if any edge exists.
    pub fn machine_max_count(&self, machine: u64) -> Option<u64> {
        self.machine_edges(machine)
            .iter()
            .map(|entry| entry.count)
            .max()
    }

    /// Sum of recorded incoming edge counts targeting `destination_block`.
    pub fn block_incoming_count(&self, machine: u64, destination_block: u32) -> Option<u64> {
        let mut total: Option<u64> = None;
        for entry in self.machine_edges(machine) {
            if entry.key.destination_block == destination_block {
                total = Some(total.unwrap_or(0).saturating_add(entry.count));
            }
        }
        total
    }

    /// Sum of recorded outgoing edge counts leaving `source_block`.
    pub fn block_outgoing_count(&self, machine: u64, source_block: u32) -> Option<u64> {
        let edges = self.machine_edges(machine);
        if edges.is_empty() {
            return None;
        }
        let start = edges.partition_point(|entry| entry.key.source_block < source_block);
        if start >= edges.len() || edges[start].key.source_block != source_block {
            return None;
        }
        let mut total = 0u64;
        for entry in &edges[start..] {
            if entry.key.source_block != source_block {
                break;
            }
            total = total.saturating_add(entry.count);
        }
        Some(total)
    }

    /// Estimated execution count of `block` from incoming and outgoing edges.
    ///
    /// Returns `None` when neither incoming nor outgoing edges were profiled
    /// for `block`. Using `max(incoming, outgoing)` preserves empirical counts
    /// for entry blocks (which have outgoing edges but no incoming edges) and
    /// exit blocks (which have incoming edges but no outgoing edges).
    pub fn block_execution_count(&self, machine: u64, block: u32) -> Option<u64> {
        match (
            self.block_incoming_count(machine, block),
            self.block_outgoing_count(machine, block),
        ) {
            (Some(incoming), Some(outgoing)) => Some(incoming.max(outgoing)),
            (Some(incoming), None) => Some(incoming),
            (None, Some(outgoing)) => Some(outgoing),
            (None, None) => None,
        }
    }

    /// Load an empirical PGO profile from `OMEGA_PGO_PROFILE` when set.
    ///
    /// Returns an empty profile when the variable is unset or empty, or if the
    /// path is not a regular file within the size limit or cannot be parsed.
    pub fn from_env() -> Self {
        let Some(path) = std::env::var_os(PGO_PROFILE_ENV_VAR) else {
            return Self::empty();
        };
        if path.is_empty() {
            return Self::empty();
        }
        let Some(contents) = read_bounded_profile_file(Path::new(&path), MAX_PGO_PROFILE_BYTES)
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
    pub fn parse(text: &str) -> Result<Self, PgoProfileParseError> {
        let trimmed = text.trim();
        if trimmed.is_empty() {
            return Ok(Self::empty());
        }
        if trimmed.starts_with('[') || trimmed.starts_with('{') {
            return parse_json_profile(trimmed);
        }
        let mut entries = Vec::new();
        for (line_index, raw_line) in text.lines().enumerate() {
            let line_number = line_index + 1;
            let line = strip_comment(raw_line).trim();
            if line.is_empty() {
                continue;
            }
            let (machine, source_block, destination_block, count) =
                parse_text_record(line, line_number)?;
            entries.push(PgoEdgeCount {
                key: PgoEdgeKey {
                    machine,
                    source_block,
                    destination_block,
                },
                count,
            });
        }
        Ok(Self::from_entries(entries))
    }
}

fn read_bounded_profile_file(path: &Path, max_bytes: u64) -> Option<String> {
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
    let capacity = usize::try_from(open_meta.len().min(max_bytes)).ok()?;
    let mut bytes = Vec::with_capacity(capacity);
    let mut reader = file.take(max_bytes.saturating_add(1));
    let mut chunk = [0u8; 8192];
    loop {
        match reader.read(&mut chunk) {
            Ok(0) => break,
            Ok(read_count) => {
                if bytes.len().saturating_add(read_count) as u64 > max_bytes {
                    return None;
                }
                bytes.extend_from_slice(&chunk[..read_count]);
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
    line_number: usize,
) -> Result<(u64, u32, u32, u64), PgoProfileParseError> {
    let make_error = |message| PgoProfileParseError {
        line: line_number,
        message,
    };

    // Format: `<machine>:<src>-><dst>=<count>`
    if let Some((left_hand_side, count_text)) = line.split_once('=')
        && let Some((machine_text, edge_text)) = left_hand_side.split_once(':')
        && let Some((source_text, destination_text)) = edge_text.split_once("->")
    {
        let machine = machine_text
            .trim()
            .parse::<u64>()
            .map_err(|_| make_error("invalid machine id"))?;
        let source_block = source_text
            .trim()
            .parse::<u32>()
            .map_err(|_| make_error("invalid source block id"))?;
        let destination_block = destination_text
            .trim()
            .parse::<u32>()
            .map_err(|_| make_error("invalid destination block id"))?;
        let count = count_text
            .trim()
            .parse::<u64>()
            .map_err(|_| make_error("invalid edge count"))?;
        return Ok((machine, source_block, destination_block, count));
    }

    // Format: `machine=<m> src=<s> dst=<d> count=<c>`
    if line.contains('=') {
        let mut machine = None;
        let mut source_block = None;
        let mut destination_block = None;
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
                    source_block = Some(
                        value
                            .trim()
                            .parse::<u32>()
                            .map_err(|_| make_error("invalid source block id"))?,
                    );
                }
                "dst" | "dst_block" => {
                    destination_block = Some(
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
            source_block.ok_or_else(|| make_error("missing src field"))?,
            destination_block.ok_or_else(|| make_error("missing dst field"))?,
            count.ok_or_else(|| make_error("missing count field"))?,
        ));
    }

    // Format: `<machine> <src> <dst> <count>` (whitespace or comma separated)
    let mut parts = line
        .split(|character: char| character.is_whitespace() || character == ',')
        .filter(|part| !part.is_empty());
    let (Some(machine_text), Some(source_text), Some(destination_text), Some(count_text), None) = (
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
    let machine = machine_text
        .parse::<u64>()
        .map_err(|_| make_error("invalid machine id"))?;
    let source_block = source_text
        .parse::<u32>()
        .map_err(|_| make_error("invalid source block id"))?;
    let destination_block = destination_text
        .parse::<u32>()
        .map_err(|_| make_error("invalid destination block id"))?;
    let count = count_text
        .parse::<u64>()
        .map_err(|_| make_error("invalid edge count"))?;
    Ok((machine, source_block, destination_block, count))
}

fn parse_json_profile(text: &str) -> Result<PgoBlockProfile, PgoProfileParseError> {
    let make_error = |message| PgoProfileParseError { line: 1, message };
    let bytes = text.as_bytes();
    let mut position = 0usize;
    let skip_whitespace = |position: &mut usize| {
        while *position < bytes.len() && bytes[*position].is_ascii_whitespace() {
            *position += 1;
        }
    };
    let expect_byte = |position: &mut usize, expected: u8| -> Result<(), PgoProfileParseError> {
        skip_whitespace(position);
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
        skip_whitespace(position);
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

    skip_whitespace(&mut position);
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
    let mut entries = Vec::new();
    skip_whitespace(&mut position);
    if bytes.get(position) != Some(&b']') {
        loop {
            expect_byte(&mut position, b'{')?;
            let mut machine = None;
            let mut source_block = None;
            let mut destination_block = None;
            let mut count = None;
            skip_whitespace(&mut position);
            if bytes.get(position) != Some(&b'}') {
                loop {
                    let key = parse_string(&mut position)?;
                    expect_byte(&mut position, b':')?;
                    let value = parse_u64(&mut position)?;
                    match key {
                        "machine" | "machine_id" => machine = Some(value),
                        "src" | "src_block" => {
                            source_block = Some(
                                u32::try_from(value)
                                    .map_err(|_| make_error("src block id out of range"))?,
                            );
                        }
                        "dst" | "dst_block" => {
                            destination_block = Some(
                                u32::try_from(value)
                                    .map_err(|_| make_error("dst block id out of range"))?,
                            );
                        }
                        "count" | "weight" => count = Some(value),
                        _ => return Err(make_error("unknown JSON field in edge object")),
                    }
                    skip_whitespace(&mut position);
                    if bytes.get(position) == Some(&b',') {
                        position += 1;
                    } else {
                        break;
                    }
                }
            }
            expect_byte(&mut position, b'}')?;
            let machine_id = machine.ok_or_else(|| make_error("missing \"machine\" field"))?;
            let source = source_block.ok_or_else(|| make_error("missing \"src\" field"))?;
            let destination =
                destination_block.ok_or_else(|| make_error("missing \"dst\" field"))?;
            let edge_count = count.ok_or_else(|| make_error("missing \"count\" field"))?;
            entries.push(PgoEdgeCount {
                key: PgoEdgeKey {
                    machine: machine_id,
                    source_block: source,
                    destination_block: destination,
                },
                count: edge_count,
            });
            skip_whitespace(&mut position);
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
    skip_whitespace(&mut position);
    if position != bytes.len() {
        return Err(make_error("trailing characters after JSON profile"));
    }
    Ok(PgoBlockProfile::from_entries(entries))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_text_and_json_formats_with_last_wins_and_machine_queries() {
        let text = "\
            # comment line\n\
            1 0 1 100\n\
            1 0 1 250\n\
            1:1->2=50\n\
            machine=2 src=0 dst=3 count=5000\n\
            2, 3, 0, 4999\n";
        let parsed = PgoProfile::parse(text).expect("valid text profile");
        assert!(!parsed.is_empty());
        assert_eq!(parsed.len(), 4);
        assert_eq!(parsed.edge_count_raw(1, 0, 1), Some(250));
        assert_eq!(parsed.edge_count_raw(1, 1, 2), Some(50));
        assert_eq!(parsed.edge_count_raw(2, 0, 3), Some(5000));
        assert_eq!(parsed.edge_count_raw(2, 3, 0), Some(4999));
        assert_eq!(parsed.edge_count_raw(9, 0, 1), None);

        assert!(parsed.has_machine(1));
        assert!(parsed.has_machine(2));
        assert!(!parsed.has_machine(3));
        assert_eq!(parsed.machine_max_count(1), Some(250));
        assert_eq!(parsed.machine_max_count(2), Some(5000));
        assert_eq!(parsed.block_execution_count(1, 0), Some(250));
        assert_eq!(parsed.block_execution_count(1, 1), Some(250));
        assert_eq!(parsed.block_execution_count(1, 2), Some(50));
        assert_eq!(parsed.block_execution_count(1, 7), None);

        let json = r#"{"edges":[
            {"machine": 1, "src": 0, "dst": 1, "count": 250},
            {"machine": 1, "src": 1, "dst": 2, "count": 50},
            {"machine": 2, "src": 0, "dst": 3, "count": 5000},
            {"machine": 2, "src": 3, "dst": 0, "count": 4999}
        ]}"#;
        let from_json = PgoProfile::parse(json).expect("valid json profile");
        assert_eq!(parsed, from_json);
        assert_eq!(parsed.identity_bytes(), from_json.identity_bytes());
        assert!(PgoProfile::empty().identity_bytes().is_none());
        assert!(PgoProfile::parse("1 2 3").is_err());
        assert!(PgoProfile::parse(r#"{"bad": []}"#).is_err());
    }

    #[test]
    fn bounded_profile_file_reader_enforces_regular_file_and_size_limit() {
        let dir = std::env::temp_dir().join(format!(
            "omega-pgo-profile-read-test-{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();

        assert_eq!(read_bounded_profile_file(&dir, 64), None);

        let regular = dir.join("profile.txt");
        std::fs::write(&regular, "10 0 2 500\n").unwrap();
        assert_eq!(
            read_bounded_profile_file(&regular, 64).as_deref(),
            Some("10 0 2 500\n")
        );
        assert_eq!(read_bounded_profile_file(&regular, 4), None);

        #[cfg(unix)]
        {
            let fifo = dir.join("profile.fifo");
            let status = std::process::Command::new("mkfifo")
                .arg(&fifo)
                .status()
                .expect("spawn mkfifo");
            assert!(status.success());
            assert_eq!(read_bounded_profile_file(&fifo, 64), None);
        }

        let _ = std::fs::remove_dir_all(&dir);
    }
}
