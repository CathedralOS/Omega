/*
Support module for `claims`: encodes cross-stage handoffs inside a legacy-safe
pathless claim envelope (`WireRecord`) and manages add, query, and resolve
operations on `ClaimsRecord`.
*/

use super::{ClaimsRecord, paths_overlap};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub(super) struct Handoff {
    pub id: String,
    pub created_utc: String,
    pub to: String, // Repo-relative target path matched via `paths_overlap`.
    pub repro: String,
    pub reason: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub owner: Option<String>,
}

// Legacy writers rebuild the top level, prune notes, and preserve unknown
// fields inside claims. Keep one pathless envelope without lease timestamps
// while the queue is nonempty. Split it off before any ticket operation.
const QUEUE_TICKET: &str = "omega-handoffs-v1";

#[derive(Serialize, Deserialize)]
pub(super) struct WireRecord {
    protocol: String,
    #[serde(default)]
    claims: Vec<Value>,
    #[serde(default)]
    notes: Vec<Value>,
}

impl TryFrom<WireRecord> for ClaimsRecord {
    type Error = String;

    fn try_from(wire: WireRecord) -> Result<Self, String> {
        let mut claims = Vec::with_capacity(wire.claims.len());
        let mut handoffs = None;
        for mut entry in wire.claims {
            if entry["ticket"] == QUEUE_TICKET && entry.get("handoffs").is_some() {
                if handoffs.is_some() {
                    return Err("duplicate handoff queue".to_owned());
                }
                handoffs = Some(
                    serde_json::from_value(entry["handoffs"].take())
                        .map_err(|error| format!("invalid handoff queue: {error}"))?,
                );
            } else {
                claims.push(entry);
            }
        }
        Ok(Self {
            protocol: wire.protocol,
            claims,
            notes: wire.notes,
            handoffs: handoffs.unwrap_or_default(),
        })
    }
}

impl From<ClaimsRecord> for WireRecord {
    fn from(mut record: ClaimsRecord) -> Self {
        if !record.handoffs.is_empty() {
            record.claims.push(json!({
                "ticket": QUEUE_TICKET,
                "item": "Cross-stage handoffs (use claims handoffs)",
                "owner": "xtask",
                "paths": [],
                "handoffs": record.handoffs,
            }));
        }
        Self {
            protocol: record.protocol,
            claims: record.claims,
            notes: record.notes,
        }
    }
}

impl ClaimsRecord {
    pub(super) fn add_handoff(&mut self, handoff: &Handoff) -> Result<(), u8> {
        if let Some(existing) = self.handoffs.iter().find(|entry| entry.id == handoff.id) {
            if existing == handoff {
                return Ok(());
            }
            eprintln!("claims: handoff ID {} already in use", handoff.id);
            return Err(1);
        }
        self.handoffs.push(handoff.clone());
        Ok(())
    }

    pub(super) fn pending_handoffs(&self, target: Option<&str>) -> Vec<&Handoff> {
        self.handoffs
            .iter()
            .filter(|entry| target.is_none_or(|path| paths_overlap(path, &entry.to)))
            .collect()
    }

    pub(super) fn resolve_handoff(&mut self, id: &str) -> Result<(), u8> {
        let Some(index) = self.handoffs.iter().position(|entry| entry.id == id) else {
            eprintln!("claims: no unresolved handoff with ID {id}");
            return Err(1);
        };
        self.handoffs.remove(index);
        Ok(())
    }
}
