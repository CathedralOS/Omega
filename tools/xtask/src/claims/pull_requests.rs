/*
Support module for `claims`: enriches live claims with open GitHub pull
requests via `gh`, hides claims linked to closed or merged PRs, and formats
path-overlap reports.
*/

use super::{ClaimsRecord, claim_expiry, epoch_nanoseconds, paths_overlap};
use serde::{Deserialize, Serialize, de::DeserializeOwned};
use serde_json::Value;
use std::io::Write;
use std::num::NonZeroU64;
use std::path::Path;
use std::process::{Command, Stdio};
use std::time::SystemTime;

#[derive(Deserialize, Serialize)]
#[serde(rename_all = "camelCase")]
struct PullRequest {
    number: NonZeroU64,
    title: String,
    is_draft: bool,
    head_ref_name: String,
    author: Option<Author>,
    files: Vec<ChangedFile>,
}

#[derive(Deserialize, Serialize)]
struct Author {
    login: String,
}

#[derive(Deserialize, Serialize)]
struct ChangedFile {
    #[serde(alias = "filename")]
    path: String,
}

#[derive(Deserialize)]
#[serde(rename_all = "UPPERCASE")]
pub(super) enum State {
    Open,
    Merged,
    Closed,
}

#[derive(Deserialize)]
struct PullRequestState {
    state: State,
}

// Read just this extension. Other fields, including malformed legacy lease
// fields, must still round-trip verbatim through the registry.
#[derive(Deserialize)]
struct ClaimLink {
    #[serde(default)]
    pr: Option<NonZeroU64>,
}

fn linked_number(claim: &Value) -> Option<NonZeroU64> {
    ClaimLink::deserialize(claim).ok()?.pr
}

fn github<Response: DeserializeOwned>(repo: &Path, arguments: &[&str]) -> Result<Response, String> {
    let output = Command::new("gh")
        .args(arguments)
        .env("GH_PROMPT_DISABLED", "1")
        .current_dir(repo)
        .stdin(Stdio::null())
        .output()
        .map_err(|error| format!("cannot run gh: {error}"))?;
    if !output.status.success() {
        return Err(format!(
            "gh {} failed: {}",
            arguments.join(" "),
            String::from_utf8_lossy(&output.stderr).trim()
        ));
    }
    serde_json::from_slice(&output.stdout).map_err(|error| format!("invalid gh response: {error}"))
}

fn open_pull_requests(repo: &Path) -> Result<Vec<PullRequest>, String> {
    let mut requests: Vec<PullRequest> = github(
        repo,
        &[
            "pr",
            "list",
            "--state",
            "open",
            "--json",
            "number,title,isDraft,headRefName,author,files",
            "--limit",
            "1000",
        ],
    )?;
    if requests.len() == 1000 {
        eprintln!("claims: warning: open PR view may be incomplete (1000 PRs)");
    }
    // The nested GraphQL files connection can stop at the first page.
    for request in &mut requests {
        if request.files.len() >= 100 {
            let endpoint = format!(
                "repos/{{owner}}/{{repo}}/pulls/{}/files?per_page=100",
                request.number
            );
            match github::<Vec<Vec<ChangedFile>>>(
                repo,
                &["api", "--paginate", "--slurp", &endpoint],
            ) {
                Ok(pages) => request.files = pages.into_iter().flatten().collect(),
                Err(error) => eprintln!(
                    "claims: warning: files for PR #{} may be incomplete: {error}",
                    request.number
                ),
            }
        }
    }
    Ok(requests)
}

#[derive(Serialize)]
pub(super) struct LiveWork {
    claims: Vec<Value>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pull_requests: Option<Vec<PullRequest>>, // `None` if PR lookup was skipped or `gh` failed.
}

impl LiveWork {
    pub(super) fn active(record: ClaimsRecord, now: SystemTime) -> Self {
        let now = epoch_nanoseconds(now);
        Self {
            claims: record
                .claims
                .into_iter()
                .filter(|claim| claim_expiry(claim).is_none_or(|expires| expires > now))
                .collect(),
            pull_requests: None,
        }
    }

    pub(super) fn load(&mut self, repo: &Path, include_prs: bool) {
        if include_prs {
            match open_pull_requests(repo) {
                Ok(requests) => self.pull_requests = Some(requests),
                Err(error) => {
                    eprintln!(
                        "claims: warning: open PRs unavailable, showing claims only: {error}"
                    );
                    return;
                }
            }
        }
        self.hide_finished(|number| {
            github::<PullRequestState>(
                repo,
                &["pr", "view", &number.to_string(), "--json", "state"],
            )
            .map(|response| response.state)
        });
    }

    pub(super) fn hide_finished(
        &mut self,
        mut lookup: impl FnMut(NonZeroU64) -> Result<State, String>,
    ) {
        let mut numbers: Vec<_> = self.claims.iter().filter_map(linked_number).collect();
        numbers.sort_unstable();
        numbers.dedup();
        let mut finished = Vec::new();
        for number in numbers {
            if self
                .pull_requests
                .iter()
                .flatten()
                .any(|request| request.number == number)
            {
                continue;
            }
            // Absence from a list is never proof of closure.
            match lookup(number) {
                Ok(State::Closed | State::Merged) => finished.push(number),
                Ok(State::Open) => {}
                Err(error) => {
                    eprintln!(
                        "claims: warning: keeping claims with unknown PR state (#{number}): {error}"
                    );
                }
            }
        }
        self.claims.retain(|claim| {
            linked_number(claim).is_none_or(|number| finished.binary_search(&number).is_err())
        });
    }

    pub(super) fn is_empty(&self) -> bool {
        self.claims.is_empty() && self.pull_requests.as_ref().is_none_or(Vec::is_empty)
    }

    pub(super) fn retain_overlaps(&mut self, paths: &[String]) {
        let matches = |candidate: &str| paths.iter().any(|path| paths_overlap(path, candidate));
        self.claims.retain_mut(|claim| {
            let Some(scope) = claim.get_mut("paths").and_then(Value::as_array_mut) else {
                return false;
            };
            scope.retain(|path| path.as_str().is_some_and(matches));
            !scope.is_empty()
        });
        if let Some(requests) = &mut self.pull_requests {
            requests.retain_mut(|request| {
                request.files.retain(|file| matches(&file.path));
                !request.files.is_empty()
            });
        }
    }

    pub(super) fn print_overlaps(&self, strict: bool, json: bool) -> Result<(), u8> {
        if json {
            super::print_json(self)?;
        } else {
            crate::write_status(|output| self.table(output))?;
        }
        if strict && !self.is_empty() {
            Err(1)
        } else {
            Ok(())
        }
    }

    fn table(&self, output: &mut dyn Write) -> std::io::Result<()> {
        if self.is_empty() {
            return writeln!(output, "No overlapping paths found.");
        }
        writeln!(output, "SOURCE\tOWNER\tITEM\tMATCHING PATHS")?;
        for claim in &self.claims {
            let field = |name: &str| claim[name].as_str().unwrap_or("-");
            let paths: Vec<_> = claim["paths"]
                .as_array()
                .into_iter()
                .flatten()
                .filter_map(Value::as_str)
                .collect();
            writeln!(
                output,
                "claim {}\t{}\t{}\t{}",
                field("ticket"),
                field("owner"),
                field("item"),
                paths.join(", ")
            )?;
        }
        for request in self.pull_requests.iter().flatten() {
            let author = request
                .author
                .as_ref()
                .map_or("-", |author| author.login.as_str());
            let state = if request.is_draft { "Draft" } else { "Ready" };
            let paths: Vec<_> = request
                .files
                .iter()
                .map(|file| file.path.as_str())
                .collect();
            writeln!(
                output,
                "PR #{} ({state})\t{author}\t{} [{}]\t{}",
                request.number,
                request.title,
                request.head_ref_name,
                paths.join(", ")
            )?;
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    #[test]
    fn overlapping_work_reports_only_matching_live_scopes() {
        let record = ClaimsRecord {
            claims: vec![
                json!({"ticket":"active","pr":1,"paths":["tools", "source/foo"]}),
                json!({"ticket":"expired","paths":["source"],"expires_utc":"1970-01-01T00:00:00Z"}),
            ],
            ..Default::default()
        };
        let mut work = LiveWork::active(record, std::time::UNIX_EPOCH);
        work.pull_requests = Some(serde_json::from_value(json!([
            {"number":1,"title":"fix","author":{"login":"agent"},"isDraft":true,
             "headRefName":"work/fix","files":[{"path":"source/foo/bar.omg"},{"path":"source/foobar"}]},
            {"number":2,"title":"other","author":null,"isDraft":false,
             "headRefName":"work/other","files":[{"path":"tools/test"}]}
        ])).unwrap());
        work.hide_finished(|_| panic!("listed PRs are open"));
        work.retain_overlaps(&["./source/foo/".to_owned()]);
        assert!(!work.is_empty());
        let result = serde_json::to_value(&work).unwrap();
        assert_eq!(
            result["claims"],
            json!([{"ticket":"active","pr":1,"paths":["source/foo"]}])
        );
        assert_eq!(result["pull_requests"].as_array().unwrap().len(), 1);
        assert_eq!(
            result["pull_requests"][0]["files"],
            json!([{"path":"source/foo/bar.omg"}])
        );
        let mut output = Vec::new();
        work.table(&mut output).unwrap();
        let output = String::from_utf8(output).unwrap();
        assert!(output.contains("PR #1 (Draft)") && output.contains("claim active"));
        work.retain_overlaps(&["source/foobar".to_owned()]);
        assert!(work.is_empty());
    }
}
