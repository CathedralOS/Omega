// Unit tests for `fragment_publication`: checks that terminal identity mismatches between plan, projection, and object are rejected.

use super::validate_source_terminal;

#[test]
fn construction_rejects_detached_source_and_object_terminal() {
    let psi = terminal_psi::TerminalPsiIdentity {
        vocabulary_marker: terminal_psi::VocabularyMarker::CURRENT,
        program_fingerprint: terminal_psi::SemanticFingerprint::from_bytes([17; 32]),
    };
    assert!(validate_source_terminal(psi, psi, psi).is_ok());
    let mut changed_terminal = psi;
    changed_terminal.program_fingerprint = terminal_psi::SemanticFingerprint::from_bytes([18; 32]);
    assert!(validate_source_terminal(changed_terminal, psi, psi).is_err());
    assert!(validate_source_terminal(psi, changed_terminal, psi).is_err());
    assert!(validate_source_terminal(psi, psi, changed_terminal).is_err());
}
