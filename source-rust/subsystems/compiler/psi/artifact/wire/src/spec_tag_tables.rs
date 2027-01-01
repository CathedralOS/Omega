// Closed-set sync tests verifying that every marked tag table in `encoding.md` matches the exact `u8` tags accepted by the wire decoders.
//
// @Volatile: every `TagTable` entry below must stay in sync with the `<!-- *-tags -->`
// tables in `encoding.md`; `every_marked_tag_table_is_checked_or_explained` catches drift.

use crate::CodecError;
use crate::sections::debug_map;
use crate::wire_fields::Field;
use crate::wire_fields::wire::Reader;

const ENCODING_PAGE: &str = include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/encoding.md"));

/// Marked tables this test cannot drive, each with the reason.
const UNCHECKED_TABLES: &[(&str, &str)] = &[(
    "admission-kind-tags",
    "admission kinds live only in the in-memory evidence route; the codec has no byte for them",
)];

/// A nonzero `u64` identity, as `Reader::id` requires.
const ID: [u8; 8] = [1, 0, 0, 0, 0, 0, 0, 0];
/// A `u32` count of one, framing a single row or segment.
const ONE: [u8; 4] = [1, 0, 0, 0];

/// The `(space, tag)` a decoder refused, if it refused a tag or bool byte.
type Refusal = Option<(&'static str, u8)>;
type Probe = fn(&mut Reader<'_>) -> Refusal;

fn refusal<T>(result: Result<T, CodecError>) -> Refusal {
    match result {
        Err(CodecError::InvalidTag(space, tag)) => Some((space, tag)),
        Err(CodecError::InvalidBoolean(byte)) => Some(("bool", byte)),
        _ => None,
    }
}

fn read<T, F: Field<T>>(reader: &mut Reader<'_>) -> Refusal {
    refusal(F::read(reader))
}

struct TagTable {
    marker: &'static str,            // `<!-- marker -->` anchor in `encoding.md`.
    spaces: &'static [&'static str], // Error-space labels reported by `InvalidTag` for this byte.
    prefix: Vec<u8>, // Valid leading bytes consumed before the decoder reads the tag.
    suffix: Vec<u8>, // Trailing bytes needed so the decoder reaches tag validation instead of EOF.
    /// A byte the page's prose, not its table, gives as the absent form.
    absent: Option<u8>,
    probe: Probe,
}

impl TagTable {
    fn after(mut self, prefix: &[&[u8]]) -> Self {
        self.prefix = prefix.concat();
        self
    }

    fn padded(mut self, suffix: &[u8]) -> Self {
        self.suffix = suffix.to_vec();
        self
    }

    fn absent(mut self, tag: u8) -> Self {
        self.absent = Some(tag);
        self
    }

    /// Every disagreement between each occurrence of the marked table and the decoder.
    fn drift(&self) -> Vec<String> {
        let mut drift = Vec::new();
        for listed in marked_tables(self.marker) {
            for tag in 0..=u8::MAX {
                let bytes = [self.prefix.as_slice(), &[tag], &self.suffix].concat();
                let rejected = (self.probe)(&mut Reader::new(&bytes))
                    .is_some_and(|(space, refused)| self.spaces.contains(&space) && refused == tag);
                let listed = listed.contains(&tag) || self.absent == Some(tag);
                match (listed, rejected) {
                    (true, true) => drift.push(format!(
                        "`{}` lists {tag}, which the decoder rejects",
                        self.marker
                    )),
                    (false, false) => drift.push(format!(
                        "`{}` omits {tag}, which the decoder accepts",
                        self.marker
                    )),
                    _ => {}
                }
            }
        }
        drift
    }
}

fn table(marker: &'static str, spaces: &'static [&'static str], probe: Probe) -> TagTable {
    TagTable {
        marker,
        spaces,
        prefix: Vec::new(),
        suffix: Vec::new(),
        absent: None,
        probe,
    }
}

/// Returns the live tags of each table under `<!-- marker -->`, in page order.
/// A row named `retired` records a tag that must reject, so it is not returned.
fn marked_tables(marker: &str) -> Vec<Vec<u8>> {
    marked_tables_by_retirement(marker, false)
}

fn marked_tables_by_retirement(marker: &str, retired: bool) -> Vec<Vec<u8>> {
    let anchor = format!("<!-- {marker} -->");
    let lines: Vec<&str> = ENCODING_PAGE.lines().collect();
    let tables: Vec<Vec<u8>> = lines
        .iter()
        .enumerate()
        .filter(|(_, line)| line.trim() == anchor)
        .map(|(at, _)| {
            let mut rows = lines[at + 1..]
                .iter()
                .skip_while(|line| line.trim().is_empty());
            let header = rows.next().copied().unwrap_or_default();
            assert!(
                header.starts_with('|'),
                "`{anchor}` is not followed by a table"
            );
            rows.skip(1)
                .take_while(|line| line.starts_with('|'))
                .filter(|row| {
                    row.split('|')
                        .nth(2)
                        .is_some_and(|name| name.trim() == "retired")
                        == retired
                })
                .map(|row| {
                    let cell = row.split('|').nth(1).unwrap_or_default().trim();
                    cell.parse()
                        .unwrap_or_else(|_| panic!("`{marker}` row has a non-`u8` tag: {row}"))
                })
                .collect()
        })
        .collect();
    assert!(!tables.is_empty(), "the page has no `{anchor}` table");
    for listed in &tables {
        assert!(!listed.is_empty(), "`{marker}` lists no tags");
    }
    tables
}

/// The live tags of the marked table, across every occurrence of its marker.
pub(crate) fn listed_tags(marker: &str) -> Vec<u8> {
    marked_tables(marker).concat()
}

#[test]
fn omega_checks_every_assigned_operation_tag() {
    let source = include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../../../../../source/subsystems/compiler/psi/artifact/wire/codecs/machines/block_wire/block_wire_test.omg"
    ));
    let (_, declaration) = source.split_once("let assigned: [u8;").unwrap();
    let (_, values) = declaration.split_once("= [").unwrap();
    let (values, _) = values.split_once(']').unwrap();
    let assigned: Vec<u8> = values
        .split(',')
        .map(str::trim)
        .filter(|value| !value.is_empty())
        .map(|value| value.parse().unwrap())
        .collect();
    let mut expected = listed_tags("operation-tags");
    expected.sort_unstable();
    assert_eq!(assigned, expected);
}

fn page_markers() -> Vec<&'static str> {
    let mut markers: Vec<&str> = ENCODING_PAGE
        .lines()
        .filter_map(|line| line.trim().strip_prefix("<!-- ")?.strip_suffix(" -->"))
        .filter(|marker| marker.ends_with("-tags"))
        .collect();
    markers.sort_unstable();
    markers.dedup();
    markers
}

fn tag_tables() -> Vec<TagTable> {
    use crate::block_wire;
    use crate::module_wire::{
        borrow_wire, closed_conformance_wire, declaration_wire, evidence_wire,
        float_meaning_wire as float, recursive_component_wire as recursive,
        suspension_wire as suspension,
    };
    use crate::semantic_module::{machine_wire, reach_application_wire};
    use crate::structural_wire::{
        structural_field_wire as field, structural_place_wire as place,
        structural_signature_wire as signature, structural_type_wire,
    };
    use crate::term_wire::{
        content_wire, contract_wire, integer_math_term_wire,
        mathematical_proof_evidence_wire as proof_evidence,
        proof_declaration_wire as proof_declaration, proof_term_wire, proposition_wire,
        scalar_term_wire, scalar_wire,
    };
    use crate::wire_fields;
    use psi_declaration_encoding::content_projections;

    // A structural type declaration up to its shape tag: no quotient carrier,
    // type id, two identity indexes, three flags, Unrestricted multiplicity,
    // and no nominal cleanup. Zero is not a multiplicity tag; it would make
    // the decoder refuse before reaching the shape byte under test.
    let structural_type_head: &[u8] =
        &[&[0][..], &ID, &[0; 4], &[0; 4], &[0; 4], &[1], &[0]].concat();
    // A ranked cycle up to an edge's comparison byte: Natural, one component
    // with no block ranks and one edge whose successor tuple holds one `u32` value.
    let rank_edge_head: &[u8] = &[
        &[3][..],
        &ONE,
        &[0; 4],
        &ONE,
        &ID,
        &ID,
        &ID,
        &ONE,
        &[2, 32, 0],
        &ID,
    ]
    .concat();
    // A synchronization-retry cycle up to an edge's retry-kind byte:
    // SynchronizationRetry (tag 4), one component with one block and one edge.
    let sync_retry_edge_head: &[u8] = &[&[4][..], &ONE, &ONE, &ID, &ONE, &ID, &ID, &ID].concat();

    vec![
        table(
            "domain-establishment-route-tags",
            &["StructuralEstablishmentRoute"],
            read::<_, declaration_wire::Route>,
        ),
        table(
            "package-event-tags",
            &["TerminalPackageEvent"],
            read::<_, crate::package_wire::Event>,
        ),
        table("scalar-type-tags", &["ScalarType"], |reader| {
            refusal(scalar_wire::decode_scalar_type(reader))
        }),
        table("scalar-secrecy-tags", &["ScalarSecrecy"], |reader| {
            refusal(psi_declaration_encoding::declarations::results::decode_scalar_secrecy(reader))
        }),
        table("integer-type-tags", &["IntegerSign"], |reader| {
            refusal(scalar_wire::decode_integer_type(reader))
        })
        .padded(&[32, 0]),
        table("integer-value-tags", &["IntegerValue"], |reader| {
            refusal(scalar_wire::decode_integer_value(reader))
        }),
        table("ieee-float-value-tags", &["IeeeFloatValue"], |reader| {
            refusal(scalar_wire::decode_ieee_float_value(reader))
        }),
        table(
            "ieee-float-relation-tags",
            &["IeeeFloatComparisonOperation"],
            read::<_, wire_fields::FloatComparison>,
        ),
        table(
            "ieee-comparison-kind-tags",
            &["IeeeFloatComparisonKind"],
            |reader| refusal(field::decode_ieee_float_comparison_kind(reader)),
        ),
        table("boolean-tags", &["bool"], |reader| {
            refusal(reader.boolean())
        }),
        table(
            "optional-identity-tags",
            &["OptionalSemanticId"],
            |reader| {
                refusal(wire_fields::wire::decode_optional_id::<
                    semantic_vocabulary::ValueId,
                >(reader, "ValueId"))
            },
        )
        .absent(0),
        table(
            "scalar-field-carrier-path-tags",
            &["scalar field carrier path"],
            read::<_, wire_fields::FieldPath>,
        )
        .after(&[&ONE]),
        table("scalar-term-tags", &["ScalarTerm"], |reader| {
            refusal(scalar_term_wire::decode_scalar_term(reader))
        })
        .after(&[&ONE]),
        table("integer-math-term-tags", &["IntegerMathTerm"], |reader| {
            refusal(integer_math_term_wire::decode_integer_math_term(reader))
        })
        .after(&[&ONE]),
        table("proof-term-tags", &["proof term"], |reader| {
            refusal(proof_term_wire::decode_proof_terms(reader))
        })
        .after(&[&ONE, &ONE]),
        table("content-term-tags", &["ContentTerm"], |reader| {
            refusal(content_wire::decode_content_term(reader))
        }),
        table("proposition-tags", &["Proposition"], |reader| {
            refusal(proposition_wire::decode_proposition(reader))
        })
        .after(&[&ONE]),
        table("operation-tags", &["OperationKind"], |reader| {
            refusal(block_wire::decode_operation_kind(reader))
        }),
        table("direct-call-kind-tags", &["DirectCallKind"], |reader| {
            refusal(block_wire::decode_operation_kind(reader))
        })
        .after(&[&[33]]),
        table(
            "structural-store-mode-tags",
            &["StructuralStoreMode"],
            |reader| refusal(block_wire::decode_operation_kind(reader)),
        )
        .after(&[&[78]]),
        table("operation-result-tags", &["OperationResult"], |reader| {
            refusal(block_wire::decode_operation(reader))
        })
        .after(&[&ID, &[0, 0]]),
        table(
            "record-field-value-tags",
            &["RecordFieldValue"],
            read::<Vec<_>, wire_fields::RecordFields>,
        )
        .after(&[&ONE, &ID]),
        table(
            "outcome-result-substitution-tags",
            &["bool"],
            read::<Option<_>, wire_fields::Optional<wire_fields::ResultSubstitution>>,
        ),
        table(
            "terminator-tags",
            &["Terminator"],
            read::<_, block_wire::terminator_wire::TerminatorRow>,
        ),
        table(
            "affine-cleanup-action-tags",
            &["TerminalAffineCleanupAction"],
            |reader| refusal(place::decode_affine_cleanup_action(reader)),
        ),
        table("ranked-scc-tags", &["TerminalRankedScc"], |reader| {
            refusal(machine_wire::decode_ranked_scc(reader))
        })
        .absent(0),
        table(
            "rank-comparison-tags",
            &["TerminalNaturalRankComparison"],
            |reader| refusal(machine_wire::decode_ranked_scc(reader)),
        )
        .after(&[rank_edge_head]),
        table(
            "sync-retry-kind-tags",
            &["TerminalSynchronizationRetryKind"],
            |reader| refusal(machine_wire::decode_ranked_scc(reader)),
        )
        .after(&[sync_retry_edge_head]),
        table(
            "machine-result-tags",
            &["TerminalMachineResult"],
            read::<_, psi_callable_encoding::signatures::MachineResult>,
        ),
        table("place-kind-tags", &["StructuralPlaceKind"], |reader| {
            refusal(place::decode_structural_place_kind(reader))
        }),
        table(
            "content-structural-place-kind-tags",
            &["StructuralPlaceKind", "ContentStructuralPlaceKind"],
            read::<_, content_wire::ContentPlaceDeclaration>,
        )
        .after(&[&ID])
        .padded(&[1; 12]),
        table(
            "content-place-version-tags",
            &["ContentPlaceVersion"],
            read::<_, content_wire::PlaceVersion>,
        ),
        table(
            "content-place-segment-tags",
            &["ContentPlaceSegment"],
            read::<_, content_wire::PlaceSegment>,
        ),
        table(
            "content-algebra-kind-tags",
            &["ContentAlgebraKind"],
            |reader| refusal(content_wire::decode_content_algebra(reader)),
        ),
        table(
            "reach-parameter-tags",
            &["ClosedReachParameter"],
            |reader| refusal(reach_application_wire::decode_telescope(reader)),
        )
        .after(&[&ONE]),
        table("reach-argument-tags", &["ClosedReachArgument"], |reader| {
            refusal(reach_application_wire::decode_argument(reader))
        }),
        table(
            "structural-type-shape-tags",
            &["StructuralTypeShape"],
            |reader| refusal(structural_type_wire::decode_structural_type(reader)),
        )
        .after(&[structural_type_head]),
        table(
            "authored-field-storage-tags",
            &["AuthoredFieldStorage"],
            |reader| refusal(structural_type_wire::decode_authored_field_storage(reader)),
        ),
        table(
            "byte-sequence-carrier-tags",
            &["ByteSequenceCarrier"],
            |reader| refusal(field::decode_byte_sequence_carrier(reader)),
        ),
        table("binding-relevance-tags", &["BindingRelevance"], |reader| {
            refusal(field::decode_structural_field(reader))
        })
        .after(&[&ID, &[0; 8]]),
        table(
            "structural-field-type-tags",
            &["StructuralFieldType"],
            |reader| refusal(field::decode_structural_field_type(reader)),
        ),
        table("structural-access-tags", &["StructuralAccess"], |reader| {
            refusal(signature::decode_structural_access(reader))
        }),
        table(
            "structural-multiplicity-tags",
            &["StructuralMultiplicity"],
            |reader| {
                refusal(crate::structural_wire::structural_result_wire::decode_multiplicity(reader))
            },
        ),
        table(
            "structural-path-segment-tags",
            &["StructuralPathSegment"],
            |reader| refusal(place::decode_qualification_path(reader)),
        )
        .after(&[&ONE]),
        table(
            "canonical-path-segment-tags",
            &["CanonicalStructuralPathSegment"],
            |reader| refusal(field::decode_canonical_structural_field(reader)),
        )
        .after(&[&ID, &ONE]),
        table(
            "content-projection-expression-tags",
            &["ContentProjectionExpression"],
            |reader| {
                refusal(content_projections::decode_content_projection_expression(
                    reader,
                ))
            },
        ),
        table(
            "content-projection-scalar-tags",
            &["ContentProjectionScalar"],
            |reader| refusal(content_projections::decode_capacity_scalar(reader)),
        )
        .after(&[&ONE]),
        table(
            "borrow-boundary-tags",
            &["TerminalBorrowBoundarySource"],
            read::<_, borrow_wire::Boundary>,
        ),
        table(
            "borrow-owner-segment-tags",
            &["TerminalBorrowOwnerSegment"],
            read::<_, borrow_wire::OwnerSegment>,
        ),
        table(
            "borrow-place-segment-tags",
            &["TerminalBorrowPlaceSegment"],
            read::<_, borrow_wire::PlaceSegment>,
        ),
        table(
            "restoration-class-tags",
            &["TerminalReborrowRestorationClass"],
            read::<_, borrow_wire::RestorationClass>,
        ),
        table(
            "boundary-parameter-kind-tags",
            &["BoundaryParameterKind"],
            read::<_, signature::ParameterKind>,
        ),
        table(
            "boundary-result-tags",
            &["BoundaryMachineResult"],
            read::<_, signature::CallResult>,
        ),
        table(
            "boundary-content-guarantee-tags",
            &["BoundaryContentGuarantee"],
            read::<_, signature::ContentGuarantee>,
        ),
        table(
            "retained-borrow-root-tags",
            &["RetainedBorrowPlaceRoot"],
            read::<_, signature::PlaceRoot>,
        ),
        table(
            "retained-borrow-segment-tags",
            &["ContentPlaceSegment"],
            read::<_, signature::PlaceSegment>,
        ),
        table(
            "float-value-type-tags",
            &["ProofOnlyValueType"],
            read::<_, float::ValueType>,
        ),
        table(
            "float-meaning-source-tags",
            &["FloatMeaningSource"],
            read::<_, float::Source>,
        ),
        table("ieee-format-tags", &["IeeeFloatFormat"], |reader| {
            refusal(field::decode_ieee_float_format(reader))
        }),
        table(
            "float-operand-tags",
            &["FloatSemanticApplicationOperand"],
            read::<_, float::ApplicationOperand>,
        ),
        table(
            "float-projection-operation-tags",
            &["FloatMeaningProjectionOperation"],
            read::<_, float::Operation>,
        ),
        table(
            "proposition-binder-kind-tags",
            &["PropositionBinderKind"],
            read::<_, proof_declaration::BinderKind>,
        ),
        table(
            "proposition-evidence-tags",
            &["PropositionEvidence"],
            read::<_, proof_declaration::Evidence>,
        ),
        table(
            "binder-argument-kind-tags",
            &["PropositionBinderArgumentKind"],
            read::<_, proof_declaration::ArgumentKind>,
        ),
        table(
            "proposition-binder-argument-tags",
            &["PropositionBinderArgument"],
            read::<_, proof_declaration::BinderArgument>,
        )
        .after(&[&[1]]),
        table(
            "proposition-evidence-interface-tags",
            &["bool"],
            read::<Option<_>, wire_fields::Optional<proof_declaration::Interface>>,
        ),
        table(
            "evidence-lane-kind-tags",
            &["EvidenceContractLaneKind"],
            read::<_, evidence_wire::LaneKind>,
        ),
        table(
            "ranking-relation-tags",
            &["TerminalProofRankingRelation"],
            read::<_, recursive::Ranking>,
        ),
        table(
            "recursive-call-site-tags",
            &["TerminalProofRecursiveCallSite"],
            read::<_, recursive::CallSite>,
        ),
        table(
            "recursive-transition-lane-tags",
            &["TerminalProofRecursiveTransitionLane"],
            read::<_, recursive::Lane>,
        ),
        table(
            "conformance-parameter-kind-tags",
            &["ClosedConformanceParameterKind"],
            read::<_, closed_conformance_wire::ParameterKind>,
        ),
        table(
            "callable-result-tags",
            &["ClosedConformanceCallableResult"],
            read::<_, closed_conformance_wire::CallableResult>,
        ),
        table(
            "suspension-target-tags",
            &["TerminalSuspensionCallTarget"],
            read::<_, suspension::CallTarget>,
        ),
        table(
            "suspension-place-tags",
            &["TerminalSuspensionPlace"],
            read::<_, suspension::Place>,
        ),
        table(
            "suspension-value-type-tags",
            &["TerminalSuspensionValueType"],
            read::<_, suspension::ValueType>,
        ),
        table(
            "suspension-storage-tags",
            &["TerminalSuspensionStorage"],
            read::<_, suspension::Storage>,
        ),
        table(
            "crash-cause-tags",
            &["CrashCause"],
            read::<_, contract_wire::Cause>,
        ),
        table(
            "crash-route-guard-tags",
            &["CrashRouteGuard"],
            read::<_, contract_wire::RouteGuard>,
        ),
        table(
            "debug-source-origin-tags",
            &["DebugSourceOrigin"],
            |reader| debug_refusal(debug_map::decode_source_origin(reader)),
        ),
        table("debug-subject-tags", &["DebugSubject"], |reader| {
            debug_refusal(debug_map::decode_subject(reader))
        }),
        table(
            "proof-evidence-declaration-kind-tags",
            &["declaration kind"],
            read::<_, proof_evidence::DeclKind>,
        ),
        table(
            "proof-evidence-term-tags",
            &["MathematicalTerm"],
            |reader| refusal(proof_evidence::decode_term(reader, &[])),
        ),
        table(
            "proof-evidence-sort-tags",
            &["MathematicalSort"],
            |reader| refusal(proof_evidence::decode_sort(reader)),
        ),
        table(
            "proof-evidence-level-tags",
            &["MathematicalLevel"],
            |reader| refusal(proof_evidence::decode_level(reader)),
        ),
        table(
            "observation-row-group-tags",
            &["ObservationRowGroup"],
            |reader| {
                observation_refusal(crate::observation_profile::wire::decode_row_group(reader))
            },
        ),
        table(
            "observation-comparison-tags",
            &["ObservationComparisonRule"],
            |reader| {
                observation_refusal(crate::observation_profile::wire::decode_comparison(reader))
            },
        ),
        table(
            "observation-input-kind-tags",
            &["ObservationInputSchema"],
            |reader| {
                observation_refusal(crate::observation_profile::wire::decode_input_schema(
                    reader,
                ))
            },
        ),
        table(
            "observation-result-kind-tags",
            &["ObservationResultSchema"],
            |reader| observation_refusal(crate::observation_profile::wire::decode_result(reader)),
        ),
        table(
            "observation-trap-denotation-tags",
            &["ObservationTrapDenotation"],
            |reader| {
                observation_refusal(crate::observation_profile::wire::decode_trap_denotation(
                    reader,
                ))
            },
        ),
        table(
            "observation-event-kind-tags",
            &["ObservationExternalEventKind"],
            |reader| {
                observation_refusal(crate::observation_profile::wire::decode_event_kind(reader))
            },
        ),
        table(
            "observation-external-completion-tags",
            &["ObservationExternalCompletionKind"],
            |reader| {
                observation_refusal(
                    crate::observation_profile::wire::decode_external_completion_kind(reader),
                )
            },
        ),
        table(
            "oracle-compact-scalar-tags",
            &["OracleCompactScalarTerm"],
            |reader| {
                let tag = *reader.remaining_slice().first()?;
                let mut scratch =
                    psi_declaration_encoding::terms::table::TermTableScratch::default();
                match psi_callable_encoding::oracle_bitstream::read_compact_scalar_term(
                    reader,
                    &mut scratch,
                ) {
                    Err(CodecError::NonCanonicalEncoding) => Some(("OracleCompactScalarTerm", tag)),
                    _ => None,
                }
            },
        ),
        table(
            "mathematical-export-assumption-tags",
            &["NamedMathematicalAssumptionIdentity"],
            |reader| refusal(proof_evidence::decode_named_mathematical_assumption_identity(reader)),
        ),
        table(
            "quotient-scheme-assumption-tags",
            &["QuotientSchemeAssumption"],
            |reader| refusal(proof_evidence::decode_quotient_scheme_assumption(reader)),
        ),
    ]
}

fn debug_refusal<T>(result: Result<T, debug_map::DebugMapError>) -> Refusal {
    match result {
        Err(debug_map::DebugMapError::InvalidTag(space, tag)) => Some((space, tag)),
        _ => None,
    }
}

fn observation_refusal<T>(result: Result<T, crate::ObservationProfileError>) -> Refusal {
    match result {
        Err(crate::ObservationProfileError::InvalidTag(space, tag)) => Some((space, tag)),
        _ => None,
    }
}

#[test]
fn semantic_envelope_row_matches_the_codec() {
    let omega = include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../../../../../source/subsystems/compiler/psi/artifact/wire/codecs/packed/columns.omg"
    ));
    let marker = format!(
        "public const MARKER: u16 = {}u16;",
        crate::WIRE_FORMAT_MARKER
    );
    assert!(
        omega.lines().any(|line| line == marker),
        "Omega semantic marker differs"
    );
    assert_vocabulary_envelope("semantic module", r"`PSITERM\0`", crate::WIRE_FORMAT_MARKER);
}

#[test]
fn operation_evidence_envelope_row_matches_the_codec() {
    let vocabulary = terminal_psi::VocabularyMarker::CURRENT;
    let evidence = crate::EvidenceSeals {
        module: crate::TerminalPsiIdentity {
            vocabulary_marker: vocabulary,
            program_fingerprint: crate::SemanticFingerprint::from_bytes([1; 32]),
        },
        seals: crate::EvidenceSealList::default(),
    };
    let bytes = crate::encode_operation_evidence(&evidence).unwrap();
    assert_eq!(&bytes[..8], b"PSIOEVD\0");
    assert_eq!(&bytes[10..12], &vocabulary.get().to_le_bytes());
    let marker = u16::from_le_bytes([bytes[8], bytes[9]]);
    assert_vocabulary_envelope("operation evidence", r"`PSIOEVD\0`", marker);
}

fn assert_vocabulary_envelope(name: &str, magic: &str, marker: u16) {
    let (_, table) = ENCODING_PAGE
        .split_once("<!-- envelope-markers -->")
        .expect("the wire guide lists its envelope markers");
    let marker = marker.to_string();
    let mut rows = table
        .trim_start()
        .lines()
        .take_while(|row| row.starts_with('|'));
    assert!(
        rows.any(|row| row.trim_matches('|').split('|').map(str::trim).eq([
            name,
            magic,
            marker.as_str(),
            "yes",
        ])),
        "the {name} envelope uses marker {marker} and carries a vocabulary field"
    );
}

#[test]
fn every_marked_tag_table_matches_its_decoder() {
    let drift: Vec<String> = tag_tables().iter().flat_map(TagTable::drift).collect();
    assert!(
        drift.is_empty(),
        "encoding.md disagrees with the codec:\n{}",
        drift.join("\n")
    );
}

#[test]
fn every_marked_tag_table_is_checked_or_explained() {
    let checked: Vec<&str> = tag_tables().iter().map(|table| table.marker).collect();
    let unexplained: Vec<&str> = page_markers()
        .into_iter()
        .filter(|marker| {
            !checked.contains(marker)
                && !UNCHECKED_TABLES
                    .iter()
                    .any(|(unchecked, _)| unchecked == marker)
        })
        .collect();
    assert!(
        unexplained.is_empty(),
        "marked tag tables with no decoder check: {unexplained:?}"
    );
    for (marker, _) in UNCHECKED_TABLES {
        assert!(
            page_markers().contains(marker),
            "`{marker}` is listed as unchecked but the page has no such table"
        );
    }
}

#[test]
fn format_332_retired_tags_fail_closed() {
    use crate::block_wire;
    use crate::module_wire::{float_meaning_wire, suspension_wire};
    use crate::structural_wire::{
        structural_field_wire, structural_place_wire, structural_type_wire,
    };
    use crate::term_wire::scalar_term_wire;

    let retired_operations = [
        34u8, 38, 39, 41, 50, 75, 81, 89, 90, 92, 102, 106, 108, 111, 116, 118, 126, 131, 157, 158,
    ];
    let documented = marked_tables_by_retirement("operation-tags", true).concat();
    for retired_op in retired_operations {
        assert_eq!(
            documented.iter().filter(|&&tag| tag == retired_op).count(),
            1,
            "list retired operation opcode {retired_op} exactly once in encoding.md"
        );
        assert_eq!(
            refusal(block_wire::decode_operation_kind(&mut Reader::new(&[
                retired_op
            ]))),
            Some(("OperationKind", retired_op)),
            "retired operation opcode {retired_op} must fail closed"
        );
    }

    let structural_type_head: Vec<u8> =
        [&[0u8][..], &ID, &[0; 4], &[0; 4], &[0; 4], &[1], &[0]].concat();
    for retired_shape in [12u8, 17, 18, 23] {
        let mut bytes = structural_type_head.clone();
        bytes.push(retired_shape);
        assert_eq!(
            refusal(structural_type_wire::decode_structural_type(
                &mut Reader::new(&bytes)
            )),
            Some(("StructuralTypeShape", retired_shape)),
            "retired structural type shape {retired_shape} must fail closed"
        );
    }

    assert_eq!(
        refusal(structural_type_wire::decode_authored_field_storage(
            &mut Reader::new(&[2])
        )),
        Some(("AuthoredFieldStorage", 2))
    );
    for retired_field in [7u8, 11] {
        assert_eq!(
            refusal(structural_field_wire::decode_structural_field_type(
                &mut Reader::new(&[retired_field])
            )),
            Some(("StructuralFieldType", retired_field))
        );
    }
    assert_eq!(
        refusal(structural_place_wire::decode_structural_place_kind(
            &mut Reader::new(&[7])
        )),
        Some(("StructuralPlaceKind", 7))
    );
    for retired_term in [42u8, 43, 44, 47] {
        let bytes = [&ONE[..], &[retired_term]].concat();
        assert_eq!(
            refusal(scalar_term_wire::decode_scalar_term(&mut Reader::new(
                &bytes
            ))),
            Some(("ScalarTerm", retired_term))
        );
    }
    assert_eq!(
        refusal(float_meaning_wire::Source::read(&mut Reader::new(&[1]))),
        Some(("FloatMeaningSource", 1))
    );
    assert_eq!(
        refusal(suspension_wire::CallTarget::read(&mut Reader::new(&[5]))),
        Some(("TerminalSuspensionCallTarget", 5))
    );
}
