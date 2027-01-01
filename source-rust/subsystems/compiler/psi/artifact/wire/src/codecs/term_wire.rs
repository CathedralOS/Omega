// Wire codecs for propositions, scalar terms, integer math terms, content transformations,
// callable contracts, proof declarations, proof terms, mathematical proof evidence, and scalar
// qualifications. Inline submodules own `contract_wire` (`SuccessorEdge`),
// `mathematical_proof_evidence_wire` (`PSICORE\0` DAG-deduplicated term tables and prefix-order
// universe levels), `proof_term_wire` (bottom-up term tables via `term_table`), and
// `scalar_qualification_wire` (strictly ordered domain, set, and range catalogs); the remaining
// term families are re-exported from `psi_declaration_encoding` and `psi_callable_encoding`.

// `mathematical_proof_evidence_wire` enforces canonical wire bytes on decode via
// `decode_canonical`, and `scalar_qualification_wire::validate` checks strict key ordering and
// non-empty sets; full proof checking and cross-module type resolution live outside the wire
// layer.

pub(crate) use crate::semantic_module::*;

pub(crate) use psi_declaration_encoding::terms::content as content_wire;

pub(crate) mod contract_wire {
    pub(crate) use psi_callable_encoding::contracts::{Contract, Guard, Membership};

    use super::wire_fields::{
        Arguments, CleanupAction, Id, Ids, List, ProofTerms, ScalarTerms, wire_record,
    };
    use terminal_psi::SuccessorEdge;

    wire_record! {
        Successor: SuccessorEdge {
            edge: Id,
            target: Id,
            arguments: Ids,
            erased_arguments: ScalarTerms,
            erased_proof_arguments: ProofTerms,
            structural_arguments: Arguments,
            cleanup_actions: List<CleanupAction>,
        }
    }

    impl super::wire_fields::Field<terminal_psi::SlabItem<SuccessorEdge>> for Successor {
        fn write(
            writer: &mut super::wire::Writer,
            value: &terminal_psi::SlabItem<SuccessorEdge>,
        ) -> Result<(), super::CodecError> {
            <Self as super::wire_fields::Field<SuccessorEdge>>::write(writer, value)
        }
        fn read(
            reader: &mut super::wire::Reader<'_>,
        ) -> Result<terminal_psi::SlabItem<SuccessorEdge>, super::CodecError> {
            <Self as super::wire_fields::Field<SuccessorEdge>>::read(reader)
                .map(terminal_psi::SlabItem::new)
        }
    }

    #[cfg(test)]
    pub(crate) use psi_declaration_encoding::crash_routes::RouteGuard;
    pub(crate) use psi_declaration_encoding::crash_routes::{Bucket, Cause, CrashPredicate};
}

#[cfg(test)]
pub(crate) use psi_declaration_encoding::terms::integer as integer_math_term_wire;

pub(crate) mod mathematical_proof_evidence_wire {
    use mathematical_kernel::{
        Declaration, DeclarationKind, Level, MathematicalProofEvidence, Sort, Term, TermArena,
        TermHandle,
    };

    use super::CodecError;
    use super::wire::{Reader, Writer, bounded_count, decode_canonical, decode_counted};
    use super::wire_fields::{Field, U32, wire_enum};

    // @Volatile: Magic and format marker are pinned against `encoding.md` (verified by
    // `mathematical_actual_round_trips_complete_signature_and_rejects_wire_changes`).
    const MAGIC: &[u8; 8] = b"PSICORE\0";
    const FORMAT_MARKER: u16 = 5;
    // @Volatile: Magic and format marker are pinned against `encoding.md`.
    const NAMED_EXPORTS_MAGIC: &[u8; 8] = b"PSIMEX\0\0";
    const NAMED_EXPORTS_FORMAT_MARKER: u16 = 1;

    pub struct DecodedMathematicalProofEvidence {
        pub arena: TermArena,
        pub proof_evidence: MathematicalProofEvidence,
    }

    /// Identifies one of the 7 primitive set-quotient scheme assumptions in a
    /// portable `PSIMEX\0\0` named mathematical exports section.
    #[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
    pub enum NamedMathematicalQuotientAssumption {
        Quotient,
        Project,
        Set,
        Sound,
        Effective,
        Elim,
        Beta,
    }

    /// Exact trust identity for one explicit mathematical assumption in a
    /// portable `PSIMEX\0\0` named mathematical exports section.
    #[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
    pub enum NamedMathematicalAssumptionIdentity {
        Declared {
            package_identity: Option<semantic_vocabulary::PackageKeyIdentity>,
            module_path: Box<str>,
            canonical_name: Box<str>,
            source_content_digest: [u8; 32],
        },
        QuotientScheme(NamedMathematicalQuotientAssumption),
    }

    /// One explicit kernel assumption paired with its declaration slot in
    /// [`NamedMathematicalExports::declarations`] and exact trust identity.
    #[derive(Debug, Clone, PartialEq, Eq)]
    pub struct NamedMathematicalAssumptionRow {
        pub declaration_index: u32,
        pub identity: NamedMathematicalAssumptionIdentity,
    }

    /// One Build-selected named mathematical export root bound to its
    /// declaration slot in [`NamedMathematicalExports::declarations`] and its
    /// strictly increasing indices into [`NamedMathematicalExports::assumptions`].
    #[derive(Debug, Clone, PartialEq, Eq)]
    pub struct NamedMathematicalExportRoot {
        pub package_identity: Option<semantic_vocabulary::PackageKeyIdentity>,
        pub module_path: Box<str>,
        pub canonical_name: Box<str>,
        pub source_content_digest: [u8; 32],
        pub declaration_index: u32,
        pub assumption_indices: Box<[u32]>,
    }

    /// Decoded payload of the optional versioned `PSIMEX\0\0` named
    /// mathematical exports section inside a `PSIART\0\0` v5 artifact.
    #[derive(Debug, Clone)]
    pub struct NamedMathematicalExports {
        pub arena: TermArena,
        pub declarations: Box<[Declaration]>,
        pub assumptions: Box<[NamedMathematicalAssumptionRow]>,
        pub roots: Box<[NamedMathematicalExportRoot]>,
    }

    pub(crate) fn decode_quotient_scheme_assumption(
        reader: &mut Reader<'_>,
    ) -> Result<NamedMathematicalQuotientAssumption, CodecError> {
        Ok(match reader.u8()? {
            1 => NamedMathematicalQuotientAssumption::Quotient,
            2 => NamedMathematicalQuotientAssumption::Project,
            3 => NamedMathematicalQuotientAssumption::Set,
            4 => NamedMathematicalQuotientAssumption::Sound,
            5 => NamedMathematicalQuotientAssumption::Effective,
            6 => NamedMathematicalQuotientAssumption::Elim,
            7 => NamedMathematicalQuotientAssumption::Beta,
            tag => return Err(CodecError::InvalidTag("QuotientSchemeAssumption", tag)),
        })
    }

    fn encode_quotient_scheme_assumption(
        writer: &mut Writer,
        assumption: NamedMathematicalQuotientAssumption,
    ) {
        let tag = match assumption {
            NamedMathematicalQuotientAssumption::Quotient => 1,
            NamedMathematicalQuotientAssumption::Project => 2,
            NamedMathematicalQuotientAssumption::Set => 3,
            NamedMathematicalQuotientAssumption::Sound => 4,
            NamedMathematicalQuotientAssumption::Effective => 5,
            NamedMathematicalQuotientAssumption::Elim => 6,
            NamedMathematicalQuotientAssumption::Beta => 7,
        };
        writer.u8(tag);
    }

    fn encode_optional_package_identity(
        writer: &mut Writer,
        package_identity: Option<semantic_vocabulary::PackageKeyIdentity>,
    ) {
        match package_identity {
            None => writer.boolean(false),
            Some(identity) => {
                writer.boolean(true);
                writer.bytes(&identity.digest());
            }
        }
    }

    fn decode_optional_package_identity(
        reader: &mut Reader<'_>,
    ) -> Result<Option<semantic_vocabulary::PackageKeyIdentity>, CodecError> {
        if !reader.boolean()? {
            return Ok(None);
        }
        let digest = reader.array::<32>()?;
        let identity = semantic_vocabulary::PackageKeyIdentity::from_digest(digest).ok_or(
            CodecError::MalformedMathematicalProofEvidence(
                "named mathematical export package identity cannot be zero",
            ),
        )?;
        Ok(Some(identity))
    }

    pub(crate) fn decode_named_mathematical_assumption_identity(
        reader: &mut Reader<'_>,
    ) -> Result<NamedMathematicalAssumptionIdentity, CodecError> {
        match reader.u8()? {
            1 => {
                let package_identity = decode_optional_package_identity(reader)?;
                let module_path = Box::<str>::from(reader.str_slice("assumption module path")?);
                let canonical_name =
                    Box::<str>::from(reader.str_slice("assumption canonical name")?);
                let source_content_digest = reader.array::<32>()?;
                Ok(NamedMathematicalAssumptionIdentity::Declared {
                    package_identity,
                    module_path,
                    canonical_name,
                    source_content_digest,
                })
            }
            2 => Ok(NamedMathematicalAssumptionIdentity::QuotientScheme(
                decode_quotient_scheme_assumption(reader)?,
            )),
            tag => Err(CodecError::InvalidTag(
                "NamedMathematicalAssumptionIdentity",
                tag,
            )),
        }
    }

    fn encode_named_mathematical_assumption_identity(
        writer: &mut Writer,
        identity: &NamedMathematicalAssumptionIdentity,
    ) -> Result<(), CodecError> {
        match identity {
            NamedMathematicalAssumptionIdentity::Declared {
                package_identity,
                module_path,
                canonical_name,
                source_content_digest,
            } => {
                writer.u8(1);
                encode_optional_package_identity(writer, *package_identity);
                writer.string("assumption module path", module_path)?;
                writer.string("assumption canonical name", canonical_name)?;
                writer.bytes(source_content_digest);
            }
            NamedMathematicalAssumptionIdentity::QuotientScheme(assumption) => {
                writer.u8(2);
                encode_quotient_scheme_assumption(writer, *assumption);
            }
        }
        Ok(())
    }

    fn validate_named_mathematical_exports(
        exports: &NamedMathematicalExports,
    ) -> Result<(), CodecError> {
        if exports.roots.is_empty() {
            return Err(CodecError::MalformedMathematicalProofEvidence(
                "named mathematical exports section must contain at least one root",
            ));
        }
        let declaration_count = exports.declarations.len();
        let mut previous_assumption_declaration: Option<u32> = None;
        for row in &exports.assumptions {
            let declaration_index = usize::try_from(row.declaration_index).map_err(|_| {
                CodecError::MalformedMathematicalProofEvidence(
                    "assumption declaration index too large",
                )
            })?;
            let declaration = exports.declarations.get(declaration_index).ok_or(
                CodecError::MalformedMathematicalProofEvidence(
                    "assumption declaration index outside shared signature",
                ),
            )?;
            if declaration.body.is_some() {
                return Err(CodecError::MalformedMathematicalProofEvidence(
                    "assumption declaration must be opaque",
                ));
            }
            if let Some(previous) = previous_assumption_declaration
                && row.declaration_index <= previous
            {
                return Err(CodecError::MalformedMathematicalProofEvidence(
                    "named mathematical export assumptions must be strictly ordered by declaration index",
                ));
            }
            previous_assumption_declaration = Some(row.declaration_index);
        }

        let assumption_count = exports.assumptions.len();
        let mut previous_root: Option<(
            Option<semantic_vocabulary::PackageKeyIdentity>,
            &str,
            &str,
        )> = None;
        for root in &exports.roots {
            let root_key = (
                root.package_identity,
                root.module_path.as_ref(),
                root.canonical_name.as_ref(),
            );
            if let Some(previous) = previous_root
                && root_key <= previous
            {
                return Err(CodecError::MalformedMathematicalProofEvidence(
                    "named mathematical export roots must be strictly ordered by canonical identity",
                ));
            }
            previous_root = Some(root_key);

            let declaration_index = usize::try_from(root.declaration_index).map_err(|_| {
                CodecError::MalformedMathematicalProofEvidence("root declaration index too large")
            })?;
            if declaration_index >= declaration_count {
                return Err(CodecError::MalformedMathematicalProofEvidence(
                    "root declaration index outside shared signature",
                ));
            }
            if exports.declarations[declaration_index].body.is_none() {
                return Err(CodecError::MalformedMathematicalProofEvidence(
                    "named mathematical export root must have a transparent body",
                ));
            }
            let mut previous_assumption_index: Option<u32> = None;
            for &assumption_index in &root.assumption_indices {
                let index = usize::try_from(assumption_index).map_err(|_| {
                    CodecError::MalformedMathematicalProofEvidence("assumption index too large")
                })?;
                if index >= assumption_count {
                    return Err(CodecError::MalformedMathematicalProofEvidence(
                        "root assumption index outside assumptions table",
                    ));
                }
                if let Some(previous) = previous_assumption_index
                    && assumption_index <= previous
                {
                    return Err(CodecError::MalformedMathematicalProofEvidence(
                        "root assumption indices must be strictly increasing",
                    ));
                }
                previous_assumption_index = Some(assumption_index);
            }
        }
        Ok(())
    }

    /// Encodes a shared `PSICORE\0` term table and declaration signature using
    /// the exact same postorder DAG and declaration grammar as
    /// [`encode_mathematical_proof_evidence`].
    pub fn encode_shared_mathematical_signature(
        writer: &mut Writer,
        arena: &TermArena,
        declarations: &[Declaration],
    ) -> Result<(), CodecError> {
        let count_offset = writer.reserve_u32();
        let taken_writer = std::mem::take(writer);
        let mut term_writer = MathematicalTermWriter::new(arena, taken_writer);
        for declaration in declarations {
            term_writer.encode_term(declaration.ty)?;
            if let Some(body) = declaration.body {
                term_writer.encode_term(body)?;
            }
        }
        let (returned_writer, by_handle) = term_writer.finish(count_offset);
        *writer = returned_writer;
        let row =
            |handle| encoded_row(&by_handle, handle).expect("encoded term row must be recorded");
        writer.len("shared mathematical signature", declarations.len())?;
        for declaration in declarations {
            writer.u32(declaration.level_arity);
            writer.u32(row(declaration.ty));
            writer.boolean(declaration.body.is_some());
            if let Some(body) = declaration.body {
                writer.u32(row(body));
            }
            DeclKind::write(writer, &declaration.kind)?;
        }
        Ok(())
    }

    /// Decodes a shared `PSICORE\0` term table and declaration signature using
    /// the exact same postorder DAG and declaration grammar as
    /// [`decode_mathematical_proof_evidence`].
    pub fn decode_shared_mathematical_signature(
        reader: &mut Reader<'_>,
    ) -> Result<(TermArena, Box<[Declaration]>), CodecError> {
        let node_count = bounded_count(reader, 1)?;
        let mut arena = TermArena::new();
        let mut handles = Vec::with_capacity(node_count);
        for _ in 0..node_count {
            let term = decode_term(reader, &handles)?;
            handles.push(arena.insert(term));
        }
        // Minimum Declaration: 4 (level_arity) + 4 (ty) + 1 (has_body) + 1 (kind) = 10 bytes.
        let declaration_count = bounded_count(reader, 10)?;
        let mut declarations = Vec::with_capacity(declaration_count);
        for _ in 0..declaration_count {
            declarations.push(Declaration {
                level_arity: reader.u32()?,
                ty: decode_root(reader, &handles)?,
                body: if reader.boolean()? {
                    Some(decode_root(reader, &handles)?)
                } else {
                    None
                },
                kind: DeclKind::read(reader)?,
            });
        }
        Ok((arena, declarations.into_boxed_slice()))
    }

    /// Encodes a canonical version-1 `PSIMEX\0\0` named mathematical exports
    /// section.
    pub fn encode_named_mathematical_exports(
        exports: &NamedMathematicalExports,
    ) -> Result<Vec<u8>, CodecError> {
        validate_named_mathematical_exports(exports)?;
        let mut writer = Writer::default();
        writer.bytes(NAMED_EXPORTS_MAGIC);
        writer.u16(NAMED_EXPORTS_FORMAT_MARKER);
        encode_shared_mathematical_signature(&mut writer, &exports.arena, &exports.declarations)?;
        writer.len(
            "named mathematical export assumptions",
            exports.assumptions.len(),
        )?;
        for row in &exports.assumptions {
            writer.u32(row.declaration_index);
            encode_named_mathematical_assumption_identity(&mut writer, &row.identity)?;
        }
        writer.len("named mathematical export roots", exports.roots.len())?;
        for root in &exports.roots {
            encode_optional_package_identity(&mut writer, root.package_identity);
            writer.string("export root module path", &root.module_path)?;
            writer.string("export root canonical name", &root.canonical_name)?;
            writer.bytes(&root.source_content_digest);
            writer.u32(root.declaration_index);
            writer.len("export root assumptions", root.assumption_indices.len())?;
            for &assumption_index in &root.assumption_indices {
                writer.u32(assumption_index);
            }
        }
        Ok(writer.finish())
    }

    /// Decodes and structurally validates a canonical version-1 `PSIMEX\0\0`
    /// named mathematical exports section without running the proof kernel.
    pub fn decode_named_mathematical_exports(
        bytes: &[u8],
    ) -> Result<NamedMathematicalExports, CodecError> {
        decode_canonical(
            bytes,
            |reader| {
                if reader.take(NAMED_EXPORTS_MAGIC.len())? != NAMED_EXPORTS_MAGIC {
                    return Err(CodecError::InvalidMagic);
                }
                let format_marker = reader.u16()?;
                if format_marker != NAMED_EXPORTS_FORMAT_MARKER {
                    return Err(CodecError::UnsupportedFormatMarker(format_marker));
                }
                let (arena, declarations) = decode_shared_mathematical_signature(reader)?;
                // Minimum assumption row: 4 (declaration_index) + 1 (tag) + 1 (quotient tag) = 6 bytes.
                let assumption_count = bounded_count(reader, 6)?;
                let mut assumptions = Vec::with_capacity(assumption_count);
                for _ in 0..assumption_count {
                    let declaration_index = reader.u32()?;
                    let identity = decode_named_mathematical_assumption_identity(reader)?;
                    assumptions.push(NamedMathematicalAssumptionRow {
                        declaration_index,
                        identity,
                    });
                }
                // Minimum root row: 1 (has_pkg) + 4 (mod_len) + 4 (name_len) + 32 (digest) + 4 (decl) + 4 (assumptions_len) = 49 bytes.
                let root_count = bounded_count(reader, 49)?;
                let mut roots = Vec::with_capacity(root_count);
                for _ in 0..root_count {
                    let package_identity = decode_optional_package_identity(reader)?;
                    let module_path =
                        Box::<str>::from(reader.str_slice("export root module path")?);
                    let canonical_name =
                        Box::<str>::from(reader.str_slice("export root canonical name")?);
                    let source_content_digest = reader.array::<32>()?;
                    let declaration_index = reader.u32()?;
                    let assumption_index_count = bounded_count(reader, 4)?;
                    let mut assumption_indices = Vec::with_capacity(assumption_index_count);
                    for _ in 0..assumption_index_count {
                        assumption_indices.push(reader.u32()?);
                    }
                    roots.push(NamedMathematicalExportRoot {
                        package_identity,
                        module_path,
                        canonical_name,
                        source_content_digest,
                        declaration_index,
                        assumption_indices: assumption_indices.into_boxed_slice(),
                    });
                }
                let decoded = NamedMathematicalExports {
                    arena,
                    declarations,
                    assumptions: assumptions.into_boxed_slice(),
                    roots: roots.into_boxed_slice(),
                };
                validate_named_mathematical_exports(&decoded)?;
                Ok(decoded)
            },
            encode_named_mathematical_exports,
        )
    }

    wire_enum! {
        DeclKind: DeclarationKind, "declaration kind" {
            0 => Ordinary,
            1 => Inductive { num_mutual: U32, mutual_index: U32, num_params: U32, num_constructors: U32 },
            2 => Constructor { inductive: U32, constructor_index: U32 },
            3 => Recursor { inductive: U32 },
        }
    }

    /// Single table for all handle-only and unit `Term` constructors, generating
    /// `children`, row encoding, and row decoding from one definition.
    macro_rules! simple_math_terms {
        (
            unit: [$($u_tag:literal => $u_var:ident),* $(,)?],
            handles: [$($h_tag:literal => $h_var:ident { $($field:ident),+ }),* $(,)?],
        ) => {
            fn visit_simple_children_rev(term: &Term, mut push: impl FnMut(TermHandle)) {
                match *term {
                    $(Term::$h_var { $($field),+ } => {
                        let children = [$($field),+];
                        for child in children.into_iter().rev() {
                            push(child);
                        }
                    })*
                    Term::Dummy | Term::Variable(_) | Term::Sort(_) | Term::Constant { .. }
                    $(| Term::$u_var)* => {}
                }
            }

            fn encode_term_row(
                term: Term,
                index_of: impl Fn(TermHandle) -> u32,
                node: &mut Writer,
            ) -> Result<(), CodecError> {
                match term {
                    Term::Dummy => {
                        return Err(CodecError::MalformedMathematicalProofEvidence(
                            "dummy term cannot be certified",
                        ));
                    }
                    Term::Variable(index) => {
                        node.u8(1);
                        node.u32(index);
                    }
                    Term::Sort(sort) => {
                        node.u8(2);
                        encode_sort(node, sort)?;
                    }
                    Term::Constant { declaration, levels } => {
                        node.u8(20);
                        node.u32(declaration);
                        node.len("constant level arguments", levels.len())?;
                        for level in levels {
                            encode_level(node, level)?;
                        }
                    }
                    $(Term::$u_var => node.u8($u_tag),)*
                    $(Term::$h_var { $($field),+ } => {
                        node.u8($h_tag);
                        $(node.u32(index_of($field));)+
                    })*
                }
                Ok(())
            }

            pub(crate) fn decode_term(
                reader: &mut Reader<'_>,
                handles: &[TermHandle],
            ) -> Result<Term, CodecError> {
                let child = |reader: &mut Reader<'_>| {
                    handle_at(
                        reader,
                        handles,
                        "term child index too large",
                        "term child does not precede its parent",
                    )
                };
                Ok(match reader.u8()? {
                    1 => Term::Variable(reader.u32()?),
                    2 => Term::Sort(decode_sort(reader)?),
                    20 => Term::Constant {
                        declaration: reader.u32()?,
                        levels: decode_counted(reader, decode_level)?,
                    },
                    $($u_tag => Term::$u_var,)*
                    $($h_tag => {
                        $(let $field = child(reader)?;)+
                        Term::$h_var { $($field),+ }
                    })*
                    tag => return Err(CodecError::InvalidTag("MathematicalTerm", tag)),
                })
            }
        };
    }

    simple_math_terms! {
        unit: [10 => Two, 11 => TwoZero, 12 => TwoOne, 21 => Empty],
        handles: [
            3 => Pi { domain, codomain },
            4 => Lambda { domain, body },
            5 => Apply { function, argument },
            6 => Sigma { domain, codomain },
            7 => Pair { first, second },
            8 => Fst { pair },
            9 => Snd { pair },
            13 => CaseTwo { motive, zero_branch, one_branch, scrutinee },
            14 => Id { ty, left, right },
            15 => Refl { ty, value },
            16 => IdEliminate { motive, base, endpoint, proof },
            22 => EmptyEliminate { ty, scrutinee },
            23 => Squash { ty },
            24 => SquashIntro { ty, value },
            25 => SquashEliminate { proposition, function, scrutinee },
            26 => Box { ty },
            27 => BoxIntro { ty, value },
            28 => BoxEliminate { motive, body, scrutinee },
        ],
    }

    pub fn encode_mathematical_proof_evidence(
        arena: &TermArena,
        proof_evidence: &MathematicalProofEvidence,
    ) -> Result<Vec<u8>, CodecError> {
        let mut writer = Writer::default();
        writer.bytes(MAGIC);
        writer.u16(FORMAT_MARKER);
        writer.u32(proof_evidence.level_arity);
        let count_offset = writer.reserve_u32();
        let mut term_writer = MathematicalTermWriter::new(arena, writer);
        for declaration in &proof_evidence.signature {
            term_writer.encode_term(declaration.ty)?;
            if let Some(body) = declaration.body {
                term_writer.encode_term(body)?;
            }
        }
        for &binding in &proof_evidence.context {
            term_writer.encode_term(binding)?;
        }
        term_writer.encode_term(proof_evidence.term)?;
        term_writer.encode_term(proof_evidence.expected)?;

        let (mut writer, by_handle) = term_writer.finish(count_offset);
        let row =
            |handle| encoded_row(&by_handle, handle).expect("encoded term row must be recorded");
        writer.len(
            "mathematical proof evidence signature",
            proof_evidence.signature.len(),
        )?;
        for declaration in &proof_evidence.signature {
            writer.u32(declaration.level_arity);
            writer.u32(row(declaration.ty));
            writer.boolean(declaration.body.is_some());
            if let Some(body) = declaration.body {
                writer.u32(row(body));
            }
            DeclKind::write(&mut writer, &declaration.kind)?;
        }
        writer.len(
            "mathematical proof evidence context",
            proof_evidence.context.len(),
        )?;
        for &binding in &proof_evidence.context {
            writer.u32(row(binding));
        }
        writer.u32(row(proof_evidence.term));
        writer.u32(row(proof_evidence.expected));
        Ok(writer.finish())
    }

    pub fn decode_mathematical_proof_evidence(
        bytes: &[u8],
    ) -> Result<DecodedMathematicalProofEvidence, CodecError> {
        decode_canonical(
            bytes,
            |reader| {
                if reader.take(MAGIC.len())? != MAGIC {
                    return Err(CodecError::InvalidMagic);
                }
                let format_marker = reader.u16()?;
                if format_marker != FORMAT_MARKER {
                    return Err(CodecError::UnsupportedFormatMarker(format_marker));
                }
                let level_arity = reader.u32()?;
                let node_count = bounded_count(reader, 1)?;
                let mut arena = TermArena::new();
                let mut handles = Vec::with_capacity(node_count);
                for _ in 0..node_count {
                    let term = decode_term(reader, &handles)?;
                    handles.push(arena.insert(term));
                }
                // Minimum Declaration: 4 (level_arity) + 4 (ty) + 1 (has_body) + 1 (kind) = 10 bytes.
                let signature_count = bounded_count(reader, 10)?;
                let mut signature = Vec::with_capacity(signature_count);
                for _ in 0..signature_count {
                    signature.push(Declaration {
                        level_arity: reader.u32()?,
                        ty: decode_root(reader, &handles)?,
                        body: if reader.boolean()? {
                            Some(decode_root(reader, &handles)?)
                        } else {
                            None
                        },
                        kind: DeclKind::read(reader)?,
                    });
                }
                // Each context root is a 4-byte u32 term-table index.
                let context_count = bounded_count(reader, 4)?;
                let mut context = Vec::with_capacity(context_count);
                for _ in 0..context_count {
                    context.push(decode_root(reader, &handles)?);
                }
                let term = decode_root(reader, &handles)?;
                let expected = decode_root(reader, &handles)?;
                Ok(DecodedMathematicalProofEvidence {
                    arena,
                    proof_evidence: MathematicalProofEvidence {
                        signature,
                        level_arity,
                        context,
                        term,
                        expected,
                    },
                })
            },
            |decoded| encode_mathematical_proof_evidence(&decoded.arena, &decoded.proof_evidence),
        )
    }

    fn fnv1a64(bytes: &[u8]) -> u64 {
        let mut hash = 14695981039346656037u64;
        for &byte in bytes {
            hash = (hash ^ u64::from(byte)).wrapping_mul(1099511628211u64);
        }
        hash
    }

    enum TermStep {
        Visit(TermHandle),
        Emit(TermHandle),
    }

    // Handle slots and bucket links store row index + 1. Zero means absent,
    // Sparse open-addressed map from `TermHandle::arena_index()` to `row_index + 1`
    // (`0` marks an empty slot). Avoids allocating `O(arena.len())` vectors when
    // encoding a small proof DAG inside a large search arena.
    #[derive(Default)]
    struct HandleRowMap {
        keys: Vec<u32>,
        values: Vec<u32>,
        len: usize,
    }

    impl HandleRowMap {
        #[inline]
        fn hash_key(key: u32) -> usize {
            let mut mixed = key.wrapping_mul(0x9E37_79B1);
            mixed ^= mixed >> 16;
            mixed as usize
        }

        #[inline]
        fn get(&self, handle: TermHandle) -> Option<u32> {
            if self.values.is_empty() {
                return None;
            }
            let key = handle.arena_index();
            let mask = self.values.len() - 1;
            let mut slot = Self::hash_key(key) & mask;
            loop {
                let value = self.values[slot];
                if value == 0 {
                    return None;
                }
                if self.keys[slot] == key {
                    return Some(value - 1);
                }
                slot = (slot + 1) & mask;
            }
        }

        fn grow(&mut self) {
            let new_cap = (self.values.len() * 2).max(64);
            let mask = new_cap - 1;
            let mut next_keys = vec![0u32; new_cap];
            let mut next_values = vec![0u32; new_cap];
            for (&key, &value) in self.keys.iter().zip(self.values.iter()) {
                if value == 0 {
                    continue;
                }
                let mut slot = Self::hash_key(key) & mask;
                while next_values[slot] != 0 {
                    slot = (slot + 1) & mask;
                }
                next_keys[slot] = key;
                next_values[slot] = value;
            }
            self.keys = next_keys;
            self.values = next_values;
        }

        #[inline]
        fn insert(&mut self, handle: TermHandle, link: u32) {
            debug_assert!(link != 0, "encoded row link is 1-based");
            if (self.len + 1) * 2 > self.values.len() {
                self.grow();
            }
            let key = handle.arena_index();
            let mask = self.values.len() - 1;
            let mut slot = Self::hash_key(key) & mask;
            loop {
                let existing = self.values[slot];
                if existing == 0 {
                    self.keys[slot] = key;
                    self.values[slot] = link;
                    self.len += 1;
                    return;
                }
                if self.keys[slot] == key {
                    self.values[slot] = link;
                    return;
                }
                slot = (slot + 1) & mask;
            }
        }
    }

    fn encoded_row(by_handle: &HandleRowMap, handle: TermHandle) -> Option<u32> {
        by_handle.get(handle)
    }

    #[derive(Default)]
    struct TermRow {
        hash: u64,
        end: u32, // Byte offset in the term table (relative to `table_start`) after this row.
        previous: u32, // 1-based link to the previous row in the same hash bucket, or 0 for none.
    }

    struct MathematicalTermWriter<'arena> {
        arena: &'arena TermArena,
        writer: Writer,
        table_start: usize, // Byte offset in `writer` where the term-row table begins.
        row_scratch: Writer, // Reused per-row buffer for hashing and byte-level deduplication.
        pending: Vec<TermStep>,
        by_handle: HandleRowMap, // Maps `TermHandle::arena_index()` to `row_index + 1`.
        // Slot zero supplies the start offset (0) of the first encoded row.
        rows: Vec<TermRow>,
        buckets: Vec<u32>, // Power-of-two hash table of 1-based row links; grown at 50% load.
    }

    impl<'arena> MathematicalTermWriter<'arena> {
        fn new(arena: &'arena TermArena, mut writer: Writer) -> Self {
            Self {
                arena,
                table_start: writer.as_bytes().len(),
                row_scratch: writer.nested(),
                writer,
                pending: Vec::new(),
                by_handle: HandleRowMap::default(),
                rows: vec![TermRow::default()],
                buckets: Vec::new(),
            }
        }

        fn finish(mut self, count_offset: usize) -> (Writer, HandleRowMap) {
            self.writer
                .patch_u32(count_offset, (self.rows.len() - 1) as u32);
            (self.writer, self.by_handle)
        }

        fn grow_buckets(&mut self) {
            let new_bucket_count = (self.buckets.len() * 2).max(64);
            let mask = new_bucket_count - 1;
            self.buckets.clear();
            self.buckets.resize(new_bucket_count, 0);
            for (link, row) in self.rows.iter_mut().enumerate().skip(1) {
                let bucket = (row.hash as usize) & mask;
                row.previous = self.buckets[bucket];
                self.buckets[bucket] = link as u32;
            }
        }

        fn find_row(&self, hash: u64, bytes: &[u8]) -> Option<u32> {
            if self.buckets.is_empty() {
                return None;
            }
            let table = &self.writer.as_bytes()[self.table_start..];
            let mut link = self.buckets[(hash as usize) & (self.buckets.len() - 1)];
            while link != 0 {
                let row = &self.rows[link as usize];
                if row.hash == hash {
                    let start = self.rows[link as usize - 1].end as usize;
                    if &table[start..row.end as usize] == bytes {
                        return Some(link);
                    }
                }
                link = row.previous;
            }
            None
        }

        /// Appends each reachable term once, children before parents.
        fn encode_term(&mut self, handle: TermHandle) -> Result<(), CodecError> {
            self.pending.push(TermStep::Visit(handle));
            while let Some(step) = self.pending.pop() {
                match step {
                    TermStep::Visit(handle) => {
                        if encoded_row(&self.by_handle, handle).is_some() {
                            continue;
                        }
                        let term = self.arena.get(handle);
                        if matches!(term, Term::Dummy) {
                            return Err(CodecError::MalformedMathematicalProofEvidence(
                                "dummy term cannot be certified",
                            ));
                        }
                        self.pending.push(TermStep::Emit(handle));
                        visit_simple_children_rev(&term, |child| {
                            self.pending.push(TermStep::Visit(child))
                        });
                    }
                    TermStep::Emit(handle) => {
                        if encoded_row(&self.by_handle, handle).is_none() {
                            self.emit(handle)?;
                        }
                    }
                }
            }
            Ok(())
        }

        /// Writes one row whose children already have rows.
        fn emit(&mut self, handle: TermHandle) -> Result<(), CodecError> {
            self.row_scratch.clear();
            encode_term_row(
                self.arena.get(handle),
                |child| {
                    encoded_row(&self.by_handle, child).expect("child term must be emitted first")
                },
                &mut self.row_scratch,
            )?;
            let bytes = self.row_scratch.as_bytes();
            let hash = fnv1a64(bytes);
            let link = match self.find_row(hash, bytes) {
                Some(link) => link,
                None => self.append_row(hash)?,
            };
            self.by_handle.insert(handle, link);
            Ok(())
        }

        fn append_row(&mut self, hash: u64) -> Result<u32, CodecError> {
            // Offsets exclude the proof header. Every row starts with a tag,
            // so the checked byte length also bounds the one-based row link.
            let bytes = self.row_scratch.as_bytes();
            let table_len = self.writer.as_bytes().len() - self.table_start;
            let end = table_len
                .checked_add(bytes.len())
                .and_then(|end| u32::try_from(end).ok())
                .ok_or(CodecError::MalformedMathematicalProofEvidence(
                    "mathematical term table exceeds wire limits",
                ))?;
            self.writer.bytes(bytes);
            let link = self.rows.len() as u32;
            if self.rows.len() >= self.buckets.len() / 2 {
                self.grow_buckets();
            }
            let bucket = (hash as usize) & (self.buckets.len() - 1);
            self.rows.push(TermRow {
                hash,
                end,
                previous: self.buckets[bucket],
            });
            self.buckets[bucket] = link;
            Ok(link)
        }
    }

    #[test]
    fn proof_table_count_and_shared_roots_match_the_wire_format() {
        let mut arena = TermArena::new();
        let expected = arena.insert(Term::Two);
        let term = arena.insert(Term::TwoZero);
        let proof = MathematicalProofEvidence {
            signature: Vec::new(),
            level_arity: 3,
            context: vec![expected],
            term,
            expected,
        };
        let bytes = encode_mathematical_proof_evidence(&arena, &proof).unwrap();
        assert_eq!(&bytes[..8], MAGIC);
        assert_eq!(
            &bytes[8..],
            &[
                5, 0, 3, 0, 0, 0, // format marker and level arity
                2, 0, 0, 0, 10, 11, // two nodes, Two then TwoZero
                0, 0, 0, 0, // empty signature
                1, 0, 0, 0, 0, 0, 0, 0, // context contains row zero
                1, 0, 0, 0, 0, 0, 0, 0, // term and expected type
            ]
        );
    }

    #[test]
    fn term_rows_survive_collisions_and_bucket_growth_after_a_header() {
        let mut arena = TermArena::new();
        let unused = arena.insert(Term::Empty);
        // These variable rows share their low seven hash bits.
        let first = arena.insert(Term::Variable(0));
        let second = arena.insert(Term::Variable(128));
        let remaining: Vec<_> = (1..=30)
            .map(|index| arena.insert(Term::Variable(index)))
            .collect();
        let mut writer = Writer::default();
        writer.bytes(MAGIC);
        let mut terms = MathematicalTermWriter::new(&arena, writer);
        terms.encode_term(first).unwrap();
        terms.encode_term(second).unwrap();
        for handle in remaining {
            terms.encode_term(handle).unwrap();
        }
        // Bypass the arena-handle cache to exercise byte equality after rehashing.
        terms.emit(first).unwrap();
        terms.emit(second).unwrap();
        assert_eq!(terms.rows.len() - 1, 32);
        assert_eq!(encoded_row(&terms.by_handle, unused), None);
        assert_eq!(encoded_row(&terms.by_handle, first), Some(0));
        assert_eq!(encoded_row(&terms.by_handle, second), Some(1));
        let rows = &terms.writer.as_bytes()[MAGIC.len()..];
        assert_eq!(rows.len(), 32 * 5);
        assert_eq!(&rows[..10], &[1, 0, 0, 0, 0, 1, 128, 0, 0, 0]);
    }

    #[test]
    fn mathematical_term_writer_maps_sparse_high_index_handles_without_dense_allocation() {
        let mut arena = TermArena::new();
        for index in 0..4_096 {
            arena.insert(Term::Variable(index));
        }
        let target = arena.insert(Term::Variable(4_096));
        let mut writer = Writer::default();
        writer.bytes(MAGIC);
        let mut terms = MathematicalTermWriter::new(&arena, writer);
        terms.encode_term(target).unwrap();
        assert_eq!(terms.rows.len() - 1, 1);
        assert_eq!(encoded_row(&terms.by_handle, target), Some(0));
        assert!(
            terms.by_handle.values.len() <= 128,
            "sparse HandleRowMap must stay proportional to encoded terms, got {} slots",
            terms.by_handle.values.len()
        );
    }

    #[test]
    fn named_mathematical_exports_round_trip_and_reject_invalid_forms() {
        let mut arena = TermArena::new();
        let two = arena.insert(Term::Two);
        let two_zero = arena.insert(Term::TwoZero);
        let declarations = vec![
            Declaration {
                level_arity: 0,
                ty: two,
                body: None,
                kind: DeclarationKind::Ordinary,
            },
            Declaration {
                level_arity: 0,
                ty: two,
                body: Some(two_zero),
                kind: DeclarationKind::Ordinary,
            },
        ]
        .into_boxed_slice();
        let pkg = semantic_vocabulary::PackageKeyIdentity::from_digest([0x33; 32]);
        let exports = NamedMathematicalExports {
            arena,
            declarations,
            assumptions: vec![NamedMathematicalAssumptionRow {
                declaration_index: 0,
                identity: NamedMathematicalAssumptionIdentity::Declared {
                    package_identity: pkg,
                    module_path: Box::from("cantor.omg"),
                    canonical_name: Box::from("axiom_choice"),
                    source_content_digest: [0x11; 32],
                },
            }]
            .into_boxed_slice(),
            roots: vec![NamedMathematicalExportRoot {
                package_identity: pkg,
                module_path: Box::from("cantor.omg"),
                canonical_name: Box::from("diagonal"),
                source_content_digest: [0x22; 32],
                declaration_index: 1,
                assumption_indices: vec![0].into_boxed_slice(),
            }]
            .into_boxed_slice(),
        };

        let bytes = encode_named_mathematical_exports(&exports).unwrap();
        assert_eq!(&bytes[..8], NAMED_EXPORTS_MAGIC);
        assert_eq!(u16::from_le_bytes([bytes[8], bytes[9]]), 1);
        let decoded = decode_named_mathematical_exports(&bytes).unwrap();
        assert_eq!(encode_named_mathematical_exports(&decoded).unwrap(), bytes);
        assert_eq!(decoded.assumptions, exports.assumptions);
        assert_eq!(decoded.roots, exports.roots);

        // Negative twin: unknown version fails closed.
        let mut bad_version = bytes.clone();
        bad_version[8..10].copy_from_slice(&2u16.to_le_bytes());
        assert!(matches!(
            decode_named_mathematical_exports(&bad_version),
            Err(CodecError::UnsupportedFormatMarker(2))
        ));

        // Negative twin: tampered byte inside payload fails closed.
        let mut tampered = bytes.clone();
        let last = tampered.len() - 1;
        tampered[last] ^= 0x01;
        assert!(decode_named_mathematical_exports(&tampered).is_err());

        // Negative twin: out-of-bounds declaration_index rejected.
        let mut bad_decl = decoded.clone();
        bad_decl.roots[0].declaration_index = 99;
        assert!(encode_named_mathematical_exports(&bad_decl).is_err());

        // Negative twin: out-of-bounds assumption_index rejected.
        let mut bad_assumption = decoded.clone();
        bad_assumption.roots[0].assumption_indices = vec![5].into_boxed_slice();
        assert!(encode_named_mathematical_exports(&bad_assumption).is_err());

        // Negative twin: non-canonical root order rejected.
        let mut unsorted_roots = decoded.clone();
        let mut earlier = unsorted_roots.roots[0].clone();
        earlier.canonical_name = Box::from("alpha");
        unsorted_roots.roots = vec![unsorted_roots.roots[0].clone(), earlier].into_boxed_slice();
        assert!(encode_named_mathematical_exports(&unsorted_roots).is_err());
    }

    fn encode_sort(writer: &mut Writer, sort: Sort) -> Result<(), CodecError> {
        writer.u8(match sort {
            Sort::Type(_) => 1,
            Sort::Strict(_) => 2,
        });
        encode_level(writer, sort.level())
    }

    /// Levels stay inline in prefix order: constructor tag, then operands.
    fn encode_level(writer: &mut Writer, level: Level) -> Result<(), CodecError> {
        let mut pending = vec![&level];
        while let Some(level) = pending.pop() {
            match level {
                Level::Constant(value) => {
                    writer.u8(1);
                    writer.u32(*value);
                }
                Level::Parameter(index) => {
                    writer.u8(2);
                    writer.u32(*index);
                }
                Level::Successor(inner) => {
                    writer.u8(3);
                    pending.push(inner);
                }
                Level::Maximum(left, right) => {
                    writer.u8(4);
                    pending.push(right);
                    pending.push(left);
                }
            }
        }
        Ok(())
    }

    pub(crate) fn decode_sort(reader: &mut Reader<'_>) -> Result<Sort, CodecError> {
        Ok(match reader.u8()? {
            1 => Sort::Type(decode_level(reader)?),
            2 => Sort::Strict(decode_level(reader)?),
            tag => return Err(CodecError::InvalidTag("MathematicalSort", tag)),
        })
    }

    /// Reads a prefix-order level with an explicit stack of unfinished
    /// constructors, so nesting is bounded only by the bytes present.
    pub(crate) fn decode_level(reader: &mut Reader<'_>) -> Result<Level, CodecError> {
        enum Frame {
            Successor,
            MaximumLeft,
            MaximumRight(Level),
        }
        let mut frames = Vec::new();
        loop {
            let mut value = match reader.u8()? {
                1 => Level::Constant(reader.u32()?),
                2 => Level::Parameter(reader.u32()?),
                3 => {
                    frames.push(Frame::Successor);
                    continue;
                }
                4 => {
                    frames.push(Frame::MaximumLeft);
                    continue;
                }
                tag => return Err(CodecError::InvalidTag("MathematicalLevel", tag)),
            };
            loop {
                let Some(frame) = frames.pop() else {
                    return Ok(value);
                };
                match frame {
                    Frame::Successor => value = Level::Successor(Box::new(value)),
                    Frame::MaximumLeft => {
                        frames.push(Frame::MaximumRight(value));
                        break;
                    }
                    Frame::MaximumRight(left) => {
                        value = Level::Maximum(Box::new(left), Box::new(value));
                    }
                }
            }
        }
    }

    fn handle_at(
        reader: &mut Reader<'_>,
        handles: &[TermHandle],
        overflow_reason: &'static str,
        bounds_reason: &'static str,
    ) -> Result<TermHandle, CodecError> {
        let index = usize::try_from(reader.u32()?)
            .map_err(|_| CodecError::MalformedMathematicalProofEvidence(overflow_reason))?;
        handles
            .get(index)
            .copied()
            .ok_or(CodecError::MalformedMathematicalProofEvidence(
                bounds_reason,
            ))
    }

    fn decode_root(
        reader: &mut Reader<'_>,
        handles: &[TermHandle],
    ) -> Result<TermHandle, CodecError> {
        handle_at(
            reader,
            handles,
            "root index too large",
            "root index outside the term table",
        )
    }

    #[cfg(test)]
    mod level_worklist_tests {
        use super::*;

        #[test]
        fn inline_level_bytes_preserve_constructor_and_argument_order() {
            let level = Level::Maximum(
                Box::new(Level::Constant(17)),
                Box::new(Level::Successor(Box::new(Level::Parameter(3)))),
            );
            let mut writer = Writer::default();
            encode_level(&mut writer, level).unwrap();
            assert_eq!(writer.finish(), vec![4, 1, 17, 0, 0, 0, 3, 2, 3, 0, 0, 0]);
        }

        #[test]
        fn deep_levels_round_trip_on_the_default_stack() {
            std::thread::spawn(|| {
                let mut deep = Level::Parameter(0);
                for _ in 0..131_072 {
                    deep = Level::Successor(Box::new(deep));
                }
                deep = Level::Maximum(Box::new(deep), Box::new(Level::Constant(1)));
                let mut writer = Writer::default();
                encode_level(&mut writer, deep.clone()).unwrap();
                let bytes = writer.finish();
                let mut reader = Reader::new(&bytes);
                assert_eq!(decode_level(&mut reader).unwrap(), deep);
                assert_eq!(reader.remaining(), 0);
                let truncated = vec![3; 131_072];
                assert!(matches!(
                    decode_level(&mut Reader::new(&truncated)),
                    Err(CodecError::UnexpectedEnd)
                ));
            })
            .join()
            .expect("level codec and cleanup use the default stack");
        }
    }
}

pub(crate) use psi_callable_encoding::proof_declarations as proof_declaration_wire;

pub(crate) mod proof_term_wire {
    use semantic_vocabulary::{MathematicalArgument, ProofFormalScope, ProofTerm, ProofTermField};

    use super::CodecError;
    use super::wire::{Reader, Writer, bounded_count, decode_bytes, decode_counted};
    use super::wire_fields::{Field, List, Optional, ScalarTermField, Text, wire_enum};
    use crate::term_table::{
        ChildSink, TableChildren, TermEncoding, decode_term_table, encode_term_table,
    };

    pub(crate) use psi_callable_encoding::contracts::{decode_proof_formals, encode_proof_formals};

    // @Volatile: Proof-term row tags 1..=9 are fixed by `encoding.md`. Tag 8 (mixed) is emitted
    // only when at least one argument is a scalar term so formal-only applications stay compact
    // under tag 6 and keep one canonical encoding.
    const PROOF_TERM_CONSTRUCTION: u8 = 1;
    const PROOF_TERM_FORMAL: u8 = 2;
    const PROOF_TERM_SCALAR: u8 = 3;
    const PROOF_TERM_ARRAY: u8 = 4;
    const PROOF_TERM_MATHEMATICAL: u8 = 5;
    const PROOF_TERM_MATHEMATICAL_APPLICATION: u8 = 6;
    const PROOF_TERM_INVOCATION_FORMAL: u8 = 7;
    const PROOF_TERM_MIXED_MATHEMATICAL_APPLICATION: u8 = 8;
    const PROOF_TERM_PROJECTION: u8 = 9;

    wire_enum! {
        FormalScope: ProofFormalScope, "proof formal scope" {
            0 => Block,
            1 => Invocation,
        }
    }

    pub(crate) fn encode_proof_terms(
        writer: &mut Writer,
        terms: &[ProofTerm],
    ) -> Result<(), CodecError> {
        writer.counted("proof terms", terms, encode_term_table::<ProofTermTable>)
    }

    pub(crate) fn decode_proof_terms(
        reader: &mut Reader<'_>,
    ) -> Result<Vec<ProofTerm>, CodecError> {
        decode_counted(reader, decode_term_table::<ProofTermTable>)
    }

    struct ProofTermTable;

    impl TermEncoding for ProofTermTable {
        type Term = ProofTerm;
        const LABEL: &'static str = "proof term";

        fn children<'term>(term: &'term Self::Term, children: &mut ChildSink<'term, Self::Term>) {
            match term {
                ProofTerm::Construction { fields, .. } => {
                    children.extend(fields.iter().map(|field| &field.term))
                }
                ProofTerm::Array { elements, .. } => children.extend(elements),
                ProofTerm::Mathematical { .. }
                | ProofTerm::MathematicalApplication { .. }
                | ProofTerm::Formal { .. }
                | ProofTerm::InvocationFormal { .. }
                | ProofTerm::Scalar(_)
                | ProofTerm::Projection { .. } => {}
            }
        }

        fn write_row(term: &Self::Term, writer: &mut Writer) -> Result<(), CodecError> {
            write_proof_row(writer, term)
        }

        fn read_row(
            reader: &mut Reader<'_>,
            children: &mut TableChildren<'_, Self::Term>,
        ) -> Result<Self::Term, CodecError> {
            let term = read_proof_row(reader, children)?;
            term.validate_node()
                .map_err(CodecError::MalformedProposition)?;
            Ok(term)
        }
    }

    /// One row; a construction's field names and an array's length precede
    /// the member handles.
    fn write_proof_row(writer: &mut Writer, term: &ProofTerm) -> Result<(), CodecError> {
        match term {
            ProofTerm::Mathematical {
                type_identity,
                proof_evidence,
            } => {
                writer.u8(PROOF_TERM_MATHEMATICAL);
                writer.string("proof term type identity", type_identity)?;
                writer.len("mathematical proof evidence", proof_evidence.len())?;
                writer.bytes(proof_evidence);
            }
            ProofTerm::MathematicalApplication {
                type_identity,
                proof_evidence,
                arguments,
                formal_scope,
            } => {
                let mixed = arguments
                    .iter()
                    .any(|argument| matches!(argument, MathematicalArgument::Scalar { .. }));
                writer.u8(if mixed {
                    PROOF_TERM_MIXED_MATHEMATICAL_APPLICATION
                } else {
                    PROOF_TERM_MATHEMATICAL_APPLICATION
                });
                writer.string("proof term type identity", type_identity)?;
                writer.len("mathematical function proof evidence", proof_evidence.len())?;
                writer.bytes(proof_evidence);
                FormalScope::write(writer, formal_scope)?;
                writer.len("mathematical function arguments", arguments.len())?;
                for argument in arguments {
                    match argument {
                        MathematicalArgument::Formal { position } => {
                            if mixed {
                                writer.u8(0);
                            }
                            writer.u32(*position);
                        }
                        MathematicalArgument::Scalar {
                            type_identity,
                            term,
                        } => {
                            writer.u8(1);
                            writer.string("mathematical scalar source carrier", type_identity)?;
                            ScalarTermField::write(writer, term)?;
                        }
                    }
                }
            }
            ProofTerm::Construction {
                type_identity,
                case_identity,
                fields,
            } => {
                writer.u8(PROOF_TERM_CONSTRUCTION);
                writer.string("proof term type identity", type_identity)?;
                Optional::<Text>::write(writer, case_identity)?;
                writer.len("proof term fields", fields.len())?;
                for field in fields {
                    writer.string("proof term field identity", &field.field_identity)?;
                }
            }
            ProofTerm::Array {
                type_identity,
                elements,
            } => {
                writer.u8(PROOF_TERM_ARRAY);
                writer.string("proof term type identity", type_identity)?;
                writer.len("proof array elements", elements.len())?;
            }
            ProofTerm::Formal { position } => {
                writer.u8(PROOF_TERM_FORMAL);
                writer.u32(*position);
            }
            ProofTerm::InvocationFormal { position } => {
                writer.u8(PROOF_TERM_INVOCATION_FORMAL);
                writer.u32(*position);
            }
            ProofTerm::Scalar(scalar) => {
                writer.u8(PROOF_TERM_SCALAR);
                ScalarTermField::write(writer, scalar)?;
            }
            ProofTerm::Projection {
                type_identity,
                formal_position,
                fields,
            } => {
                writer.u8(PROOF_TERM_PROJECTION);
                writer.string("proof term type identity", type_identity)?;
                writer.u32(*formal_position);
                List::<Text>::write(writer, fields)?;
            }
        }
        Ok(())
    }

    fn read_proof_row(
        reader: &mut Reader<'_>,
        children: &mut TableChildren<'_, ProofTerm>,
    ) -> Result<ProofTerm, CodecError> {
        let read_evidence = |reader: &mut Reader<'_>| -> Result<Vec<u8>, CodecError> {
            let proof_evidence = decode_bytes(reader)?;
            super::mathematical_proof_evidence_wire::decode_mathematical_proof_evidence(
                &proof_evidence,
            )?;
            Ok(proof_evidence)
        };
        Ok(match reader.u8()? {
            PROOF_TERM_MATHEMATICAL => ProofTerm::Mathematical {
                type_identity: reader.arc_str("proof term type identity")?,
                proof_evidence: read_evidence(reader)?,
            },
            tag @ (PROOF_TERM_MATHEMATICAL_APPLICATION
            | PROOF_TERM_MIXED_MATHEMATICAL_APPLICATION) => {
                let type_identity = reader.arc_str("proof term type identity")?;
                let proof_evidence = read_evidence(reader)?;
                let formal_scope = FormalScope::read(reader)?;
                let mixed = tag == PROOF_TERM_MIXED_MATHEMATICAL_APPLICATION;
                let count = bounded_count(reader, if mixed { 5 } else { 4 })?;
                let mut arguments = Vec::with_capacity(count);
                let mut has_scalar = false;
                for _ in 0..count {
                    let kind = if mixed { reader.u8()? } else { 0 };
                    arguments.push(match kind {
                        0 => MathematicalArgument::Formal {
                            position: reader.u32()?,
                        },
                        1 => {
                            has_scalar = true;
                            MathematicalArgument::Scalar {
                                type_identity: reader
                                    .arc_str("mathematical scalar source carrier")?,
                                term: ScalarTermField::read(reader)?,
                            }
                        }
                        tag => {
                            return Err(CodecError::InvalidTag("mathematical argument kind", tag));
                        }
                    });
                }
                if mixed && !has_scalar {
                    return Err(CodecError::NonCanonicalEncoding);
                }
                ProofTerm::MathematicalApplication {
                    type_identity,
                    proof_evidence,
                    arguments,
                    formal_scope,
                }
            }
            PROOF_TERM_CONSTRUCTION => {
                let type_identity = reader.arc_str("proof term type identity")?;
                let case_identity = Optional::<Text>::read(reader)?;
                let identities: Vec<std::sync::Arc<str>> = List::<Text>::read(reader)?;
                let terms = children.take(reader, identities.len())?;
                let fields = identities
                    .into_iter()
                    .zip(terms)
                    .map(|(field_identity, term)| ProofTermField {
                        field_identity,
                        term,
                    })
                    .collect();
                ProofTerm::Construction {
                    type_identity,
                    case_identity,
                    fields,
                }
            }
            PROOF_TERM_ARRAY => {
                let type_identity = reader.arc_str("proof term type identity")?;
                let count = bounded_count(reader, 4)?;
                ProofTerm::Array {
                    type_identity,
                    elements: children.take(reader, count)?,
                }
            }
            PROOF_TERM_FORMAL => ProofTerm::Formal {
                position: reader.u32()?,
            },
            PROOF_TERM_INVOCATION_FORMAL => ProofTerm::InvocationFormal {
                position: reader.u32()?,
            },
            PROOF_TERM_SCALAR => ProofTerm::Scalar(ScalarTermField::read(reader)?),
            PROOF_TERM_PROJECTION => ProofTerm::Projection {
                type_identity: reader.arc_str("proof term type identity")?,
                formal_position: reader.u32()?,
                fields: List::<Text>::read(reader)?,
            },
            tag => return Err(CodecError::InvalidTag("proof term", tag)),
        })
    }

    #[cfg(test)]
    mod mathematical_tests {
        use super::super::mathematical_proof_evidence_wire::encode_mathematical_proof_evidence;

        use super::*;
        use mathematical_kernel::{Declaration, MathematicalProofEvidence, Term, TermArena};

        #[test]
        fn mixed_application_wire_tags_and_argument_roster_are_explicit() {
            let mut arena = TermArena::new();
            let two = arena.insert(Term::Two);
            let zero = arena.insert(Term::TwoZero);
            let proof_evidence = encode_mathematical_proof_evidence(
                &arena,
                &MathematicalProofEvidence {
                    signature: vec![],
                    level_arity: 0,
                    context: vec![],
                    term: zero,
                    expected: two,
                },
            )
            .unwrap();
            let term = ProofTerm::MathematicalApplication {
                type_identity: "Example".into(),
                proof_evidence,
                arguments: vec![
                    MathematicalArgument::Scalar {
                        type_identity: "Primitive".into(),
                        term: semantic_vocabulary::ScalarTerm::Value {
                            id: semantic_vocabulary::ValueId::new(1).unwrap(),
                            scalar_type: semantic_vocabulary::ScalarType::BooleanBits(
                                semantic_vocabulary::BooleanWidth::BYTE,
                            ),
                        },
                    },
                    MathematicalArgument::Formal { position: 0 },
                ],
                formal_scope: ProofFormalScope::Invocation,
            };
            let mut writer = Writer::default();
            encode_proof_terms(&mut writer, std::slice::from_ref(&term)).unwrap();
            let encoded = writer.finish();
            assert_eq!(encoded[8], PROOF_TERM_MIXED_MATHEMATICAL_APPLICATION);
            assert_eq!(
                decode_proof_terms(&mut Reader::new(&encoded)).unwrap(),
                vec![term]
            );
            let mut prefix = Reader::new(&encoded);
            assert_eq!(prefix.count().unwrap(), 1);
            assert_eq!(prefix.count().unwrap(), 1, "a one-row proof-term table");
            prefix.u8().unwrap();
            prefix.string("identity").unwrap();
            let bytes = prefix.count().unwrap() as usize;
            prefix.take(bytes).unwrap();
            prefix.u8().unwrap();
            prefix.count().unwrap();
            let argument_offset = encoded.len() - prefix.remaining();
            let mut changed = encoded.clone();
            changed[argument_offset] = 255;
            assert!(matches!(
                decode_proof_terms(&mut Reader::new(&changed)),
                Err(CodecError::InvalidTag("mathematical argument kind", 255))
            ));
            let mut missing = encoded.clone();
            missing.pop();
            assert!(decode_proof_terms(&mut Reader::new(&missing)).is_err());
            let mut erased_only = decode_proof_terms(&mut Reader::new(&encoded)).unwrap();
            let ProofTerm::MathematicalApplication { arguments, .. } = &mut erased_only[0] else {
                panic!("expected mathematical application");
            };
            arguments.retain(|argument| matches!(argument, MathematicalArgument::Formal { .. }));
            let mut writer = Writer::default();
            encode_proof_terms(&mut writer, &erased_only).unwrap();
            let erased_bytes = writer.finish();
            assert_eq!(erased_bytes[8], PROOF_TERM_MATHEMATICAL_APPLICATION);
            let mut alternative = erased_bytes.clone();
            alternative[8] = PROOF_TERM_MIXED_MATHEMATICAL_APPLICATION;
            alternative.insert(argument_offset, 0);
            assert_eq!(
                decode_proof_terms(&mut Reader::new(&alternative)),
                Err(CodecError::NonCanonicalEncoding),
                "mixed application tag without any scalar argument is non-canonical"
            );
            let mut count_overflow = encoded.clone();
            count_overflow[argument_offset - 4..argument_offset]
                .copy_from_slice(&u32::MAX.to_le_bytes());
            assert!(matches!(
                decode_proof_terms(&mut Reader::new(&count_overflow)),
                Err(CodecError::UnexpectedEnd)
            ));
        }

        #[test]
        fn mathematical_actual_round_trips_complete_signature_and_rejects_wire_changes() {
            let mut arena = TermArena::new();
            let two = arena.insert(Term::Two);
            let zero = arena.insert(Term::TwoZero);
            let declaration = Declaration::assumption(0, two);
            let subject = arena.insert(Term::Constant {
                declaration: 0,
                levels: vec![],
            });
            let proof_evidence = MathematicalProofEvidence {
                signature: vec![declaration],
                level_arity: 0,
                context: vec![],
                term: subject,
                expected: two,
            };
            let bytes = encode_mathematical_proof_evidence(&arena, &proof_evidence).unwrap();
            let marker = u16::from_le_bytes([bytes[8], bytes[9]]);
            let row = format!(r"| mathematical proof evidence | `PSICORE\0` | {marker} | no |");
            assert!(
                include_str!("../../encoding.md")
                    .lines()
                    .any(|line| line == row)
            );
            let term = ProofTerm::Mathematical {
                type_identity: "Example<0>".into(),
                proof_evidence: bytes,
            };
            let mut writer = Writer::default();
            encode_proof_terms(&mut writer, std::slice::from_ref(&term)).unwrap();
            let encoded = writer.finish();
            let mut reader = Reader::new(&encoded);
            assert_eq!(decode_proof_terms(&mut reader).unwrap(), vec![term]);
            assert_eq!(reader.remaining(), 0);

            let mut changed = encoded.clone();
            changed.pop();
            assert!(decode_proof_terms(&mut Reader::new(&changed)).is_err());
            let empty = ProofTerm::Mathematical {
                type_identity: "".into(),
                proof_evidence: encode_mathematical_proof_evidence(
                    &arena,
                    &MathematicalProofEvidence {
                        term: zero,
                        ..proof_evidence
                    },
                )
                .unwrap(),
            };
            let mut writer = Writer::default();
            encode_proof_terms(&mut writer, &[empty]).unwrap();
            assert!(decode_proof_terms(&mut Reader::new(&writer.finish())).is_err());
        }
    }
}

pub(crate) use psi_declaration_encoding::terms::proposition as proposition_wire;

pub(crate) mod scalar_qualification_wire {
    use super::CodecError;
    use super::module_wire::declaration_wire::{
        decode_access_policy, decode_establishment_routes, decode_required_memberships,
        encode_access_policy, encode_establishment_routes, encode_required_memberships,
    };
    use super::wire::{Reader, Writer, require_increasing, strictly_increasing};
    use super::wire_fields::{
        Field, Flag, Float, Id, Ids, Index, Integer, IntegerTypeField, List, Optional, Proposition,
        QualificationSet as SetId, Scalar, U32, delegated_fields, wire_enum, wire_record,
    };
    use psi_declaration_encoding::results::QualifiedScalar;
    use terminal_psi::{
        ScalarDomainDeclaration, ScalarDomainPredicate, ScalarFieldQualification, ScalarFloatRange,
        ScalarIntegerRange, ScalarPrimitiveQualification, ScalarQualificationCatalog,
        ScalarQualificationCoercion, ScalarQualificationSet, ScalarReturnOrigin,
        ScalarReturnQualification, ScalarReturnSite,
    };

    #[cfg(test)]
    use semantic_vocabulary::ScalarQualificationSetId;
    #[cfg(test)]
    use terminal_psi::TerminalIdentityIndex;

    delegated_fields! {
        RequiredMemberships: Option<Vec<semantic_vocabulary::DomainSemanticId>>
            => encode_required_memberships, decode_required_memberships;
        EstablishmentRoutes: Option<Vec<terminal_psi::ScalarDomainEstablishmentRoute>>
            => encode_establishment_routes, decode_establishment_routes;
        AccessPolicy: Option<terminal_psi::StructuralDomainAccessPlan>
            => encode_access_policy, decode_access_policy;
    }

    wire_enum! {
        ReturnSite: ScalarReturnSite, "ScalarReturnSite" {
            0 => NormalExit,
            1 => Completion { argument_ordinal: U32 },
        }
        ReturnOrigin: ScalarReturnOrigin, "ScalarReturnOrigin" {
            0 => Forwarded,
            1 => Established { route: U32 },
            2 => Vacuous,
            3 => Proved,
        }
    }

    wire_record! {
        DomainPredicate: ScalarDomainPredicate { subject: Id, proposition: Proposition }
        Domain: ScalarDomainDeclaration {
            id: Id,
            semantic_domain: Id,
            required_memberships: RequiredMemberships,
            identity: Index,
            carrier: Scalar,
            predicate: Optional<DomainPredicate>,
            establishment_routes: EstablishmentRoutes,
            access_policy: AccessPolicy,
        }
        ReturnQualification: ScalarReturnQualification {
            machine: Id,
            edge: Id,
            source: Id,
            result: Id,
            site: ReturnSite,
            domain: Id,
            origins: List<ReturnOrigin>,
        }
        QualificationSet: ScalarQualificationSet { id: SetId, domains: Ids }
        FieldQualification: ScalarFieldQualification { field: Id, value_type: QualifiedScalar }
        PrimitiveQualification: ScalarPrimitiveQualification {
            structural_type: Id,
            value_type: QualifiedScalar,
        }
        Coercion: ScalarQualificationCoercion {
            machine: Id,
            edge: Id,
            argument_ordinal: U32,
            source: Id,
            destination: Id,
        }
        FloatRange: ScalarFloatRange {
            machine: Id,
            parameter: Id,
            minimum: Float,
            maximum: Float,
            maximum_inclusive: Flag,
        }
        IntegerRange: ScalarIntegerRange {
            machine: Id,
            parameter: Id,
            integer_type: IntegerTypeField,
            minimum: Integer,
            maximum: Integer,
        }
        Catalog: ScalarQualificationCatalog {
            domains: List<Domain>,
            returns: List<ReturnQualification>,
            sets: List<QualificationSet>,
            fields: List<FieldQualification>,
            primitives: List<PrimitiveQualification>,
            coercions: List<Coercion>,
            float_entry_ranges: List<FloatRange>,
            integer_entry_ranges: List<IntegerRange>,
        }
    }

    pub(crate) fn encode(
        writer: &mut Writer,
        catalog: &ScalarQualificationCatalog,
    ) -> Result<(), CodecError> {
        Catalog::write(writer, catalog)
    }

    pub(crate) fn decode(
        reader: &mut Reader<'_>,
    ) -> Result<ScalarQualificationCatalog, CodecError> {
        Catalog::read(reader)
    }

    pub(crate) fn validate(catalog: &ScalarQualificationCatalog) -> Result<(), CodecError> {
        require_increasing(
            catalog.primitives.iter().map(|row| row.structural_type),
            "scalar primitive qualifications",
        )?;
        require_increasing(
            catalog.fields.iter().map(|row| row.field),
            "scalar field qualifications",
        )?;
        require_increasing(
            catalog
                .returns
                .iter()
                .map(|row| (row.machine, row.edge, row.domain)),
            "scalar return qualifications",
        )?;
        for returned in &catalog.returns {
            if returned.origins.is_empty() || !strictly_increasing(returned.origins.iter()) {
                return Err(CodecError::NonCanonicalOrder("scalar return origins"));
            }
        }
        require_increasing(
            catalog.domains.iter().map(|domain| domain.id),
            "scalar domains",
        )?;
        for domain in &catalog.domains {
            let routes = domain.establishment_routes.as_deref().unwrap_or_default();
            require_increasing(routes.iter(), "scalar domain establishment routes")?;
            if routes.iter().any(|route| route.identity().is_absent()) {
                return Err(CodecError::NonCanonicalEncoding);
            }
        }
        require_increasing(
            catalog.sets.iter().map(|set| set.id),
            "scalar qualification sets",
        )?;
        for set in &catalog.sets {
            if set.id.is_empty() || set.domains.is_empty() {
                return Err(CodecError::NonCanonicalEncoding);
            }
            require_increasing(set.domains.iter().copied(), "scalar qualification members")?;
        }
        if catalog.sets.len() <= 16 {
            for (index, set) in catalog.sets.iter().enumerate() {
                if catalog.sets[..index]
                    .iter()
                    .any(|previous| previous.domains == set.domains)
                {
                    return Err(CodecError::NonCanonicalEncoding);
                }
            }
        } else {
            let mut domain_slices: Vec<&[semantic_vocabulary::ScalarDomainId]> = catalog
                .sets
                .iter()
                .map(|set| set.domains.as_slice())
                .collect();
            domain_slices.sort_unstable();
            if domain_slices.windows(2).any(|pair| pair[0] == pair[1]) {
                return Err(CodecError::NonCanonicalEncoding);
            }
        }
        require_increasing(
            catalog
                .coercions
                .iter()
                .map(|coercion| (coercion.machine, coercion.edge, coercion.argument_ordinal)),
            "scalar qualification coercions",
        )?;
        require_increasing(
            catalog
                .float_entry_ranges
                .iter()
                .map(|range| (range.machine, range.parameter)),
            "scalar float entry ranges",
        )?;
        if catalog
            .float_entry_ranges
            .iter()
            .any(|range| range.minimum.format() != range.maximum.format())
        {
            return Err(CodecError::NonCanonicalEncoding);
        }
        require_increasing(
            catalog
                .integer_entry_ranges
                .iter()
                .map(|range| (range.machine, range.parameter)),
            "scalar integer entry ranges",
        )?;
        if catalog
            .integer_entry_ranges
            .iter()
            .any(|range| !range.ordered())
        {
            return Err(CodecError::NonCanonicalEncoding);
        }
        Ok(())
    }
    #[cfg(test)]
    mod tests {
        use super::*;

        #[test]
        fn primitive_types_and_proved_completions_round_trip_without_erasure() {
            use semantic_vocabulary::{
                DomainSemanticId, EdgeId, IntegerSign, IntegerType, MachineId, QualifiedScalarType,
                ScalarDomainId, ScalarType, StructuralTypeId, ValueId,
            };
            let carrier = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 32).unwrap());
            let domain = ScalarDomainId::new(1).unwrap();
            let set = ScalarQualificationSetId::new(1);
            let catalog = ScalarQualificationCatalog {
                domains: vec![ScalarDomainDeclaration {
                    required_memberships: Some(Vec::new()),
                    predicate: Some(ScalarDomainPredicate {
                        subject: ValueId::new(1).unwrap(),
                        proposition: semantic_vocabulary::Proposition::Truth,
                    }),
                    id: domain,
                    semantic_domain: DomainSemanticId::new(1).unwrap(),
                    identity: TerminalIdentityIndex(1),
                    carrier,
                    establishment_routes: None,
                    access_policy: None,
                }],
                sets: vec![ScalarQualificationSet {
                    id: set,
                    domains: vec![domain],
                }],
                primitives: vec![terminal_psi::ScalarPrimitiveQualification {
                    structural_type: StructuralTypeId::new(1).unwrap(),
                    value_type: QualifiedScalarType {
                        scalar_type: carrier,
                        qualifications: set,
                        secrecy: Default::default(),
                    },
                }],
                returns: vec![ScalarReturnQualification {
                    site: ScalarReturnSite::Completion {
                        argument_ordinal: 0,
                    },
                    machine: MachineId::new(1).unwrap(),
                    edge: EdgeId::new(1).unwrap(),
                    source: ValueId::new(1).unwrap(),
                    result: ValueId::new(2).unwrap(),
                    domain,
                    origins: vec![ScalarReturnOrigin::Proved],
                }],
                ..ScalarQualificationCatalog::default()
            };
            validate(&catalog).unwrap();
            let mut writer = Writer::default();
            encode(&mut writer, &catalog).unwrap();
            let bytes = writer.finish();
            let mut reader = Reader::new(&bytes);
            assert_eq!(decode(&mut reader).unwrap(), catalog);
            assert_eq!(reader.remaining(), 0);
            let mut erased = catalog;
            erased.primitives[0].value_type.qualifications = ScalarQualificationSetId::ZERO;
            let mut writer = Writer::default();
            encode(&mut writer, &erased).unwrap();
            assert_ne!(
                writer.finish(),
                bytes,
                "primitive qualification participates in canonical bytes"
            );
        }
    }
}

pub(crate) use psi_declaration_encoding::terms::scalar as scalar_term_wire;

pub(crate) use psi_declaration_encoding::terms::scalar_types as scalar_wire;
