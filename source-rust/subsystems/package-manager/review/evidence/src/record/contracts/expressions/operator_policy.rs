// Zero-allocation framed policy-requirement and `named-callable` coordinate matching for `PackageReviewOperatorCoordinate` and `PackageReviewNominalIdentity`.

use super::PackageReviewOperatorCoordinate;
use crate::record::PackageReviewNominalIdentity;
use crate::record::PackageReviewNominalOwner;
use std::fmt::Write;

impl PackageReviewOperatorCoordinate {
    #[cfg(test)]
    pub(crate) fn policy_requirement_identity(&self) -> PackageReviewNominalIdentity {
        let mut path = String::new();
        let _ = self.write_policy_requirement(&mut path);
        PackageReviewNominalIdentity {
            owner: self.identity.owner,
            path,
        }
    }

    // Named boundary operators use the framed `boundary-operator-policy`
    // coordinate, while top-level `boundary requirement` declarations use the
    // normalized `named-callable(...)` form; we stream both through
    // `MatchingWriter` so recovery compares without allocating a temporary String.
    pub fn matches_policy_requirement(&self, expected: &str) -> bool {
        let mut writer = MatchingWriter {
            remaining: expected,
        };
        if self.write_policy_requirement(&mut writer).is_ok() && writer.remaining.is_empty() {
            return true;
        }
        self.identity.matches_named_callable(
            expected,
            &self.parameter_dispatch,
            &self.result_dispatch,
        )
    }

    fn write_policy_requirement(&self, writer: &mut impl Write) -> std::fmt::Result {
        crate::record::write_framed_identity(
            writer,
            "boundary-operator-policy",
            [
                self.identity.path.as_str(),
                self.parameter_dispatch.as_str(),
                self.result_dispatch.as_str(),
            ],
        )
    }
}

impl PackageReviewNominalIdentity {
    pub(crate) fn matches_named_callable(
        &self,
        expected: &str,
        parameters: &str,
        result_dispatch: &str,
    ) -> bool {
        let mut writer = MatchingWriter {
            remaining: expected,
        };
        let encode = |writer: &mut MatchingWriter<'_>| {
            writer.write_str("named-callable(")?;
            write_atom(writer, "path", |value| self.write_qualified_path(value))?;
            writer.write_char(',')?;
            write_atom(writer, "parameters", |value| value.write_str(parameters))?;
            writer.write_char(',')?;
            write_atom(writer, "result-dispatch", |value| {
                value.write_str(result_dispatch)
            })?;
            writer.write_char(')')
        };
        encode(&mut writer).is_ok() && writer.remaining.is_empty()
    }

    pub(crate) fn extract_named_callable_result_dispatch(
        &self,
        expected: &str,
        parameters: &str,
    ) -> Option<String> {
        let mut writer = MatchingWriter {
            remaining: expected,
        };
        let prefix = |writer: &mut MatchingWriter<'_>| {
            writer.write_str("named-callable(")?;
            write_atom(writer, "path", |value| self.write_qualified_path(value))?;
            writer.write_char(',')?;
            write_atom(writer, "parameters", |value| value.write_str(parameters))?;
            writer.write_char(',')?;
            writer.write_str("result-dispatch(")
        };
        prefix(&mut writer).ok()?;
        let (result_dispatch, rest) = read_escaped_atom_body(writer.remaining)?;
        (rest == ")").then_some(result_dispatch)
    }

    fn trait_application_operands<'identity>(
        &self,
        expected: &'identity str,
    ) -> Option<&'identity str> {
        let mut writer = MatchingWriter {
            remaining: expected.strip_prefix("trait-application(")?,
        };
        write_atom(&mut writer, "declaration", |value| {
            self.write_qualified_path(value)
        })
        .ok()?;
        Some(writer.remaining)
    }

    pub(crate) fn matches_unapplied_trait_declaration(&self, expected: &str) -> bool {
        self.trait_application_operands(expected) == Some(",arguments(),lifetimes())")
    }

    pub(crate) fn matches_applied_trait_declaration(&self, expected: &str) -> bool {
        self.trait_application_operands(expected)
            .is_some_and(|operands| operands != ",arguments(),lifetimes())")
            && application_identity::type_identity::validate_trait_application(expected).is_ok()
    }

    pub(crate) fn matches_applied_provider_declaration(&self, expected: &str) -> bool {
        let Some(remaining) = expected.strip_prefix("static-application(") else {
            return false;
        };
        let mut writer = MatchingWriter { remaining };
        if write_atom(&mut writer, "const-name", |value| {
            self.write_qualified_path(value)
        })
        .is_err()
        {
            return false;
        }
        writer.remaining.starts_with(',')
            && application_identity::type_identity::validate_static_argument(expected).is_ok()
    }

    pub(crate) fn matches_callable_declaration(&self, callable: &str) -> bool {
        let mut nominal = String::with_capacity(96 + self.path.len());
        self.write_qualified_path(&mut nominal).is_ok()
            && application_identity::type_identity::callable_belongs_to_declaration(
                callable, &nominal,
            )
    }

    pub(crate) fn matches_closed_calling_application(
        &self,
        application: &str,
        abi: &semantic_vocabulary::CallingAbiIdentity,
        omitted_callbacks: &[usize],
    ) -> Result<bool, &'static str> {
        let PackageReviewNominalOwner::Package(package) = self.owner else {
            return Err("closed native application has no exact package owner");
        };
        let mut nominal = String::with_capacity(96 + self.path.len());
        self.write_qualified_path(&mut nominal)
            .map_err(|_| "closed native application cannot retain its nominal method")?;
        let path = application_identity::type_identity::encoding::callable_declaration_path(
            &self.path,
            &abi.requirement_identity,
        );
        let template =
            application_identity::type_identity::package_declaration_identity(package, &path);
        application_identity::type_identity::closed_callable_matches_calling_abi_with_callbacks(
            application,
            &template,
            &nominal,
            abi,
            omitted_callbacks,
        )
        .map_err(|_| "native inventory has a malformed or unsupported closed application")
    }

    fn write_qualified_path(&self, writer: &mut impl Write) -> std::fmt::Result {
        const HEX: &[u8; 16] = b"0123456789abcdef";
        writer.write_str("nominal(")?;
        match self.owner {
            PackageReviewNominalOwner::Package(package) => {
                let digest = package.digest();
                let mut hex = [0u8; 64];
                for (index, &byte) in digest.iter().enumerate() {
                    hex[index * 2] = HEX[(byte >> 4) as usize];
                    hex[index * 2 + 1] = HEX[(byte & 0x0f) as usize];
                }
                writer.write_str("package-owner(32:")?;
                let hex_str = std::str::from_utf8(&hex).map_err(|_| std::fmt::Error)?;
                writer.write_str(hex_str)?;
                writer.write_char(')')?;
            }
            // Toolchain declarations are identified by path under the shared
            // `toolchain-owner` namespace rather than per-source digest.
            PackageReviewNominalOwner::ToolchainSource(_) => writer.write_str("toolchain-owner")?,
            PackageReviewNominalOwner::Unresolved => writer.write_str("unresolved-owner")?,
        }
        writer.write_char(',')?;
        write_atom(writer, "path", |value| value.write_str(&self.path))?;
        writer.write_char(')')
    }
}

fn write_atom<W: Write>(
    writer: &mut W,
    tag: &str,
    value: impl FnOnce(&mut EscapingWriter<'_, W>) -> std::fmt::Result,
) -> std::fmt::Result {
    writer.write_str(tag)?;
    writer.write_char('(')?;
    value(&mut EscapingWriter(writer))?;
    writer.write_char(')')
}

struct EscapingWriter<'writer, W>(&'writer mut W);

impl<W: Write> Write for EscapingWriter<'_, W> {
    fn write_str(&mut self, value: &str) -> std::fmt::Result {
        let mut chunk_start = 0usize;
        for (index, byte) in value.bytes().enumerate() {
            if matches!(byte, b'\\' | b'(' | b')' | b',') {
                if chunk_start < index {
                    self.0.write_str(&value[chunk_start..index])?;
                }
                self.0.write_char('\\')?;
                self.0.write_char(byte as char)?;
                chunk_start = index + 1;
            }
        }
        if chunk_start < value.len() {
            self.0.write_str(&value[chunk_start..])?;
        }
        Ok(())
    }
}

// `fmt::Write` sink that verifies the formatted output matches a prefix of
// `remaining` byte-for-byte without allocating. Callers check `remaining.is_empty()`
// after writing to confirm an exact full-string match.
struct MatchingWriter<'text> {
    remaining: &'text str,
}

impl Write for MatchingWriter<'_> {
    fn write_str(&mut self, value: &str) -> std::fmt::Result {
        self.remaining = self.remaining.strip_prefix(value).ok_or(std::fmt::Error)?;
        Ok(())
    }
}

// Decodes the body of a `tag(...)` atom up to its closing `)`, unescaping
// `\\`, `\(`, `\)`, and `\,`. Allocates lazily so unescaped atoms copy once at
// the end, and rejects unescaped `(` or `,` as malformed framing.
fn read_escaped_atom_body(input: &str) -> Option<(String, &str)> {
    let bytes = input.as_bytes();
    let mut index = 0usize;
    let mut chunk_start = 0usize;
    let mut output: Option<String> = None;
    while index < bytes.len() {
        match bytes[index] {
            b'\\' => {
                let escaped = *bytes.get(index + 1)?;
                if !matches!(escaped, b'\\' | b'(' | b')' | b',') {
                    return None;
                }
                let out = output.get_or_insert_with(|| String::with_capacity(bytes.len()));
                if chunk_start < index {
                    out.push_str(&input[chunk_start..index]);
                }
                out.push(escaped as char);
                index += 2;
                chunk_start = index;
            }
            b')' => {
                let rest = &input[index + 1..];
                let decoded = match output {
                    None => input[..index].to_owned(),
                    Some(mut out) => {
                        if chunk_start < index {
                            out.push_str(&input[chunk_start..index]);
                        }
                        out
                    }
                };
                return Some((decoded, rest));
            }
            b'(' | b',' => return None,
            _ => {
                index += 1;
            }
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::record::PackageReviewToolchainSourceIdentity;
    use semantic_vocabulary::PackageKeyIdentity;

    const FLOAT_ADD: &str = r"named-callable(path(nominal\(toolchain-owner\,path\(Float::add\)\)),parameters(parameter\(mutable\(no\)\,const\(no\)\,named\(name\(f64\)\)\)\,parameter\(mutable\(no\)\,const\(no\)\,named\(name\(f64\)\)\)),result-dispatch())";
    const FLOAT_ADD_PARAMETERS: &str = "parameter(mutable(no),const(no),named(name(f64))),parameter(mutable(no),const(no),named(name(f64)))";
    const CLOCK_SLEEP: &str = r"named-callable(path(nominal\(package-owner\(32:a0fc4b8bb77397bb6cba1ab5d7153b87d64b2536369880f681fe4c78c70d6144\)\,path\(Clock::sleep\)\)),parameters(parameter\(mutable\(no\)\,const\(no\)\,named\(name\(u32\)\)\)),result-dispatch())";
    const CLOCK_SLEEP_PARAMETERS: &str = "parameter(mutable(no),const(no),named(name(u32)))";
    const STANDARD_LIBRARY_DIGEST: &str =
        "a0fc4b8bb77397bb6cba1ab5d7153b87d64b2536369880f681fe4c78c70d6144";

    fn digest(hex: &str) -> [u8; 32] {
        let mut bytes = [0; 32];
        for (index, byte) in bytes.iter_mut().enumerate() {
            *byte = u8::from_str_radix(&hex[index * 2..index * 2 + 2], 16).unwrap();
        }
        bytes
    }

    fn coordinate(
        owner: PackageReviewNominalOwner,
        path: &str,
        parameters: &str,
    ) -> PackageReviewOperatorCoordinate {
        PackageReviewOperatorCoordinate {
            identity: PackageReviewNominalIdentity {
                owner,
                path: path.to_owned(),
            },
            parameter_dispatch: parameters.to_owned(),
            result_dispatch: String::new(),
        }
    }

    fn toolchain() -> PackageReviewNominalOwner {
        PackageReviewNominalOwner::ToolchainSource(PackageReviewToolchainSourceIdentity {
            digest: [7; 32],
        })
    }

    fn package(hex: &str) -> PackageReviewNominalOwner {
        PackageReviewNominalOwner::Package(PackageKeyIdentity::from_digest(digest(hex)).unwrap())
    }

    #[test]
    fn toolchain_requirement_matches_its_owner_qualified_callable_path() {
        let add = coordinate(toolchain(), "Float::add", FLOAT_ADD_PARAMETERS);
        assert!(add.matches_policy_requirement(FLOAT_ADD));
        let other_source = coordinate(
            PackageReviewNominalOwner::ToolchainSource(PackageReviewToolchainSourceIdentity {
                digest: [9; 32],
            }),
            "Float::add",
            FLOAT_ADD_PARAMETERS,
        );
        assert!(other_source.matches_policy_requirement(FLOAT_ADD));
    }

    #[test]
    fn package_requirement_matches_its_owner_qualified_callable_path() {
        let sleep = coordinate(
            package(STANDARD_LIBRARY_DIGEST),
            "Clock::sleep",
            CLOCK_SLEEP_PARAMETERS,
        );
        assert!(sleep.matches_policy_requirement(CLOCK_SLEEP));
    }

    #[test]
    fn requirement_rejects_another_owner_namespace_path_or_dispatch() {
        let add = coordinate(toolchain(), "Float::add", FLOAT_ADD_PARAMETERS);
        let sleep = coordinate(
            package(STANDARD_LIBRARY_DIGEST),
            "Clock::sleep",
            CLOCK_SLEEP_PARAMETERS,
        );
        assert!(
            !coordinate(
                package(STANDARD_LIBRARY_DIGEST),
                "Float::add",
                FLOAT_ADD_PARAMETERS
            )
            .matches_policy_requirement(FLOAT_ADD)
        );
        assert!(
            !coordinate(toolchain(), "Clock::sleep", CLOCK_SLEEP_PARAMETERS)
                .matches_policy_requirement(CLOCK_SLEEP)
        );
        assert!(
            !coordinate(
                PackageReviewNominalOwner::Unresolved,
                "Float::add",
                FLOAT_ADD_PARAMETERS
            )
            .matches_policy_requirement(FLOAT_ADD)
        );
        let mut other = digest(STANDARD_LIBRARY_DIGEST);
        other[31] ^= 1;
        let other_hex = other
            .iter()
            .map(|byte| format!("{byte:02x}"))
            .collect::<String>();
        assert!(
            !coordinate(package(&other_hex), "Clock::sleep", CLOCK_SLEEP_PARAMETERS)
                .matches_policy_requirement(CLOCK_SLEEP)
        );
        let unqualified = FLOAT_ADD.replace(
            r"nominal\(toolchain-owner\,path\(Float::add\)\)",
            "Float::add",
        );
        assert_ne!(unqualified, FLOAT_ADD);
        assert!(!add.matches_policy_requirement(&unqualified));
        assert!(
            !coordinate(toolchain(), "Float::subtract", FLOAT_ADD_PARAMETERS)
                .matches_policy_requirement(FLOAT_ADD)
        );
        assert!(
            !coordinate(toolchain(), "Float::add", CLOCK_SLEEP_PARAMETERS)
                .matches_policy_requirement(FLOAT_ADD)
        );
        let mut dispatched = add.clone();
        dispatched.result_dispatch = "named(name(f64))".to_owned();
        assert!(!dispatched.matches_policy_requirement(FLOAT_ADD));
        assert!(!sleep.matches_policy_requirement(FLOAT_ADD));
    }

    #[test]
    fn named_operator_policy_requirement_keeps_its_framed_coordinate() {
        let operator = coordinate(
            toolchain(),
            "F64::square_root",
            "operands(named(name(f64)))",
        );
        let identity = operator.policy_requirement_identity();
        assert!(operator.matches_policy_requirement(&identity.path));
        assert!(
            !coordinate(toolchain(), "F64::absolute", "operands(named(name(f64)))")
                .matches_policy_requirement(&identity.path)
        );
    }

    #[test]
    fn extract_named_callable_result_dispatch_decodes_and_rejects_malformed_keys() {
        let identity = PackageReviewNominalIdentity {
            owner: package(STANDARD_LIBRARY_DIGEST),
            path: "Clock::sleep".to_owned(),
        };
        assert_eq!(
            identity.extract_named_callable_result_dispatch(CLOCK_SLEEP, CLOCK_SLEEP_PARAMETERS),
            Some(String::new())
        );

        let with_dispatch = CLOCK_SLEEP.replace(
            "result-dispatch()",
            r"result-dispatch(declared:alpha\,declared:beta\(1\))",
        );
        assert_eq!(
            identity.extract_named_callable_result_dispatch(&with_dispatch, CLOCK_SLEEP_PARAMETERS),
            Some("declared:alpha,declared:beta(1)".to_owned())
        );

        // Unescaped comma or trailing suffix must be rejected.
        let unescaped = CLOCK_SLEEP.replace("result-dispatch()", "result-dispatch(declared:a,b)");
        assert_eq!(
            identity.extract_named_callable_result_dispatch(&unescaped, CLOCK_SLEEP_PARAMETERS),
            None
        );
        let trailing = format!("{with_dispatch}extra");
        assert_eq!(
            identity.extract_named_callable_result_dispatch(&trailing, CLOCK_SLEEP_PARAMETERS),
            None
        );
        // Mismatched parameters must be rejected.
        assert_eq!(
            identity.extract_named_callable_result_dispatch(&with_dispatch, FLOAT_ADD_PARAMETERS),
            None
        );
    }
}
