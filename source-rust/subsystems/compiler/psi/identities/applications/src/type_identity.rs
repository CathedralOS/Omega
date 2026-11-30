/*
We canonicalize structural and nominal type identities (`TypeIdentity`),
interned type identity tables (`index`), binary framing (`framing`), grammar
validation (`grammar`), callable display formatting (`callable_display`),
lifetime partitions (`lifetime_partition`), and type vocabulary descriptors
(`vocabulary`).
*/

pub mod package_applications;

/// Encode a compiler type name from the canonical spelling of its atom.
pub fn compiler_type_name(atom: &str) -> String {
    encoding::compound(
        vocabulary::NameForm::CompilerType,
        [encoding::atom(vocabulary::Label::Atom, atom)],
    )
}

/// Encode the complete named type for that compiler atom.
pub fn compiler_type_identity(atom: &str) -> String {
    encoding::compound(
        vocabulary::TypeForm::Named,
        [encoding::atom(
            vocabulary::Label::Name,
            &compiler_type_name(atom),
        )],
    )
}

/// Read the inverse of `compiler_type_identity`. A user declaration whose
/// last path component is a primitive spelling is still a nominal declaration.
pub fn compiler_type_atom(identity: &str) -> Option<String> {
    use vocabulary::{Label, NameForm, TypeForm};
    let mut visitor = DeclarationIdentitySyntax::default();
    let mut ty = framing::Reader::new(identity);
    ty.expect_tag(TypeForm::Named).ok()?;
    ty.expect(b'(').ok()?;
    let name = ty.atom(Label::Name, &mut visitor).ok()?;
    ty.expect(b')').ok()?;
    ty.finish().ok()?;
    let mut name = framing::Reader::new(&name);
    name.expect_tag(NameForm::CompilerType).ok()?;
    name.expect(b'(').ok()?;
    let atom = name.atom(Label::Atom, &mut visitor).ok()?.into_owned();
    name.expect(b')').ok()?;
    name.finish().ok()?;
    Some(atom)
}

/// Canonical identity framing shared by source producers and receiving checks.
/// Moving an identity between owners must preserve these exact escaped bytes.
pub mod encoding {
    use super::vocabulary::Spelled;

    #[derive(Clone, Copy)]
    pub enum CoordinateTag {
        Conformance,
        NamedCallable,
        SpecializedCallable,
        CapturedCallable,
        NestedMachine,
        ClosedRequirement,
        LocalTraitApplication,
        LocalTraitContract,
        Refinements,
        TraitApplication,
        Parameter,
        Path,
        Parameters,
        ResultDispatch,
        Owner,
        Name,
        Template,
        Declaration,
        Arguments,
        LocalArguments,
        RuntimeValueCarrier,
        Lifetimes,
        Mutable,
        Const,
    }

    impl Spelled for CoordinateTag {
        fn spelling(self) -> &'static str {
            match self {
                Self::Conformance => "conformance",
                Self::NamedCallable => "named-callable",
                Self::SpecializedCallable => "specialized-callable",
                Self::CapturedCallable => "captured-callable",
                Self::NestedMachine => "nested-machine",
                Self::ClosedRequirement => "closed-requirement",
                Self::LocalTraitApplication => "local-trait-application",
                Self::LocalTraitContract => "local-trait-contract",
                Self::Refinements => "refinements",
                Self::TraitApplication => "trait-application",
                Self::Parameter => "parameter",
                Self::Path => "path",
                Self::Parameters => "parameters",
                Self::ResultDispatch => "result-dispatch",
                Self::Owner => "owner",
                Self::Name => "name",
                Self::Template => "template",
                Self::Declaration => "declaration",
                Self::Arguments => "arguments",
                Self::LocalArguments => "local-arguments",
                Self::RuntimeValueCarrier => "runtime-value-carrier",
                Self::Lifetimes => "lifetimes",
                Self::Mutable => "mutable",
                Self::Const => "const",
            }
        }
    }

    /// A declaration's name and selected signature identify one overload.
    /// Source producers and receiving checks must frame both the same way.
    pub fn callable_declaration_path(path: &str, callable: &str) -> String {
        compound(
            CoordinateTag::Declaration,
            [atom(CoordinateTag::Path, path), callable.to_owned()],
        )
    }

    pub fn bare(tag: impl Spelled) -> String {
        tag.spelling().to_owned()
    }

    pub fn atom(tag: impl Spelled, value: &str) -> String {
        framed_atom(tag.spelling(), value)
    }

    pub(super) fn framed_atom(tag: &str, value: &str) -> String {
        let mut output = String::with_capacity(tag.len() + value.len() + 2);
        output.push_str(tag);
        output.push('(');
        if value
            .bytes()
            .any(|byte| matches!(byte, b'\\' | b'(' | b')' | b','))
        {
            for character in value.chars() {
                if matches!(character, '\\' | '(' | ')' | ',') {
                    output.push('\\');
                }
                output.push(character);
            }
        } else {
            output.push_str(value);
        }
        output.push(')');
        output
    }

    pub fn byte_atom(tag: impl Spelled, value: &[u8]) -> String {
        let tag = tag.spelling();
        let mut output = String::with_capacity(tag.len() + value.len().saturating_mul(2) + 24);
        output.push_str(tag);
        output.push('(');
        output.push_str(&value.len().to_string());
        output.push(':');
        output.push_str(&wire::digest_encoder::hex(value));
        output.push(')');
        output
    }

    pub fn compound(tag: impl Spelled, parts: impl IntoIterator<Item = String>) -> String {
        let tag = tag.spelling();
        let parts = parts.into_iter().collect::<Vec<_>>();
        let mut output =
            String::with_capacity(tag.len() + parts.iter().map(String::len).sum::<usize>() + 2);
        output.push_str(tag);
        output.push('(');
        for (index, part) in parts.into_iter().enumerate() {
            if index > 0 {
                output.push(',');
            }
            output.push_str(&part);
        }
        output.push(')');
        output
    }
}

mod callable_display {
    use std::borrow::Cow;

    pub fn callable_display_path(identity: &str) -> Cow<'_, str> {
        const HEAD: &str = "named-callable(path(";
        let Some(start) = identity.find(HEAD).map(|index| index + HEAD.len()) else {
            return Cow::Borrowed(identity);
        };
        let Some((path, _)) = atom_payload(&identity[start..]) else {
            return Cow::Borrowed(identity);
        };
        let authored = parse_call(&path)
            .filter(|(tag, _)| *tag == "nominal")
            .and_then(|(_, body)| {
                split_top_level(body)
                    .into_iter()
                    .find_map(|part| parse_call(part).filter(|(tag, _)| *tag == "path"))
                    .map(|(_, authored)| unwrap_nested_machine(&unescape_atom(authored)))
            });
        authored.map_or(path, Cow::Owned)
    }

    /// Format a canonical type identity (`named(name(u64))`,
    /// `ref(array(named(name(u8)),literal(16)))`, `parameter(...)`, etc.) as
    /// readable Omega syntax for diagnostics.
    pub fn display_type(identity: &str) -> String {
        let trimmed = identity.trim();
        let unescaped = unescape_atom(trimmed);
        let text = unescaped.as_ref();
        let Some((tag, body)) = parse_call(text) else {
            return text.to_owned();
        };
        match tag {
            "named" => {
                if let Some(("name", inner)) = parse_call(body) {
                    display_type(inner)
                } else {
                    display_type(body)
                }
            }
            "name" | "index-expression" => display_type(body),
            "compiler-type" => {
                if let Some(("atom", inner)) = parse_call(body) {
                    unescape_atom(inner).into_owned()
                } else {
                    unescape_atom(body).into_owned()
                }
            }
            "atom" | "literal" | "integer" | "const-parameter" | "path" => {
                unescape_atom(body).into_owned()
            }
            "nominal" => {
                let args = split_top_level(body);
                for arg in args {
                    if let Some(("path", authored)) = parse_call(arg) {
                        return unwrap_nested_machine(&unescape_atom(authored));
                    }
                }
                text.to_owned()
            }
            "ref" => {
                let args = split_top_level(body);
                match args.as_slice() {
                    [referent] => format!("@{}", display_type(referent)),
                    [first, second] if parse_call(first) == Some(("mutable", "yes")) => {
                        format!("@mutable {}", display_type(second))
                    }
                    [_, referent] => format!("@{}", display_type(referent)),
                    _ => text.to_owned(),
                }
            }
            "mut-ref" => format!("@mutable {}", display_type(body)),
            "array" => {
                let args = split_top_level(body);
                if let [element, length] = args.as_slice() {
                    format!("[{}; {}]", display_type(element), display_type(length))
                } else {
                    text.to_owned()
                }
            }
            "slice" => format!("[{}]", display_type(body)),
            "parameter" => {
                let args = split_top_level(body);
                let mut is_mutable = false;
                let mut is_const = false;
                let mut ty = None;
                for arg in args {
                    match parse_call(arg) {
                        Some(("mutable", "yes")) => is_mutable = true,
                        Some(("mutable", "no")) => {}
                        Some(("const", "yes")) => is_const = true,
                        Some(("const", "no")) => {}
                        _ => ty = Some(display_type(arg)),
                    }
                }
                let Some(ty) = ty else {
                    return text.to_owned();
                };
                match (is_mutable, is_const) {
                    (true, true) => format!("mutable const {ty}"),
                    (true, false) => format!("mutable {ty}"),
                    (false, true) => format!("const {ty}"),
                    (false, false) => ty,
                }
            }
            _ => text.to_owned(),
        }
    }

    /// Format a canonical callable identity (`named-callable(...)` or
    /// `closed-requirement(...)`) as readable Omega syntax, such as
    /// `macos_gui.omg::ObjectiveC::send_byte_string<16>(u64, u64, @[u8; 16])`.
    pub fn callable_display_signature(identity: &str) -> String {
        let path = callable_display_path(identity);
        let Some(("named-callable", body)) = parse_call(identity) else {
            return path.into_owned();
        };
        let mut params_body = None;
        for part in split_top_level(body) {
            if let Some(("parameters", inner)) = parse_call(part) {
                params_body = Some(inner);
                break;
            }
        }
        let Some(params_body) = params_body else {
            return path.into_owned();
        };
        let params_unescaped = unescape_atom(params_body);
        if let Some(("closed-requirement", closed_body)) = parse_call(&params_unescaped) {
            let mut local_args = Vec::new();
            let mut applied_params = Vec::new();
            for part in split_top_level(closed_body) {
                match parse_call(part) {
                    Some(("local-arguments", inner)) if !inner.is_empty() => {
                        for arg in split_top_level(inner) {
                            local_args.push(display_type(arg));
                        }
                    }
                    Some(("parameters", inner)) if !inner.is_empty() => {
                        for param in split_top_level(inner) {
                            applied_params.push(display_type(param));
                        }
                    }
                    _ => {}
                }
            }
            let generic = if local_args.is_empty() {
                String::new()
            } else {
                format!("<{}>", local_args.join(", "))
            };
            return format!("{path}{generic}({})", applied_params.join(", "));
        }
        let formatted_params = if params_body.is_empty() {
            Vec::new()
        } else {
            split_top_level(params_body)
                .into_iter()
                .map(display_type)
                .collect::<Vec<_>>()
        };
        format!("{path}({})", formatted_params.join(", "))
    }

    fn unwrap_nested_machine(path: &str) -> String {
        let Some(nested_marker) = path.find("::nested-machine(") else {
            return path.to_owned();
        };
        let file = &path[..nested_marker];
        let nested = &path[nested_marker + 2..];
        let Some(("nested-machine", body)) = parse_call(nested) else {
            return path.to_owned();
        };
        let mut owner = None;
        let mut leaf = None;
        for part in split_top_level(body) {
            match parse_call(part) {
                Some(("owner", inner)) => owner = Some(display_type(inner)),
                Some(("name", inner)) => leaf = Some(unescape_atom(inner).into_owned()),
                _ => {}
            }
        }
        if let (Some(owner), Some(leaf)) = (owner, leaf) {
            let owner_name = owner.rsplit("::").next().unwrap_or(&owner);
            format!("{file}::{owner_name}::{leaf}")
        } else {
            path.to_owned()
        }
    }

    fn parse_call(text: &str) -> Option<(&str, &str)> {
        let open = text.find('(')?;
        if !text.ends_with(')') {
            return None;
        }
        let tag = &text[..open];
        if tag.is_empty()
            || !tag
                .bytes()
                .all(|byte| byte.is_ascii_alphanumeric() || byte == b'-' || byte == b'_')
        {
            return None;
        }
        // Confirm the opening `(` matches the final `)` at depth 0.
        let inner = &text[open + 1..text.len() - 1];
        let mut depth = 0usize;
        let mut chars = inner.chars();
        while let Some(ch) = chars.next() {
            match ch {
                '\\' => {
                    chars.next()?;
                }
                '(' => depth += 1,
                ')' => {
                    if depth == 0 {
                        return None;
                    }
                    depth -= 1;
                }
                _ => {}
            }
        }
        (depth == 0).then_some((tag, inner))
    }

    fn split_top_level(text: &str) -> Vec<&str> {
        if text.is_empty() {
            return Vec::new();
        }
        let mut parts = Vec::new();
        let mut depth = 0usize;
        let mut start = 0usize;
        let mut chars = text.char_indices();
        while let Some((index, ch)) = chars.next() {
            match ch {
                '\\' => {
                    let _ = chars.next();
                }
                '(' => depth += 1,
                ')' => depth = depth.saturating_sub(1),
                ',' if depth == 0 => {
                    parts.push(&text[start..index]);
                    start = index + 1;
                }
                _ => {}
            }
        }
        parts.push(&text[start..]);
        parts
    }

    fn unescape_atom(raw: &str) -> Cow<'_, str> {
        if !raw.contains('\\') {
            return Cow::Borrowed(raw);
        }
        let mut unescaped = String::with_capacity(raw.len());
        let mut chars = raw.chars();
        while let Some(character) = chars.next() {
            unescaped.push(if character == '\\' {
                chars.next().unwrap_or(character)
            } else {
                character
            });
        }
        Cow::Owned(unescaped)
    }

    fn atom_payload(text: &str) -> Option<(Cow<'_, str>, usize)> {
        let mut characters = text.char_indices();
        while let Some((offset, character)) = characters.next() {
            match character {
                '\\' => {
                    characters.next()?;
                }
                ')' => {
                    let raw = &text[..offset];
                    return Some((unescape_atom(raw), offset + 1));
                }
                _ => {}
            }
        }
        None
    }

    #[cfg(test)]
    mod tests {
        use super::{
            callable_display_path as requirement_path, callable_display_signature, display_type,
        };

        const OWNER: &str = "package-owner\\(32:31ed5a8cdac79074acce8823cec1b3e85e1a2a4d42afa87343d6efc3220c7a2b\\)";

        #[test]
        fn requirement_path_names_the_authored_callable() {
            assert_eq!(
                requirement_path(
                    "named-callable(path(Acknowledgement::ack),parameters(parameter\\(x\\)),result-dispatch())"
                ),
                "Acknowledgement::ack"
            );
            assert_eq!(
                requirement_path(
                    "closed-requirement(template(named-callable(path(Parent::read),parameters())))"
                ),
                "Parent::read"
            );
            assert_eq!(requirement_path("opaque"), "opaque");
        }

        #[test]
        fn requirement_path_looks_through_the_nominal_owner() {
            let qualified = format!(
                "named-callable(path(nominal\\({OWNER}\\,path\\(CText::length\\)\\)),parameters(parameter\\(x\\)),result-dispatch())"
            );
            assert_eq!(requirement_path(&qualified), "CText::length");
            for owner in ["toolchain-owner", "unresolved-owner"] {
                let qualified = format!(
                    "named-callable(path(nominal\\({owner}\\,path\\(emit\\)\\)),parameters(),result-dispatch())"
                );
                assert_eq!(requirement_path(&qualified), "emit");
            }
        }

        #[test]
        fn requirement_path_renders_what_it_cannot_unwrap_as_written() {
            assert_eq!(
                requirement_path("named-callable(path(Gui::window_create"),
                "named-callable(path(Gui::window_create"
            );
            assert_eq!(
                requirement_path("named-callable(path(nominal\\(toolchain-owner\\)),parameters())"),
                "nominal(toolchain-owner)"
            );
        }

        #[test]
        fn callable_display_signature_formats_specialized_and_plain_callables() {
            let specialized = "named-callable(path(nominal\\(package-owner\\(32:1ed464b476bc7018cf39a5fc9627591a0003b11593668e2370b4e6d3e519e2df\\)\\,path\\(macos_gui.omg::ObjectiveC::send_byte_string\\)\\)),parameters(closed-requirement\\(template\\(named-callable\\\\\\(path\\\\\\(nominal\\\\\\\\\\\\\\(package-owner\\\\\\\\\\\\\\(32:1ed464b476bc7018cf39a5fc9627591a0003b11593668e2370b4e6d3e519e2df\\\\\\\\\\\\\\)\\\\\\\\\\\\\\,path\\\\\\\\\\\\\\(macos_gui.omg::ObjectiveC::send_byte_string\\\\\\\\\\\\\\)\\\\\\\\\\\\\\)\\\\\\)\\\\\\,parameters\\\\\\(\\\\\\)\\\\\\)\\)\\,local-arguments\\(index-expression\\(integer\\(16\\)\\)\\)\\,parameters\\(parameter\\\\\\(mutable\\\\\\(no\\\\\\)\\\\\\,const\\\\\\(no\\\\\\)\\\\\\,named\\\\\\(name\\\\\\(u64\\\\\\)\\\\\\)\\\\\\)\\,parameter\\\\\\(mutable\\\\\\(no\\\\\\)\\\\\\,const\\\\\\(no\\\\\\)\\\\\\,named\\\\\\(name\\\\\\(u64\\\\\\)\\\\\\)\\\\\\)\\,parameter\\\\\\(mutable\\\\\\(no\\\\\\)\\\\\\,const\\\\\\(no\\\\\\)\\\\\\,ref\\\\\\(array\\\\\\(named\\\\\\(name\\\\\\(u8\\\\\\)\\\\\\)\\\\\\,literal\\\\\\(16\\\\\\)\\\\\\)\\\\\\)\\\\\\)\\)\\)),result-dispatch())";
            assert_eq!(
                callable_display_signature(specialized),
                "macos_gui.omg::ObjectiveC::send_byte_string<16>(u64, u64, @[u8; 16])"
            );

            let plain = format!(
                "named-callable(path(nominal\\({OWNER}\\,path\\(macos_gui.omg::ObjectiveC::get_class\\)\\)),parameters(parameter\\(mutable\\(no\\)\\,const\\(no\\)\\,ref\\(array\\(named\\(name\\(u8\\)\\)\\,literal\\(256\\)\\)\\)\\)),result-dispatch())"
            );
            assert_eq!(
                callable_display_signature(&plain),
                "macos_gui.omg::ObjectiveC::get_class(@[u8; 256])"
            );
        }

        #[test]
        fn display_type_formats_primitives_arrays_and_nominals() {
            assert_eq!(display_type("named(name(u64))"), "u64");
            assert_eq!(
                display_type("ref(array(named(name(u8)),literal(16)))"),
                "@[u8; 16]"
            );
            assert_eq!(
                display_type("ref(array(named(name(u8)),const-parameter($T0)))"),
                "@[u8; $T0]"
            );
            assert_eq!(
                display_type(&format!(
                    "named(name(nominal({OWNER},path(windows_gui_host.omg::WindowsMessage))))"
                )),
                "windows_gui_host.omg::WindowsMessage"
            );
        }

        #[test]
        fn requirement_path_unwraps_nested_machines() {
            let nested = format!(
                "named-callable(path(nominal\\({OWNER}\\,path\\(windows.omg::nested-machine\\(owner\\(nominal\\({OWNER}\\,path\\(windows.omg::windows_loop\\)\\)\\)\\,name\\(draw\\)\\)\\)\\)),parameters(),result-dispatch())"
            );
            assert_eq!(requirement_path(&nested), "windows.omg::windows_loop::draw");
        }
    }
}
mod framing {
    use super::vocabulary::{Spelled, Vocabulary, is_vocabulary_spelling};
    use super::{Error, Result, TypeIdentityPackageOwnerVisitor, scoped};
    use std::borrow::Cow;

    pub(super) struct Reader<'a> {
        text: &'a str,
        position: usize,
        pub(super) callable_regions: bool,
        pub(super) erased_schema: Option<Box<super::ErasedSchema>>,
        projected_owners: Option<Vec<(usize, usize, String)>>,
    }

    impl<'a> Reader<'a> {
        pub(super) fn new(text: &'a str) -> Self {
            Self {
                text,
                position: 0,
                callable_regions: false,
                erased_schema: None,
                projected_owners: None,
            }
        }

        pub(super) fn project_owners(&mut self, on: bool) {
            self.projected_owners = on.then(Vec::new);
        }

        pub(super) fn projects_owners(&self) -> bool {
            self.projected_owners.is_some()
        }

        pub(super) fn replace_owner(&mut self, start: usize, replacement: String) {
            if let Some(edits) = &mut self.projected_owners {
                edits.push((start, self.position, replacement));
            }
        }

        pub(super) fn projected(self) -> Option<String> {
            let edits = self.projected_owners.filter(|edits| !edits.is_empty())?;
            let mut projected = String::with_capacity(self.text.len());
            let mut offset = 0;
            for (start, end, replacement) in edits {
                projected.push_str(&self.text[offset..start]);
                projected.push_str(&replacement);
                offset = end;
            }
            projected.push_str(&self.text[offset..]);
            Some(projected)
        }

        pub(super) fn position(&self) -> usize {
            self.position
        }

        pub(super) fn consumed_since(&self, position: usize) -> &'a str {
            &self.text[position..self.position]
        }

        pub(super) fn finish(&self) -> Result {
            if self.position == self.text.len() {
                Ok(())
            } else {
                Err(Error::MalformedIdentity)
            }
        }

        pub(super) fn next(&self, byte: u8) -> bool {
            self.text.as_bytes().get(self.position) == Some(&byte)
        }

        pub(super) fn expect(&mut self, byte: u8) -> Result {
            if !self.next(byte) {
                return Err(Error::MalformedIdentity);
            }
            self.position += 1;
            Ok(())
        }

        fn peek_token(&self) -> Option<&'a str> {
            let rest = &self.text[self.position..];
            let length = rest
                .bytes()
                .take_while(|byte| byte.is_ascii_lowercase() || matches!(byte, b'-' | b'_'))
                .count();
            (length != 0).then(|| &rest[..length])
        }

        pub(super) fn production<F: Vocabulary>(&mut self) -> Result<F> {
            let token = self.peek_token().ok_or(Error::MalformedIdentity)?;
            let form = F::parse(token).ok_or(Error::MalformedIdentity)?;
            self.position += token.len();
            Ok(form)
        }

        pub(super) fn peek<F: Vocabulary>(&self) -> Option<F> {
            self.peek_token().and_then(F::parse)
        }

        pub(super) fn peek_compound<F: Vocabulary>(&self) -> Option<F> {
            let token = self.peek_token()?;
            self.opens(token).then(|| F::parse(token)).flatten()
        }

        pub(super) fn opens_vocabulary_compound(&self) -> bool {
            self.peek_token()
                .is_some_and(|token| self.opens(token) && is_vocabulary_spelling(token))
        }

        fn opens(&self, token: &str) -> bool {
            self.text.as_bytes().get(self.position + token.len()) == Some(&b'(')
        }

        pub(super) fn expect_tag(&mut self, tag: impl Spelled) -> Result {
            match self.peek_token() {
                Some(token) if token == tag.spelling() => {
                    self.position += token.len();
                    Ok(())
                }
                _ => Err(Error::MalformedIdentity),
            }
        }

        fn raw_value(&mut self) -> Result<(&'a str, usize)> {
            self.expect(b'(')?;
            let start = self.position;
            let mut decoded = 0usize;
            loop {
                match self.text.as_bytes().get(self.position).copied() {
                    Some(b')') => {
                        let value = &self.text[start..self.position];
                        self.position += 1;
                        return Ok((value, decoded));
                    }
                    Some(b'\\') => {
                        self.position += 1;
                        if !matches!(
                            self.text.as_bytes().get(self.position),
                            Some(b'\\' | b'(' | b')' | b',')
                        ) {
                            return Err(Error::MalformedIdentity);
                        }
                    }
                    Some(b'(' | b',') | None => return Err(Error::MalformedIdentity),
                    Some(_) => {}
                }
                self.position += 1;
                decoded += 1;
            }
        }

        pub(super) fn opaque(
            &mut self,
            tag: impl Spelled,
            visitor: &mut dyn TypeIdentityPackageOwnerVisitor,
        ) -> Result {
            scoped(visitor, |_| {
                self.expect_tag(tag)
                    .and_then(|()| self.raw_value())
                    .map(|_| ())
            })
        }

        pub(super) fn leaf_opaque(
            &mut self,
            visitor: &mut dyn TypeIdentityPackageOwnerVisitor,
        ) -> Result {
            scoped(visitor, |_| self.raw_value().map(|_| ()))
        }

        pub(super) fn atom(
            &mut self,
            tag: impl Spelled,
            visitor: &mut dyn TypeIdentityPackageOwnerVisitor,
        ) -> Result<Cow<'a, str>> {
            scoped(visitor, |visitor| {
                self.expect_tag(tag)
                    .and_then(|()| self.unescaped_value(visitor))
            })
        }

        pub(super) fn leaf_atom(
            &mut self,
            visitor: &mut dyn TypeIdentityPackageOwnerVisitor,
        ) -> Result<Cow<'a, str>> {
            scoped(visitor, |visitor| self.unescaped_value(visitor))
        }

        fn unescaped_value(
            &mut self,
            visitor: &mut dyn TypeIdentityPackageOwnerVisitor,
        ) -> Result<Cow<'a, str>> {
            let (raw, decoded) = self.raw_value()?;
            if raw.len() == decoded {
                return Ok(Cow::Borrowed(raw));
            }
            visitor.reserve(decoded)?;
            let mut bytes = Vec::new();
            bytes
                .try_reserve_exact(decoded)
                .map_err(|_| Error::AllocationFailed)?;
            let mut source = raw.bytes();
            while let Some(byte) = source.next() {
                bytes.push(if byte == b'\\' {
                    source.next().expect("prevalidated escape")
                } else {
                    byte
                });
            }
            Ok(Cow::Owned(
                String::from_utf8(bytes).map_err(|_| Error::MalformedIdentity)?,
            ))
        }

        pub(super) fn leaf_byte_atom(
            &mut self,
            visitor: &mut dyn TypeIdentityPackageOwnerVisitor,
        ) -> Result<&'a str> {
            scoped(visitor, |_| self.hexadecimal_value())
        }

        fn hexadecimal_value(&mut self) -> Result<&'a str> {
            let (raw, _) = self.raw_value()?;
            let (length, hexadecimal) = raw.split_once(':').ok_or(Error::MalformedIdentity)?;
            if length.is_empty() || (length.len() > 1 && length.starts_with('0')) {
                return Err(Error::MalformedIdentity);
            }
            let length = length
                .bytes()
                .try_fold(0usize, |value, byte| {
                    if !byte.is_ascii_digit() {
                        return None;
                    }
                    value.checked_mul(10)?.checked_add(usize::from(byte - b'0'))
                })
                .ok_or(Error::MalformedIdentity)?;
            if length.checked_mul(2) != Some(hexadecimal.len())
                || !hexadecimal
                    .bytes()
                    .all(|byte| byte.is_ascii_digit() || (b'a'..=b'f').contains(&byte))
            {
                return Err(Error::MalformedIdentity);
            }
            Ok(hexadecimal)
        }
    }
}
mod grammar {
    use super::vocabulary::{
        CallableForm, ConstraintForm, DomainFamily, IndexForm, Label, NameForm, OwnerForm,
        RegionForm, Spelled, TypeForm, Unadmitted, Vocabulary,
    };
    use super::{
        Error, Result, TypeIdentityPackageOwnerVisitor, framing::Reader, index, scoped, unadmitted,
    };

    pub(super) fn compound<'text, T>(
        reader: &mut Reader<'text>,
        visitor: &mut dyn TypeIdentityPackageOwnerVisitor,
        children: impl FnOnce(&mut Reader<'text>, &mut dyn TypeIdentityPackageOwnerVisitor) -> Result<T>,
    ) -> Result<T> {
        scoped(visitor, |visitor| {
            reader.expect(b'(')?;
            let value = children(reader, visitor)?;
            reader.expect(b')')?;
            Ok(value)
        })
    }

    pub(super) fn type_identity(
        reader: &mut Reader<'_>,
        visitor: &mut dyn TypeIdentityPackageOwnerVisitor,
    ) -> Result {
        let type_start = reader.position();
        let form = reader.production::<TypeForm>()?;
        visitor.enter_type(form)?;
        let result = match form {
            TypeForm::Unit => scoped(visitor, |_| Ok(())),
            TypeForm::Nominal => compound(reader, visitor, nominal),
            TypeForm::CompilerType => compound(reader, visitor, compiler_type),
            TypeForm::Reference | TypeForm::MutableReference | TypeForm::WriteOnlyReference => {
                compound(reader, visitor, |reader, visitor| {
                    type_identity(reader, visitor)?;
                    if reader.next(b',') {
                        reader.expect(b',')?;
                        if reader.callable_regions {
                            region(reader, visitor)?;
                        } else {
                            declared_region(reader, visitor, type_start)?;
                        }
                    }
                    Ok(())
                })
            }
            TypeForm::Slice => compound(reader, visitor, type_identity),
            TypeForm::Array => compound(reader, visitor, |reader, visitor| {
                type_identity(reader, visitor)?;
                reader.expect(b',')?;
                visitor.enter_type_metadata();
                let result = index::array_length(reader, visitor);
                visitor.leave_type_metadata();
                result
            }),
            TypeForm::Constrained => compound(reader, visitor, |reader, visitor| {
                type_identity(reader, visitor)?;
                while reader.next(b',') {
                    reader.expect(b',')?;
                    visitor.enter_type_metadata();
                    let result = constraint(reader, visitor);
                    visitor.leave_type_metadata();
                    result?;
                }
                Ok(())
            }),
            TypeForm::Generic => compound(reader, visitor, |reader, visitor| {
                name_atom(reader, Label::Name, visitor)?;
                let mut has_region = false;
                let mut has_other = false;
                while reader.next(b',') {
                    reader.expect(b',')?;
                    let region = reader.peek::<RegionForm>() == Some(RegionForm::Region);
                    has_region |= region;
                    has_other |= !region;
                    index::static_argument(reader, visitor)?;
                }
                if has_region
                    && !has_other
                    && !reader.callable_regions
                    && let Some(schema) = &mut reader.erased_schema
                {
                    schema
                        .edits
                        .push((type_start, type_start + "generic".len(), "named"));
                }
                Ok(())
            }),
            TypeForm::Named => compound(reader, visitor, |reader, visitor| {
                match reader.peek::<IndexForm>() {
                    Some(IndexForm::IntegerConst) => {
                        reader.production::<IndexForm>()?;
                        reader.leaf_opaque(visitor)
                    }
                    Some(IndexForm::CanonicalConst) => {
                        reader.production::<IndexForm>()?;
                        canonical_const(reader, visitor)
                    }
                    _ => name_atom(reader, Label::Name, visitor),
                }
            }),
            TypeForm::IndexExpression => compound(reader, visitor, index::expression),
            TypeForm::Callable => compound(reader, visitor, |reader, visitor| {
                let previous = reader.callable_regions;
                reader.callable_regions = true;
                let result = callable_child(reader, visitor);
                reader.callable_regions = previous;
                result
            }),
        };
        visitor.leave_type(form);
        result
    }

    // Schema regions describe a declaration's binder, never a live value's
    // lifetime. Ordinary identity consumers still refuse them through the
    // default visitor; a declaration reader must explicitly request them.
    pub(super) fn declared_region(
        reader: &mut Reader<'_>,
        visitor: &mut dyn TypeIdentityPackageOwnerVisitor,
        owner_start: usize,
    ) -> Result {
        if reader.peek::<RegionForm>() != Some(RegionForm::Region) {
            return Err(region_operand(reader));
        }
        let start = reader.position();
        reader.production::<RegionForm>()?;
        let ordinal = compound(reader, visitor, |reader, visitor| {
            if reader.atom(Label::Owner, visitor)?.as_ref() != "schema" {
                return Err(unadmitted(Unadmitted::ApplicationScope));
            }
            reader.expect(b',')?;
            let ordinal = reader.atom(Label::Ordinal, visitor)?;
            if ordinal.is_empty() || (ordinal.len() > 1 && ordinal.starts_with('0')) {
                return Err(Error::MalformedIdentity);
            }
            let ordinal = ordinal
                .bytes()
                .try_fold(0_u32, |value, byte| {
                    if !byte.is_ascii_digit() {
                        return None;
                    }
                    value.checked_mul(10)?.checked_add(u32::from(byte - b'0'))
                })
                .ok_or(Error::MalformedIdentity)?;
            visitor.schema_region(ordinal)?;
            Ok(ordinal)
        })?;
        let end = reader.position();
        if let Some(schema) = &mut reader.erased_schema {
            schema.regions.push((owner_start, ordinal));
            schema.edits.push((
                start.checked_sub(1).ok_or(Error::MalformedIdentity)?,
                end,
                "",
            ));
        }
        Ok(())
    }

    pub(super) fn callable_child(
        reader: &mut Reader<'_>,
        visitor: &mut dyn TypeIdentityPackageOwnerVisitor,
    ) -> Result {
        let form = reader.production::<CallableForm>()?;
        compound(reader, visitor, |reader, visitor| {
            reader.opaque(Label::Kind, visitor)?;
            match form {
                CallableForm::Record => {
                    while reader.next(b',') {
                        reader.expect(b',')?;
                        callable_child(reader, visitor)?;
                    }
                    Ok(())
                }
                CallableForm::Atom => {
                    reader.expect(b',')?;
                    reader.opaque(Label::Encoding, visitor)
                }
                CallableForm::Name => {
                    reader.expect(b',')?;
                    name_atom(reader, Label::Symbol, visitor)
                }
                CallableForm::Type => {
                    reader.expect(b',')?;
                    type_identity(reader, visitor)
                }
                CallableForm::Index => {
                    reader.expect(b',')?;
                    index::static_argument(reader, visitor)
                }
            }
        })
    }

    pub(super) fn canonical_const(
        reader: &mut Reader<'_>,
        visitor: &mut dyn TypeIdentityPackageOwnerVisitor,
    ) -> Result {
        compound(reader, visitor, |reader, visitor| {
            if reader.callable_regions {
                let encoded = reader.atom(Label::Type, visitor)?;
                let mut nested = Reader::new(&encoded);
                nested.callable_regions = true;
                type_identity(&mut nested, visitor)?;
                nested.finish()?;
            } else {
                reader.opaque(Label::Type, visitor)?;
            }
            reader.expect(b',')?;
            reader.opaque(Label::Encoding, visitor)
        })
    }

    pub(super) fn region(
        reader: &mut Reader<'_>,
        visitor: &mut dyn TypeIdentityPackageOwnerVisitor,
    ) -> Result {
        match reader.production::<RegionForm>()? {
            RegionForm::Region if reader.callable_regions => {
                compound(reader, visitor, |reader, visitor| {
                    if reader.peek::<Label>() == Some(Label::Owner) {
                        if reader.atom(Label::Owner, visitor)?.as_ref() != "schema" {
                            return Err(unadmitted(Unadmitted::ApplicationScope));
                        }
                    } else {
                        reader.opaque(Label::Kind, visitor)?;
                        reader.expect(b',')?;
                        name_atom(reader, Label::Declaration, visitor)?;
                    }
                    reader.expect(b',')?;
                    let ordinal = reader.atom(Label::Ordinal, visitor)?;
                    if ordinal.is_empty() || !ordinal.bytes().all(|byte| byte.is_ascii_digit()) {
                        return Err(Error::MalformedIdentity);
                    }
                    Ok(())
                })
            }
            RegionForm::Region | RegionForm::Elided | RegionForm::Unresolved => {
                Err(unadmitted(Unadmitted::ApplicationScope))
            }
        }
    }

    fn region_operand(reader: &Reader<'_>) -> Error {
        match reader.peek::<RegionForm>() {
            Some(RegionForm::Region | RegionForm::Elided | RegionForm::Unresolved) => {
                unadmitted(Unadmitted::ApplicationScope)
            }
            None => Error::MalformedIdentity,
        }
    }

    pub(super) fn name_atom(
        reader: &mut Reader<'_>,
        tag: impl Spelled,
        visitor: &mut dyn TypeIdentityPackageOwnerVisitor,
    ) -> Result {
        let start = reader.position();
        let name = reader.atom(tag, visitor)?;
        if let Some(projected) = project_name(
            &name,
            visitor,
            reader.callable_regions,
            reader.projects_owners(),
        )? {
            reader.replace_owner(start, super::encoding::atom(tag, &projected));
        }
        Ok(())
    }

    pub(super) fn name_value(
        reader: &mut Reader<'_>,
        visitor: &mut dyn TypeIdentityPackageOwnerVisitor,
    ) -> Result {
        let start = reader.position();
        let name = reader.leaf_atom(visitor)?;
        if let Some(projected) = project_name(
            &name,
            visitor,
            reader.callable_regions,
            reader.projects_owners(),
        )? {
            reader.replace_owner(start, super::encoding::framed_atom("", &projected));
        }
        visitor.static_name(&name)
    }

    pub(super) fn semantic_name(
        name: &str,
        visitor: &mut dyn TypeIdentityPackageOwnerVisitor,
        callable_regions: bool,
    ) -> Result {
        project_name(name, visitor, callable_regions, false).map(drop)
    }

    fn project_name(
        name: &str,
        visitor: &mut dyn TypeIdentityPackageOwnerVisitor,
        callable_regions: bool,
        project: bool,
    ) -> Result<Option<String>> {
        scoped(visitor, |visitor| {
            let mut reader = Reader::new(name);
            reader.callable_regions = callable_regions;
            reader.project_owners(project);
            let Some(form) = reader.peek_compound::<NameForm>() else {
                if reader.opens_vocabulary_compound() {
                    return Err(Error::MalformedIdentity);
                }
                return visitor.embedded_name(name).map(|()| None);
            };
            reader.production::<NameForm>()?;
            match form {
                NameForm::Nominal => compound(&mut reader, visitor, nominal)?,
                NameForm::CompilerType => compound(&mut reader, visitor, compiler_type)?,
                NameForm::DerivedApplication => compound(&mut reader, visitor, type_identity)?,
                NameForm::PlacedField => compound(&mut reader, visitor, placed_field)?,
                NameForm::PlacedOperation => compound(&mut reader, visitor, |reader, visitor| {
                    if reader.production::<NameForm>()? != NameForm::PlacedField {
                        return Err(Error::MalformedIdentity);
                    }
                    compound(reader, visitor, placed_field)?;
                    reader.expect(b',')?;
                    reader.opaque(Label::Operation, visitor)?;
                    reader.expect(b',')?;
                    reader.opaque(Label::Role, visitor)
                })?,
                NameForm::InvalidDerivedOrigin => {
                    return Err(unadmitted(Unadmitted::InvalidIdentity));
                }
            }
            reader.finish()?;
            Ok(reader.projected())
        })
    }

    pub(super) fn nominal_coordinates<'text>(
        reader: &mut Reader<'text>,
        visitor: &mut dyn TypeIdentityPackageOwnerVisitor,
    ) -> Result<(OwnerForm, Option<[u8; 32]>, std::borrow::Cow<'text, str>)> {
        let (owner, digest) = owner(reader, visitor)?;
        reader.expect(b',')?;
        let path = reader.atom(Label::Path, visitor)?;
        Ok((owner, digest, path))
    }

    fn nominal(
        reader: &mut Reader<'_>,
        visitor: &mut dyn TypeIdentityPackageOwnerVisitor,
    ) -> Result {
        let (owner, digest, path) = nominal_coordinates(reader, visitor)?;
        visitor.nominal_declaration(owner, digest, &path)
    }

    fn compiler_type(
        reader: &mut Reader<'_>,
        visitor: &mut dyn TypeIdentityPackageOwnerVisitor,
    ) -> Result {
        reader.opaque(Label::Atom, visitor)
    }

    fn placed_field(
        reader: &mut Reader<'_>,
        visitor: &mut dyn TypeIdentityPackageOwnerVisitor,
    ) -> Result {
        type_identity(reader, visitor)?;
        reader.expect(b',')?;
        match reader.peek::<Label>() {
            Some(Label::Member) => reader.opaque(Label::Member, visitor),
            _ => reader.opaque(Label::Field, visitor),
        }
    }

    fn owner_digest(
        reader: &mut Reader<'_>,
        visitor: &mut dyn TypeIdentityPackageOwnerVisitor,
    ) -> Result<[u8; 32]> {
        let hexadecimal = reader.leaf_byte_atom(visitor)?;
        if hexadecimal.len() != 64 {
            return Err(Error::MalformedIdentity);
        }
        let mut digest = [0; 32];
        for (output, pair) in digest
            .iter_mut()
            .zip(hexadecimal.as_bytes().as_chunks::<2>().0)
        {
            let value = |byte| {
                if byte <= b'9' {
                    byte - b'0'
                } else {
                    byte - b'a' + 10
                }
            };
            *output = (value(pair[0]) << 4) | value(pair[1]);
        }
        Ok(digest)
    }

    fn owner(
        reader: &mut Reader<'_>,
        visitor: &mut dyn TypeIdentityPackageOwnerVisitor,
    ) -> Result<(OwnerForm, Option<[u8; 32]>)> {
        let start = reader.position();
        let form = reader.production::<OwnerForm>()?;
        match form {
            OwnerForm::Package => {
                let digest = owner_digest(reader, visitor)?;
                if digest == [0; 32] {
                    return Err(Error::MalformedIdentity);
                }
                visitor.package_owner(digest)?;
                Ok((form, Some(digest)))
            }
            OwnerForm::ToolchainSource => {
                let digest = owner_digest(reader, visitor)?;
                if reader.projects_owners() {
                    reader.replace_owner(start, super::encoding::bare(OwnerForm::Toolchain));
                }
                Ok((form, Some(digest)))
            }
            OwnerForm::Toolchain => {
                visitor.descriptive_toolchain_owner()?;
                Ok((form, None))
            }
            OwnerForm::Unresolved => Err(unadmitted(Unadmitted::InvalidIdentity)),
        }
    }

    fn constraint(
        reader: &mut Reader<'_>,
        visitor: &mut dyn TypeIdentityPackageOwnerVisitor,
    ) -> Result {
        match reader.production::<ConstraintForm>()? {
            ConstraintForm::ArithmeticDomain | ConstraintForm::NamedConstraint => {
                compound(reader, visitor, |reader, visitor| {
                    reader.opaque(Label::Name, visitor)
                })
            }
            ConstraintForm::DeclaredDomain => compound(reader, visitor, declared_domain),
            ConstraintForm::CompilerDomain => compound(reader, visitor, compiler_domain),
        }
    }

    fn declared_domain(
        reader: &mut Reader<'_>,
        visitor: &mut dyn TypeIdentityPackageOwnerVisitor,
    ) -> Result {
        let start = reader.position();
        let name = reader.atom(Label::Name, visitor)?;
        let mut nested = Reader::new(&name);
        nested.project_owners(reader.projects_owners());
        let projected =
            if nested.peek_compound::<ConstraintForm>() == Some(ConstraintForm::DeclaredDomain) {
                constraint(&mut nested, visitor)?;
                nested.finish()?;
                nested.projected()
            } else {
                project_name(
                    &name,
                    visitor,
                    reader.callable_regions,
                    reader.projects_owners(),
                )?
            };
        if let Some(projected) = projected {
            reader.replace_owner(start, super::encoding::atom(Label::Name, &projected));
        }
        while reader.next(b',') {
            reader.expect(b',')?;
            type_identity(reader, visitor)?;
        }
        Ok(())
    }

    fn compiler_domain(
        reader: &mut Reader<'_>,
        visitor: &mut dyn TypeIdentityPackageOwnerVisitor,
    ) -> Result {
        let family = reader.atom(Label::Family, visitor)?;
        let family = DomainFamily::parse(&family).ok_or(Error::MalformedIdentity)?;
        reader.expect(b',')?;
        match family {
            DomainFamily::Value => reader.opaque(Label::Domain, visitor),
            DomainFamily::OmegaLayout => {
                reader.opaque(Label::Grammar, visitor)?;
                while reader.next(b',') {
                    reader.expect(b',')?;
                    reader.expect_tag(Label::Schema)?;
                    compound(reader, visitor, type_identity)?;
                }
                Ok(())
            }
        }
    }
}
mod index {

    use super::grammar::{self, compound};
    use super::vocabulary::{
        ArrayLengthForm, FieldActionForm, IndexForm, Label, PatternForm, RegionForm, TypeForm,
        Unadmitted,
    };
    use super::{
        Error, Result, TypeIdentityPackageOwnerVisitor, framing::Reader, scoped, unadmitted,
    };
    use numerics::arithmetic::ArithmeticDomain;

    pub(super) fn array_length(
        reader: &mut Reader<'_>,
        visitor: &mut dyn TypeIdentityPackageOwnerVisitor,
    ) -> Result {
        match reader.production::<ArrayLengthForm>()? {
            ArrayLengthForm::Literal => reader.leaf_opaque(visitor),
            ArrayLengthForm::ConstParameter | ArrayLengthForm::ConstCall => {
                grammar::name_value(reader, visitor)
            }
            ArrayLengthForm::ConstExpression => compound(reader, visitor, expression),
            ArrayLengthForm::InvalidExpression => Err(unadmitted(Unadmitted::InvalidIdentity)),
        }
    }

    pub(super) fn expression(
        reader: &mut Reader<'_>,
        visitor: &mut dyn TypeIdentityPackageOwnerVisitor,
    ) -> Result {
        match reader.production::<IndexForm>()? {
            IndexForm::ConstName => grammar::name_value(reader, visitor),
            IndexForm::CanonicalConst => grammar::canonical_const(reader, visitor),
            IndexForm::IntegerConst
            | IndexForm::Integer
            | IndexForm::Boolean
            | IndexForm::Float
            | IndexForm::UndeterminedNan => reader.leaf_opaque(visitor),
            IndexForm::String => reader.leaf_byte_atom(visitor).map(|_| ()),
            IndexForm::BitwiseNot
            | IndexForm::LogicalNot
            | IndexForm::Borrow
            | IndexForm::CaseComponent
            | IndexForm::MutableBorrow
            | IndexForm::WriteOnlyBorrow => compound(reader, visitor, expression),
            operator @ (IndexForm::Add
            | IndexForm::And
            | IndexForm::BitwiseAnd
            | IndexForm::BitwiseOr
            | IndexForm::BitwiseXor
            | IndexForm::Divide
            | IndexForm::Equal
            | IndexForm::Greater
            | IndexForm::GreaterOrEqual
            | IndexForm::Less
            | IndexForm::LessOrEqual
            | IndexForm::Modulo
            | IndexForm::Multiply
            | IndexForm::NotEqual
            | IndexForm::Or
            | IndexForm::ShiftLeft
            | IndexForm::ShiftRight
            | IndexForm::Subtract
            | IndexForm::CaseMembership) => compound(reader, visitor, |reader, visitor| {
                if reader.peek::<Label>() == Some(Label::Domain) {
                    if !matches!(
                        operator,
                        IndexForm::Add
                            | IndexForm::Subtract
                            | IndexForm::Multiply
                            | IndexForm::Divide
                            | IndexForm::Modulo
                            | IndexForm::ShiftLeft
                            | IndexForm::ShiftRight
                    ) || ArithmeticDomain::from_name(&reader.atom(Label::Domain, visitor)?)
                        .is_none()
                    {
                        return Err(Error::MalformedIdentity);
                    }
                    let mut carrier = || {
                        reader.expect(b',')?;
                        numerics::integer_carrier::FixedInteger::from_decimal_spelling(
                            &reader.atom(Label::Type, visitor)?,
                        )
                        .ok_or(Error::MalformedIdentity)
                    };
                    let [left, right] = [carrier()?, carrier()?];
                    if !matches!(operator, IndexForm::ShiftLeft | IndexForm::ShiftRight)
                        && left != right
                    {
                        return Err(Error::MalformedIdentity);
                    }
                    reader.expect(b',')?;
                    expression(reader, visitor)?;
                    reader.expect(b',')?;
                    return expression(reader, visitor);
                }
                let licensed = reader.peek::<Label>() == Some(Label::Operation);
                if licensed {
                    embedded_operation(reader, visitor)?;
                    reader.expect(b',')?;
                    embedded_algebra(reader, visitor)?;
                    reader.expect(b',')?;
                }
                expression(reader, visitor)?;
                reader.expect(b',')?;
                expression(reader, visitor)?;
                if licensed {
                    while reader.next(b',') {
                        reader.expect(b',')?;
                        expression(reader, visitor)?;
                    }
                }
                Ok(())
            }),
            IndexForm::RuntimeCall => compound(reader, visitor, |reader, visitor| {
                let previous = reader.callable_regions;
                reader.callable_regions = true;
                let result = (|| {
                    expression(reader, visitor)?;
                    reader.expect(b',')?;
                    grammar::type_identity(reader, visitor)?;
                    while reader.next(b',') {
                        reader.expect(b',')?;
                        if reader.peek::<Label>() == Some(Label::StaticArguments) {
                            reader.expect_tag(Label::StaticArguments)?;
                            compound(reader, visitor, |reader, visitor| {
                                static_argument(reader, visitor)?;
                                while reader.next(b',') {
                                    reader.expect(b',')?;
                                    static_argument(reader, visitor)?;
                                }
                                Ok(())
                            })?;
                        } else {
                            expression(reader, visitor)?;
                        }
                    }
                    Ok(())
                })();
                reader.callable_regions = previous;
                result
            }),
            IndexForm::Call => compound(reader, visitor, |reader, visitor| {
                grammar::name_atom(reader, Label::Target, visitor)?;
                while reader.next(b',') {
                    reader.expect(b',')?;
                    if reader.peek::<Label>() == Some(Label::StaticArguments) {
                        reader.expect_tag(Label::StaticArguments)?;
                        compound(reader, visitor, |reader, visitor| {
                            static_argument(reader, visitor)?;
                            while reader.next(b',') {
                                reader.expect(b',')?;
                                static_argument(reader, visitor)?;
                            }
                            Ok(())
                        })?;
                    } else {
                        expression(reader, visitor)?;
                    }
                }
                Ok(())
            }),
            IndexForm::Cast => compound(reader, visitor, |reader, visitor| {
                expression(reader, visitor)?;
                reader.expect(b',')?;
                grammar::type_identity(reader, visitor)?;
                reader.expect(b',')?;
                let domain = reader.atom(Label::Domain, visitor)?;
                if ArithmeticDomain::from_name(&domain).is_none()
                    && domain != ArithmeticDomain::Exact.name()
                {
                    return Err(Error::MalformedIdentity);
                }
                Ok(())
            }),
            IndexForm::ArrayLiteral => compound(reader, visitor, |reader, visitor| {
                if !reader.next(b')') {
                    expression(reader, visitor)?;
                    while reader.next(b',') {
                        reader.expect(b',')?;
                        expression(reader, visitor)?;
                    }
                }
                Ok(())
            }),
            IndexForm::Indexed | IndexForm::InclusiveRange | IndexForm::ExclusiveRange => {
                compound(reader, visitor, |reader, visitor| {
                    expression(reader, visitor)?;
                    reader.expect(b',')?;
                    expression(reader, visitor)
                })
            }
            IndexForm::Member => compound(reader, visitor, |reader, visitor| {
                expression(reader, visitor)?;
                reader.expect(b',')?;
                reader.opaque(Label::Member, visitor)?;
                while reader.next(b',') {
                    reader.expect(b',')?;
                    reader.opaque(Label::Case, visitor)?;
                }
                Ok(())
            }),
            IndexForm::StructLiteral => compound(reader, visitor, |reader, visitor| {
                grammar::name_atom(reader, Label::Type, visitor)?;
                while reader.next(b',') {
                    reader.expect(b',')?;
                    if reader.peek::<Label>() == Some(Label::Case) {
                        reader.opaque(Label::Case, visitor)?;
                    } else {
                        reader.expect_tag(Label::Field)?;
                        compound(reader, visitor, |reader, visitor| {
                            reader.opaque(Label::Name, visitor)?;
                            reader.expect(b',')?;
                            expression(reader, visitor)
                        })?;
                    }
                }
                Ok(())
            }),
            IndexForm::TypeExpression | IndexForm::ZeroValue => {
                compound(reader, visitor, grammar::type_identity)
            }
            IndexForm::MachineValue => compound(reader, visitor, |reader, visitor| {
                let previous = reader.callable_regions;
                reader.callable_regions = true;
                let result = grammar::callable_child(reader, visitor);
                reader.callable_regions = previous;
                result
            }),
            IndexForm::Atomic => compound(reader, visitor, |reader, visitor| {
                expression(reader, visitor)?;
                reader.expect(b',')?;
                expression(reader, visitor)?;
                reader.expect(b',')?;
                reader.opaque(Label::Ordering, visitor)?;
                reader.expect(b',')?;
                reader.opaque(Label::ResultCustody, visitor)
            }),
            IndexForm::Match => compound(reader, visitor, |reader, visitor| {
                if reader.peek::<Label>() == Some(Label::Subjects) {
                    reader.expect_tag(Label::Subjects)?;
                    compound(reader, visitor, |reader, visitor| {
                        expression(reader, visitor)?;
                        reader.expect(b',')?;
                        expression(reader, visitor)?;
                        while reader.next(b',') {
                            reader.expect(b',')?;
                            expression(reader, visitor)?;
                        }
                        Ok(())
                    })?;
                } else {
                    expression(reader, visitor)?;
                }
                while reader.next(b',') {
                    reader.expect(b',')?;
                    reader.expect_tag(Label::Arm)?;
                    compound(reader, visitor, |reader, visitor| {
                        pattern(reader, visitor)?;
                        reader.expect(b',')?;
                        expression(reader, visitor)
                    })?;
                }
                Ok(())
            }),
            IndexForm::SavedSubject => compound(reader, visitor, |reader, visitor| {
                reader.opaque(Label::Depth, visitor)?;
                if reader.next(b',') {
                    reader.expect(b',')?;
                    expression(reader, visitor)?;
                }
                Ok(())
            }),
            IndexForm::StaticApplication => Err(Error::MalformedIdentity),
            IndexForm::UnsupportedConstSubstitution | IndexForm::UnboundMatchSubject => {
                Err(unadmitted(Unadmitted::InvalidIdentity))
            }
        }
    }

    fn pattern(
        reader: &mut Reader<'_>,
        visitor: &mut dyn TypeIdentityPackageOwnerVisitor,
    ) -> Result {
        match reader.peek::<PatternForm>() {
            None => expression(reader, visitor),
            Some(PatternForm::Wildcard) => {
                reader.production::<PatternForm>()?;
                scoped(visitor, |_| Ok(()))
            }
            Some(PatternForm::Components) => {
                reader.production::<PatternForm>()?;
                compound(reader, visitor, |reader, visitor| {
                    group(reader, visitor, pattern)
                })
            }
            Some(PatternForm::Guarded) => {
                reader.production::<PatternForm>()?;
                compound(reader, visitor, |reader, visitor| {
                    pattern(reader, visitor)?;
                    reader.expect(b',')?;
                    expression(reader, visitor)
                })
            }
            Some(PatternForm::Destructure) => {
                reader.production::<PatternForm>()?;
                compound(reader, visitor, |reader, visitor| {
                    expression(reader, visitor)?;
                    reader.expect(b',')?;
                    reader.expect_tag(Label::Fields)?;
                    compound(reader, visitor, |reader, visitor| {
                        group(reader, visitor, destructured_field)
                    })?;
                    reader.expect(b',')?;
                    reader.opaque(Label::Rest, visitor)?;
                    reader.expect(b',')?;
                    if reader.peek::<Label>() == Some(Label::NoGuard) {
                        reader.expect_tag(Label::NoGuard)?;
                        scoped(visitor, |_| Ok(()))?;
                    } else {
                        expression(reader, visitor)?;
                    }
                    reader.expect(b',')?;
                    reader.expect_tag(Label::ProofSelectors)?;
                    compound(reader, visitor, |reader, visitor| {
                        group(reader, visitor, proof_selector)
                    })
                })
            }
        }
    }

    fn group(
        reader: &mut Reader<'_>,
        visitor: &mut dyn TypeIdentityPackageOwnerVisitor,
        member: fn(&mut Reader<'_>, &mut dyn TypeIdentityPackageOwnerVisitor) -> Result,
    ) -> Result {
        if reader.next(b')') {
            return Ok(());
        }
        member(reader, visitor)?;
        while reader.next(b',') {
            reader.expect(b',')?;
            member(reader, visitor)?;
        }
        Ok(())
    }

    fn destructured_field(
        reader: &mut Reader<'_>,
        visitor: &mut dyn TypeIdentityPackageOwnerVisitor,
    ) -> Result {
        reader.expect_tag(Label::Field)?;
        compound(reader, visitor, |reader, visitor| {
            grammar::name_atom(reader, Label::Name, visitor)?;
            reader.expect(b',')?;
            match reader.production::<FieldActionForm>()? {
                FieldActionForm::Bind
                | FieldActionForm::Waive
                | FieldActionForm::BindCase
                | FieldActionForm::WaiveCase => scoped(visitor, |_| Ok(())),
                FieldActionForm::Equal => compound(reader, visitor, expression),
            }
        })
    }

    fn proof_selector(
        reader: &mut Reader<'_>,
        visitor: &mut dyn TypeIdentityPackageOwnerVisitor,
    ) -> Result {
        reader.expect_tag(Label::ProofSelector)?;
        compound(reader, visitor, |reader, visitor| {
            reader.opaque(Label::Field, visitor)?;
            reader.expect(b',')?;
            reader.opaque(Label::Binding, visitor)
        })
    }

    pub(super) fn static_argument(
        reader: &mut Reader<'_>,
        visitor: &mut dyn TypeIdentityPackageOwnerVisitor,
    ) -> Result {
        if reader.peek::<RegionForm>().is_some() {
            return if !reader.callable_regions
                && reader.peek::<RegionForm>() == Some(RegionForm::Region)
            {
                grammar::declared_region(reader, visitor, reader.position())
            } else {
                grammar::region(reader, visitor)
            };
        }
        if reader.peek::<IndexForm>() == Some(IndexForm::StaticApplication) {
            reader.production::<IndexForm>()?;
            visitor.enter_static_application()?;
            let result = compound(reader, visitor, |reader, visitor| {
                let mut ordinal = 0_u32;
                let mut start = reader.position();
                visitor.enter_static_argument(ordinal)?;
                expression(reader, visitor)?;
                visitor.static_argument(ordinal, reader.consumed_since(start))?;
                while reader.next(b',') {
                    reader.expect(b',')?;
                    ordinal = ordinal.checked_add(1).ok_or(Error::ResourceLimitExceeded)?;
                    start = reader.position();
                    visitor.enter_static_argument(ordinal)?;
                    if reader.peek::<Label>() == Some(Label::Lifetime) {
                        reader.opaque(Label::Lifetime, visitor)?;
                    } else {
                        static_argument(reader, visitor)?;
                    }
                    visitor.static_argument(ordinal, reader.consumed_since(start))?;
                }
                Ok(())
            });
            visitor.leave_static_application();
            return result;
        }
        if reader.peek::<TypeForm>().is_some() {
            grammar::type_identity(reader, visitor)
        } else {
            expression(reader, visitor)
        }
    }

    fn embedded_operation(
        reader: &mut Reader<'_>,
        visitor: &mut dyn TypeIdentityPackageOwnerVisitor,
    ) -> Result {
        let value = reader.atom(Label::Operation, visitor)?;
        let mut nested = Reader::new(&value);
        nested.expect_tag(Label::OpenIndexOperation)?;
        compound(&mut nested, visitor, |nested, visitor| {
            grammar::name_atom(nested, Label::Symbol, visitor)?;
            nested.expect(b',')?;
            nested.opaque(Label::Contract, visitor)
        })?;
        nested.finish()
    }

    fn embedded_algebra(
        reader: &mut Reader<'_>,
        visitor: &mut dyn TypeIdentityPackageOwnerVisitor,
    ) -> Result {
        let value = reader.atom(Label::Algebra, visitor)?;
        let mut nested = Reader::new(&value);
        nested.expect_tag(Label::OpenIndexAlgebra)?;
        compound(&mut nested, visitor, |nested, visitor| {
            let provider = nested.atom(Label::Provider, visitor)?;
            let mut operand = Reader::new(&provider);
            static_argument(&mut operand, visitor)?;
            operand.finish()?;
            nested.expect(b',')?;
            grammar::name_atom(nested, Label::Trait, visitor)?;
            nested.expect(b',')?;
            nested.opaque(Label::Requirement, visitor)
        })?;
        nested.finish()
    }
}
mod lifetime_partition {
    pub fn normalize_requirement_lifetime_partition(raw: &[u32]) -> Vec<u32> {
        let mut representatives = Vec::new();
        raw.iter()
            .map(|ordinal| {
                if let Some(index) = representatives
                    .iter()
                    .position(|representative| representative == ordinal)
                {
                    u32::try_from(index).expect("lifetime partition index exceeds u32")
                } else {
                    representatives.push(*ordinal);
                    u32::try_from(representatives.len() - 1)
                        .expect("lifetime partition index exceeds u32")
                }
            })
            .collect()
    }
}
pub mod vocabulary {

    pub trait Spelled: Copy {
        fn spelling(self) -> &'static str;
    }

    pub trait Vocabulary: Spelled + 'static {
        const ALL: &'static [Self];

        fn parse(spelling: &str) -> Option<Self>;
    }

    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub enum Unadmitted {
        InvalidIdentity,
        ApplicationScope,
    }

    macro_rules! vocabulary {
        ($($(#[$enum_meta:meta])* $name:ident { $($(#[$variant_meta:meta])* $variant:ident = $spelling:literal,)+ })+) => {
            $(
                $(#[$enum_meta])*
                #[derive(Debug, Clone, Copy, PartialEq, Eq)]
                pub enum $name {
                    $($(#[$variant_meta])* $variant,)+
                }

                impl Spelled for $name {
                    fn spelling(self) -> &'static str {
                        match self {
                            $(Self::$variant => $spelling,)+
                        }
                    }
                }

                impl Vocabulary for $name {
                    const ALL: &'static [Self] = &[$(Self::$variant,)+];

                    fn parse(spelling: &str) -> Option<Self> {
                        match spelling {
                            $($spelling => Some(Self::$variant),)+
                            _ => None,
                        }
                    }
                }
            )+

            pub fn is_vocabulary_spelling(spelling: &str) -> bool {
                false $(|| $name::parse(spelling).is_some())+
            }

            #[cfg(test)]
            pub(crate) fn audit() {
                $(audit_enum::<$name>(stringify!($name));)+
            }
        };
    }

    #[cfg(test)]
    fn audit_enum<F: Vocabulary + PartialEq + std::fmt::Debug>(name: &str) {
        let mut seen = Vec::new();
        for form in F::ALL {
            let spelling = form.spelling();
            assert!(!seen.contains(&spelling), "{name} repeats `{spelling}`");
            seen.push(spelling);
            assert_eq!(
                F::parse(spelling).as_ref(),
                Some(form),
                "{name} `{spelling}`"
            );
            let mut reader = super::framing::Reader::new(spelling);
            assert!(
                reader.production::<F>().as_ref() == Ok(form) && reader.finish().is_ok(),
                "{name} `{spelling}` must lex as one tag"
            );
        }
    }

    vocabulary! {
        TypeForm {
            Unit = "unit",
            Nominal = "nominal",
            CompilerType = "compiler-type",
            Reference = "ref",
            MutableReference = "ref-mut",
            WriteOnlyReference = "ref-write",
            Slice = "slice",
            Array = "array",
            Constrained = "constrained",
            Generic = "generic",
            Named = "named",

            IndexExpression = "index-expression",
            Callable = "callable",
        }

        CallableForm {
            Record = "callable-record",
            Atom = "callable-atom",
            Name = "callable-name",
            Type = "callable-type",
            Index = "callable-index",
        }

        NameForm {
            Nominal = "nominal",
            CompilerType = "compiler-type",
            DerivedApplication = "derived-application",
            PlacedField = "placed-field",
            PlacedOperation = "placed-operation",
            InvalidDerivedOrigin = "invalid-derived-origin",
        }

        OwnerForm {
            Package = "package-owner",
            ToolchainSource = "toolchain-source-owner",
            Toolchain = "toolchain-owner",
            Unresolved = "unresolved-owner",
        }

        ConstraintForm {
            ArithmeticDomain = "arithmetic-domain",
            NamedConstraint = "named-constraint",
            DeclaredDomain = "declared-domain",
            CompilerDomain = "compiler-domain",
        }

        DomainFamily {
            Value = "value",
            OmegaLayout = "omega-layout",
        }

        ArrayLengthForm {
            Literal = "literal",
            ConstParameter = "const-parameter",
            ConstCall = "const-call",
            ConstExpression = "const-expression",
            InvalidExpression = "invalid-array-expression",
        }

        IndexForm {
            ConstName = "const-name",
            CanonicalConst = "canonical-const",
            IntegerConst = "integer-const",
            Integer = "integer",
            Boolean = "boolean",
            Float = "float",
            String = "string",
            UndeterminedNan = "undetermined-nan",
            BitwiseNot = "bitwise-not",
            LogicalNot = "logical-not",
            Add = "add",
            And = "and",
            BitwiseAnd = "bitwise-and",
            BitwiseOr = "bitwise-or",
            BitwiseXor = "bitwise-xor",
            Divide = "divide",
            Equal = "equal",
            Greater = "greater",
            GreaterOrEqual = "greater-or-equal",
            Less = "less",
            LessOrEqual = "less-or-equal",
            Modulo = "modulo",
            Multiply = "multiply",
            NotEqual = "not-equal",
            Or = "or",
            ShiftLeft = "shift-left",
            ShiftRight = "shift-right",
            Subtract = "subtract",
            CaseMembership = "case_membership",
            Call = "call",
            RuntimeCall = "runtime-call",
            Cast = "cast",
            ArrayLiteral = "array-literal",
            Indexed = "indexed",
            Member = "member",
            Borrow = "borrow",
            MutableBorrow = "borrow-mut",
            WriteOnlyBorrow = "borrow-write",
            InclusiveRange = "range-inclusive",
            ExclusiveRange = "range-exclusive",
            StructLiteral = "struct-literal",
            TypeExpression = "type-expression",
            ZeroValue = "zero-value",
            Atomic = "atomic",
            Match = "match",
            SavedSubject = "saved-subject",
            /// `case-component(<index>)`: the case view of the same saved value.
            CaseComponent = "case-component",
            /// `static-application(<index>,<argument or lifetime(<text>)>*)`: a
            /// selected declaration with its static operands.
            StaticApplication = "static-application",
            MachineValue = "machine-value",
            UnsupportedConstSubstitution = "unsupported-const-substitution",
            UnboundMatchSubject = "unbound-match-subject",
        }

        RegionForm {
            Region = "region",
            Elided = "elided-region",
            Unresolved = "unresolved-region",
        }

        PatternForm {
            Wildcard = "wildcard",
            Destructure = "destructure",
            Components = "components",
            Guarded = "guarded",
        }

        FieldActionForm {
            Bind = "bind",
            BindCase = "bind-case",
            /// `equal(<index>)`
            Equal = "equal",
            Waive = "waive",
            WaiveCase = "waive-case",
        }

        Label {
            Name = "name",
            Path = "path",
            Atom = "atom",
            Type = "type",
            Encoding = "encoding",
            Family = "family",
            Domain = "domain",
            Grammar = "grammar",
            Schema = "schema",
            Target = "target",
            StaticArguments = "static-arguments",
            Operation = "operation",
            Algebra = "algebra",
            OpenIndexOperation = "open-index-operation",
            OpenIndexAlgebra = "open-index-algebra",
            Symbol = "symbol",
            Contract = "contract",
            Provider = "provider",
            Trait = "trait",
            Requirement = "requirement",
            Lifetime = "lifetime",
            Ordering = "ordering",
            ResultCustody = "result-custody",
            Member = "member",
            Case = "case",
            Field = "field",
            Fields = "fields",
            Arm = "arm",
            Subjects = "subjects",
            NoGuard = "no-guard",
            Rest = "rest",
            ProofSelectors = "proof-selectors",
            ProofSelector = "proof-selector",
            Binding = "binding",
            Depth = "depth",
            Role = "role",
            Owner = "owner",
            Ordinal = "ordinal",
            Kind = "kind",
            Declaration = "declaration",
        }
    }
}
pub use callable_display::{callable_display_path, callable_display_signature, display_type};
pub use lifetime_partition::normalize_requirement_lifetime_partition;

/// Source publication and receiving checks must name a package declaration
/// with the same package digest and declaration path.
pub fn package_declaration_identity(
    package: semantic_vocabulary::PackageKeyIdentity,
    path: &str,
) -> String {
    let owner = wire::digest_encoder::hex(&package.digest());
    format!("package:{owner}::{path}")
}

/// A closed declaration and its physical ABI retain the same complete static
/// application in different existing identities. Match their template, owner
/// and ordered operands without treating the template alone as the closed call.
pub fn closed_requirement_matches_calling_abi(
    declaration: &str,
    template: &str,
    nominal_template: &str,
    callable: &str,
    abi: &semantic_vocabulary::CallingAbiIdentity,
) -> Result<bool, TypeIdentityVisitError> {
    use encoding::CoordinateTag;
    use semantic_vocabulary::CallingOperandKind;
    use vocabulary::Label;

    abi.validate().map_err(|_| Error::MalformedIdentity)?;
    if template.is_empty() {
        return Err(Error::MalformedIdentity);
    }
    let mut syntax = DeclarationIdentitySyntax::default();
    let mut reader = framing::Reader::new(declaration);
    reader.callable_regions = true;
    reader.expect_tag(CoordinateTag::ClosedRequirement)?;
    let matched = grammar::compound(&mut reader, &mut syntax, |reader, syntax| {
        let actual_template = reader.atom(CoordinateTag::Template, syntax)?;
        reader.expect(b',')?;
        let owner = reader.atom(CoordinateTag::TraitApplication, syntax)?;
        let mut owner_reader = framing::Reader::new(&owner);
        owner_reader.callable_regions = true;
        trait_application(&mut owner_reader, syntax)?;
        owner_reader.finish()?;
        reader.expect(b',')?;
        reader.expect_tag(CoordinateTag::LocalArguments)?;
        let operands_match = grammar::compound(reader, syntax, |reader, syntax| {
            let mut ordinal = 0_usize;
            let mut matched = true;
            while !reader.next(b')') {
                if ordinal != 0 {
                    reader.expect(b',')?;
                }
                reader.expect_tag(CoordinateTag::Parameter)?;
                let matches = grammar::compound(reader, syntax, |reader, syntax| {
                    let kind = reader.atom(Label::Kind, syntax)?;
                    reader.expect(b',')?;
                    let start = reader.position();
                    index::static_argument(reader, syntax)?;
                    let identity = reader.consumed_since(start);
                    Ok(abi.operands.get(ordinal).is_some_and(|operand| {
                        let expected_kind = match operand.kind {
                            CallingOperandKind::Type => "type",
                            CallingOperandKind::Const => "const",
                            CallingOperandKind::Value => "value",
                            CallingOperandKind::Machine => "machine",
                            CallingOperandKind::Implementation => "conformance",
                            CallingOperandKind::Proposition => "proposition",
                            CallingOperandKind::Proof => "proof",
                        };
                        usize::try_from(operand.ordinal).ok() == Some(ordinal)
                            && kind == expected_kind
                            && identity == operand.identity
                    }))
                })?;
                matched &= matches;
                ordinal = ordinal.checked_add(1).ok_or(Error::ResourceLimitExceeded)?;
            }
            Ok(matched && ordinal == abi.operands.len())
        })?;
        Ok(actual_template == template && owner == abi.declaring_application && operands_match)
    })?;
    reader.finish()?;
    Ok(matched && closed_callable_matches(callable, template, nominal_template, abi, &mut syntax)?)
}

/// Compare the retained closed callable with the same original method and
/// ordered ABI arguments during inert package review. Declaration custody
/// remains with the caller; malformed or unsupported identities refuse.
pub fn closed_callable_matches_calling_abi(
    callable: &str,
    semantic_template: &str,
    nominal_template: &str,
    abi: &semantic_vocabulary::CallingAbiIdentity,
) -> Result<bool, TypeIdentityVisitError> {
    abi.validate().map_err(|_| Error::MalformedIdentity)?;
    closed_callable_matches(
        callable,
        semantic_template,
        nominal_template,
        abi,
        &mut DeclarationIdentitySyntax::default(),
    )
}

fn trait_application(
    reader: &mut framing::Reader<'_>,
    syntax: &mut dyn TypeIdentityPackageOwnerVisitor,
) -> Result {
    use encoding::CoordinateTag;
    reader.expect_tag(CoordinateTag::TraitApplication)?;
    grammar::compound(reader, syntax, |reader, syntax| {
        grammar::name_atom(reader, CoordinateTag::Declaration, syntax)?;
        for tag in [CoordinateTag::Arguments, CoordinateTag::Lifetimes] {
            reader.expect(b',')?;
            reader.expect_tag(tag)?;
            grammar::compound(reader, syntax, |reader, syntax| {
                let mut first = true;
                while !reader.next(b')') {
                    if !first {
                        reader.expect(b',')?;
                    }
                    first = false;
                    index::static_argument(reader, syntax)?;
                }
                Ok(())
            })?;
        }
        Ok(())
    })
}

/// Check the complete callable framing and its nominal owner without requiring
/// a concrete application or arguments for an open declaration.
pub fn callable_belongs_to_declaration(callable: &str, nominal: &str) -> bool {
    callable_coordinates(callable, &mut DeclarationIdentitySyntax::default())
        .is_ok_and(|(path, _)| path == nominal)
}

fn callable_coordinates<'a>(
    callable: &'a str,
    syntax: &mut dyn TypeIdentityPackageOwnerVisitor,
) -> Result<(std::borrow::Cow<'a, str>, std::borrow::Cow<'a, str>)> {
    use encoding::CoordinateTag;
    let mut reader = framing::Reader::new(callable);
    reader.callable_regions = true;
    reader.expect_tag(CoordinateTag::NamedCallable)?;
    let coordinates = grammar::compound(&mut reader, syntax, |reader, syntax| {
        let path = reader.atom(CoordinateTag::Path, syntax)?;
        grammar::semantic_name(&path, syntax, true)?;
        reader.expect(b',')?;
        let parameters = reader.atom(CoordinateTag::Parameters, syntax)?;
        reader.expect(b',')?;
        reader.opaque(CoordinateTag::ResultDispatch, syntax)?;
        Ok((path, parameters))
    })?;
    reader.finish()?;
    Ok(coordinates)
}

fn closed_callable_matches(
    callable: &str,
    semantic_template: &str,
    nominal_template: &str,
    abi: &semantic_vocabulary::CallingAbiIdentity,
    syntax: &mut dyn TypeIdentityPackageOwnerVisitor,
) -> Result<bool> {
    use encoding::CoordinateTag;
    let (path, parameters) = callable_coordinates(callable, syntax)?;
    let (template_path, _) = callable_coordinates(&abi.requirement_identity, syntax)?;
    if template_path != nominal_template {
        return Ok(false);
    }
    let mut nominal = framing::Reader::new(nominal_template);
    nominal.expect_tag(vocabulary::NameForm::Nominal)?;
    let (owner, digest, declared_path) =
        grammar::compound(&mut nominal, syntax, grammar::nominal_coordinates)?;
    nominal.finish()?;
    let package = match (owner, digest) {
        (vocabulary::OwnerForm::Package, Some(digest)) => {
            semantic_vocabulary::PackageKeyIdentity::from_digest(digest)
                .ok_or(Error::MalformedIdentity)?
        }
        // The semantic name alone does not carry the exact source revision
        // of a toolchain declaration. Do not guess an owner correspondence.
        _ => return Err(Error::UnsupportedEmbeddedName),
    };
    let declared_path =
        encoding::callable_declaration_path(&declared_path, &abi.requirement_identity);
    if package_declaration_identity(package, &declared_path) != semantic_template {
        return Ok(false);
    }
    let mut reader = framing::Reader::new(&parameters);
    reader.callable_regions = true;
    reader.expect_tag(CoordinateTag::ClosedRequirement)?;
    let matches = grammar::compound(&mut reader, syntax, |reader, syntax| {
        let template = reader.atom(CoordinateTag::Template, syntax)?;
        reader.expect(b',')?;
        let owner = reader.atom(CoordinateTag::TraitApplication, syntax)?;
        reader.expect(b',')?;
        reader.expect_tag(CoordinateTag::LocalArguments)?;
        let operands_match = grammar::compound(reader, syntax, |reader, syntax| {
            let mut ordinal = 0_usize;
            let mut matched = true;
            while !reader.next(b')') {
                if ordinal != 0 {
                    reader.expect(b',')?;
                }
                let start = reader.position();
                index::static_argument(reader, syntax)?;
                let identity = reader.consumed_since(start);
                matched &= abi.operands.get(ordinal).is_some_and(|operand| {
                    usize::try_from(operand.ordinal).ok() == Some(ordinal)
                        && identity == operand.identity
                });
                ordinal = ordinal.checked_add(1).ok_or(Error::ResourceLimitExceeded)?;
            }
            Ok(matched && ordinal == abi.operands.len())
        })?;
        reader.expect(b',')?;
        // The existing declaration and calling geometry owners check runtime
        // parameter types. Retain their complete framed payload here.
        reader.opaque(CoordinateTag::Parameters, syntax)?;
        Ok(path == template_path
            && template == abi.requirement_identity
            && owner == abi.declaring_application
            && operands_match)
    })?;
    reader.finish()?;
    Ok(matches)
}

// This query validates framing, not package authority. Bound recursive identity
// syntax while leaving declaration custody with the caller's existing owner.
#[derive(Default)]
struct DeclarationIdentitySyntax {
    depth: usize,
    signature_regions: bool,
    require_exact_owners: bool,
}

impl TypeIdentityPackageOwnerVisitor for DeclarationIdentitySyntax {
    fn enter(&mut self) -> Result {
        self.depth = self
            .depth
            .checked_add(1)
            .ok_or(Error::ResourceLimitExceeded)?;
        if self.depth > 128 {
            return Err(Error::ResourceLimitExceeded);
        }
        Ok(())
    }
    fn leave(&mut self) {
        self.depth -= 1;
    }
    fn reserve(&mut self, _: usize) -> Result {
        Ok(())
    }
    fn package_owner(&mut self, _: [u8; 32]) -> Result {
        Ok(())
    }
    fn embedded_name(&mut self, name: &str) -> Result {
        if name.is_empty() {
            return Err(Error::MalformedIdentity);
        }
        Ok(())
    }
    fn descriptive_toolchain_owner(&mut self) -> Result {
        if self.require_exact_owners {
            return Err(Error::MalformedIdentity);
        }
        Ok(())
    }
    fn schema_region(&mut self, _: u32) -> Result {
        if self.signature_regions {
            Ok(())
        } else {
            Err(Error::Unadmitted(vocabulary::Unadmitted::ApplicationScope))
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TypeIdentityVisitError {
    MalformedIdentity,
    ResourceLimitExceeded,
    AllocationFailed,
    UnknownPackage,
    UnsupportedEmbeddedName,
    Unadmitted(vocabulary::Unadmitted),
}

impl std::fmt::Display for TypeIdentityVisitError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.write_str(match self {
            Self::MalformedIdentity => "malformed canonical type identity",
            Self::ResourceLimitExceeded => "canonical identity resource limit exceeded",
            Self::AllocationFailed => "canonical identity allocation failed",
            Self::UnknownPackage => "canonical identity refers to an unknown package",
            Self::UnsupportedEmbeddedName => "unsupported embedded canonical name",
            Self::Unadmitted(vocabulary::Unadmitted::InvalidIdentity) => {
                "canonical identity carries a marker of an invalid identity"
            }
            Self::Unadmitted(vocabulary::Unadmitted::ApplicationScope) => {
                "canonical identity carries a region of an application scope"
            }
        })
    }
}

impl std::error::Error for TypeIdentityVisitError {}

pub trait TypeIdentityPackageOwnerVisitor {
    fn enter(&mut self) -> Result<(), TypeIdentityVisitError>;
    fn leave(&mut self);
    fn reserve(&mut self, owned_bytes: usize) -> Result<(), TypeIdentityVisitError>;
    fn package_owner(&mut self, digest: [u8; 32]) -> Result<(), TypeIdentityVisitError>;
    fn embedded_name(&mut self, name: &str) -> Result<(), TypeIdentityVisitError>;

    /// Source descriptions can name a toolchain declaration before its exact
    /// revision is joined. Ordinary portable identities must still refuse it.
    fn descriptive_toolchain_owner(&mut self) -> Result<(), TypeIdentityVisitError> {
        Err(TypeIdentityVisitError::Unadmitted(
            vocabulary::Unadmitted::InvalidIdentity,
        ))
    }

    fn nominal_declaration(
        &mut self,
        _owner: vocabulary::OwnerForm,
        _digest: Option<[u8; 32]>,
        _path: &str,
    ) -> Result<(), TypeIdentityVisitError> {
        Ok(())
    }

    fn static_name(&mut self, _name: &str) -> Result<(), TypeIdentityVisitError> {
        Ok(())
    }

    fn enter_static_application(&mut self) -> Result<(), TypeIdentityVisitError> {
        Ok(())
    }

    fn leave_static_application(&mut self) {}

    fn enter_static_argument(&mut self, _ordinal: u32) -> Result<(), TypeIdentityVisitError> {
        Ok(())
    }

    fn static_argument(
        &mut self,
        _ordinal: u32,
        _identity: &str,
    ) -> Result<(), TypeIdentityVisitError> {
        Ok(())
    }

    fn enter_type(&mut self, _form: vocabulary::TypeForm) -> Result<(), TypeIdentityVisitError> {
        Ok(())
    }

    fn leave_type(&mut self, _form: vocabulary::TypeForm) {}

    fn enter_type_metadata(&mut self) {}

    fn leave_type_metadata(&mut self) {}

    fn schema_region(&mut self, _ordinal: u32) -> Result<(), TypeIdentityVisitError> {
        Err(TypeIdentityVisitError::Unadmitted(
            vocabulary::Unadmitted::ApplicationScope,
        ))
    }
}

pub fn visit_type_identity_package_owners(
    identity: &str,
    visitor: &mut impl TypeIdentityPackageOwnerVisitor,
) -> Result<(), TypeIdentityVisitError> {
    let mut reader = framing::Reader::new(identity);
    grammar::type_identity(&mut reader, visitor)?;
    reader.finish()
}

/// Check the syntax of a type description within one source compilation.
/// The description may name the local toolchain without its revision. When
/// matching declarations, the caller still checks their exact identities.
pub fn validate_source_type_description(description: &str) -> Result<(), TypeIdentityVisitError> {
    visit_type_identity_package_owners(description, &mut DeclarationIdentitySyntax::default())
}

/// Compare a closed callable type with the same type under exact source ownership.
/// Only nominal owner nodes may acquire revisions. Paths, package digests, type
/// structure and opaque constant payloads must remain byte-for-byte identical.
pub fn exact_type_describes(declared: &str, exact: &str) -> bool {
    let mut reader = framing::Reader::new(exact);
    reader.project_owners(declared != exact);
    let mut syntax = DeclarationIdentitySyntax {
        require_exact_owners: true,
        ..Default::default()
    };
    grammar::type_identity(&mut reader, &mut syntax)
        .and_then(|()| reader.finish())
        .is_ok()
        && reader.projected().as_deref().unwrap_or(exact) == declared
}

#[cfg(test)]
mod exact_type_tests {
    use super::*;
    use encoding::{atom, bare, byte_atom, compound};
    use vocabulary::{Label, NameForm, OwnerForm, TypeForm};

    #[test]
    fn exact_source_owners_preserve_the_complete_declared_type() {
        let nominal = |owner, path| compound(NameForm::Nominal, [owner, atom(Label::Path, path)]);
        let named =
            |owner, path| compound(TypeForm::Named, [atom(Label::Name, &nominal(owner, path))]);
        let declared = named(bare(OwnerForm::Toolchain), "Decision");
        let actual = named(byte_atom(OwnerForm::ToolchainSource, &[1; 32]), "Decision");
        assert!(exact_type_describes(&declared, &actual));
        assert!(exact_type_describes(&actual, &actual));
        assert!(!exact_type_describes(&declared, &declared));
        assert!(!exact_type_describes(
            &declared.replace("Decision", "Other"),
            &actual
        ));
        assert!(!exact_type_describes(
            &compiler_type_identity("u8"),
            &actual
        ));

        let record = |key, ty| {
            compound(
                TypeForm::Generic,
                [
                    atom(
                        Label::Name,
                        &nominal(byte_atom(OwnerForm::Package, &[key; 32]), "ReplyBatch"),
                    ),
                    compound(TypeForm::Slice, [ty]),
                ],
            )
        };
        assert!(exact_type_describes(
            &record(2, declared.clone()),
            &record(2, actual.clone())
        ));
        assert!(!exact_type_describes(
            &record(3, declared),
            &record(2, actual)
        ));
    }
}

/// Borrow the complete ordered arguments of a named generic application.
/// The caller can compare two related carriers without dropping lifetime,
/// machine or const operands, and malformed nested arguments never match.
pub fn named_application_arguments<'a>(
    description: &'a str,
    expected_name: &str,
) -> Result<Option<&'a str>, TypeIdentityVisitError> {
    visit_named_arguments(description, expected_name, false, |_| {})
}

/// Read each complete operand when comparing applications with different
/// telescopes. Nested operands may themselves contain commas and applications.
pub fn named_application_operands<'a>(
    description: &'a str,
    expected_name: &str,
) -> Result<Option<Vec<&'a str>>, TypeIdentityVisitError> {
    named_operands(description, expected_name, false)
}

/// Declared callable signatures carry bound region ordinals even after selection.
pub fn declared_application_operands<'a>(
    description: &'a str,
    expected_name: &str,
) -> Result<Option<Vec<&'a str>>, TypeIdentityVisitError> {
    named_operands(description, expected_name, true)
}

#[derive(Default)]
struct ErasedSchema {
    edits: Vec<(usize, usize, &'static str)>,
    regions: Vec<(usize, u32)>,
}

/// Type arguments select code by their carrier. A declaration also retains
/// each loan as a bound region. Only those grammar nodes may be omitted when
/// comparing the two. When checking a specialization, verify its introduced
/// binders in source order, including an outer borrow before its referent.
pub fn schema_carrier_region_count(
    declared: &str,
    carrier: &str,
    first_region: Option<u32>,
) -> Option<u32> {
    let mut reader = framing::Reader::new(declared);
    reader.erased_schema = Some(Box::default());
    let mut syntax = DeclarationIdentitySyntax {
        signature_regions: true,
        ..Default::default()
    };
    grammar::type_identity(&mut reader, &mut syntax).ok()?;
    reader.finish().ok()?;
    let mut schema = reader.erased_schema?;
    let count = u32::try_from(schema.regions.len()).ok()?;
    if let Some(first) = first_region {
        schema
            .regions
            .sort_unstable_by_key(|(position, _)| *position);
        if !schema
            .regions
            .iter()
            .map(|(_, ordinal)| *ordinal)
            .eq(first..first.checked_add(count)?)
        {
            return None;
        }
    }
    schema.edits.sort_unstable_by_key(|(start, _, _)| *start);
    let mut start = 0;
    let mut remaining = carrier;
    for (from, to, replacement) in schema.edits {
        remaining = remaining
            .strip_prefix(declared.get(start..from)?)?
            .strip_prefix(replacement)?;
        start = to;
    }
    (remaining == declared.get(start..)?).then_some(count)
}

pub fn schema_region(ordinal: usize) -> String {
    use encoding::{atom, compound};
    use vocabulary::{Label, RegionForm};
    compound(
        RegionForm::Region,
        [
            atom(Label::Owner, "schema"),
            atom(Label::Ordinal, &ordinal.to_string()),
        ],
    )
}

fn named_operands<'a>(
    description: &'a str,
    expected_name: &str,
    signature_regions: bool,
) -> Result<Option<Vec<&'a str>>, TypeIdentityVisitError> {
    let mut operands = Vec::new();
    let matched =
        visit_named_arguments(description, expected_name, signature_regions, |argument| {
            operands.push(argument);
        })?;
    Ok(matched.map(|_| operands))
}

fn visit_named_arguments<'a>(
    description: &'a str,
    expected_name: &str,
    signature_regions: bool,
    mut visit: impl FnMut(&'a str),
) -> Result<Option<&'a str>, TypeIdentityVisitError> {
    use vocabulary::{Label, TypeForm};
    let mut reader = framing::Reader::new(description);
    let mut syntax = DeclarationIdentitySyntax {
        signature_regions,
        ..Default::default()
    };
    reader.expect_tag(TypeForm::Generic)?;
    let arguments = grammar::compound(&mut reader, &mut syntax, |reader, syntax| {
        let name = reader.atom(Label::Name, syntax)?;
        let start = reader.position();
        while reader.next(b',') {
            reader.expect(b',')?;
            let argument = reader.position();
            index::static_argument(reader, syntax)?;
            if name == expected_name {
                visit(reader.consumed_since(argument));
            }
        }
        Ok((name == expected_name && start != reader.position())
            .then(|| reader.consumed_since(start)))
    })?;
    reader.finish()?;
    Ok(arguments)
}

/// Visit a declared service and all its binders using the receiver-application grammar.
pub fn visit_trait_application_package_owners(
    identity: &str,
    visitor: &mut impl TypeIdentityPackageOwnerVisitor,
) -> Result<(), TypeIdentityVisitError> {
    let mut reader = framing::Reader::new(identity);
    trait_application(&mut reader, visitor)?;
    reader.finish()
}

pub fn validate_trait_application(identity: &str) -> Result<(), TypeIdentityVisitError> {
    visit_trait_application_package_owners(identity, &mut DeclarationIdentitySyntax::default())
}

/// Read the same argument grammar used inside a canonical type application.
/// Descriptions retain complete machine arguments; consumers compare them to
/// checked declarations only after this whole traversal succeeds.
pub fn visit_static_argument_package_owners(
    identity: &str,
    visitor: &mut impl TypeIdentityPackageOwnerVisitor,
) -> Result<(), TypeIdentityVisitError> {
    let mut reader = framing::Reader::new(identity);
    index::static_argument(&mut reader, visitor)?;
    reader.finish()
}

pub fn validate_static_argument(identity: &str) -> Result<(), TypeIdentityVisitError> {
    visit_static_argument_package_owners(identity, &mut DeclarationIdentitySyntax::default())
}

pub fn malformed_identity_offset(identity: &str) -> Option<usize> {
    struct Unbudgeted;
    impl TypeIdentityPackageOwnerVisitor for Unbudgeted {
        fn enter(&mut self) -> Result {
            Ok(())
        }
        fn leave(&mut self) {}
        fn reserve(&mut self, _: usize) -> Result {
            Ok(())
        }
        fn package_owner(&mut self, _: [u8; 32]) -> Result {
            Ok(())
        }
        fn embedded_name(&mut self, _: &str) -> Result {
            Ok(())
        }
    }
    let mut reader = framing::Reader::new(identity);
    match grammar::type_identity(&mut reader, &mut Unbudgeted).and_then(|()| reader.finish()) {
        Err(Error::MalformedIdentity | Error::Unadmitted(_)) => Some(reader.position()),
        _ => None,
    }
}

type Error = TypeIdentityVisitError;
type Result<T = (), E = Error> = std::result::Result<T, E>;

fn unadmitted(reason: vocabulary::Unadmitted) -> Error {
    Error::Unadmitted(reason)
}

fn scoped<T>(
    visitor: &mut dyn TypeIdentityPackageOwnerVisitor,
    action: impl FnOnce(&mut dyn TypeIdentityPackageOwnerVisitor) -> Result<T>,
) -> Result<T> {
    visitor.enter()?;
    let result = action(visitor);
    visitor.leave();
    result
}

#[cfg(test)]
mod nominal_operand_tests {
    use super::*;

    #[test]
    fn declared_operands_preserve_the_region_and_the_whole_worker_selection() {
        use encoding::{CoordinateTag, atom, bare, compound};
        use vocabulary::{IndexForm, Label, NameForm, OwnerForm, TypeForm};
        let nominal = |path: &str| {
            compound(
                NameForm::Nominal,
                [bare(OwnerForm::Toolchain), atom(Label::Path, path)],
            )
        };
        let callable = compound(
            CoordinateTag::NamedCallable,
            [
                atom(CoordinateTag::Path, &nominal("worker")),
                atom(CoordinateTag::Parameters, ""),
                atom(CoordinateTag::ResultDispatch, ""),
            ],
        );
        let worker = compound(
            IndexForm::StaticApplication,
            [
                atom(IndexForm::ConstName, &nominal("worker")),
                atom(IndexForm::ConstName, &nominal("worker::entry")),
                atom(IndexForm::ConstName, &callable),
            ],
        );
        let family = nominal("ReadyActivation");
        let region = schema_region(0);
        let signature = compound(
            TypeForm::Generic,
            [atom(Label::Name, &family), region.clone(), worker.clone()],
        );
        assert_eq!(
            declared_application_operands(&signature, &family),
            Ok(Some(vec![region.as_str(), worker.as_str()]))
        );
        assert!(named_application_operands(&signature, &family).is_err());
        assert!(
            declared_application_operands(
                &signature.replace("owner(schema)", "owner(local)"),
                &family
            )
            .is_err()
        );
    }

    #[test]
    fn nested_operands_keep_their_boundaries_and_order() {
        let family = compiler_type_name("Family");
        let generic = |args: &[String]| {
            encoding::compound(
                vocabulary::TypeForm::Generic,
                std::iter::once(encoding::atom(vocabulary::Label::Name, &family))
                    .chain(args.iter().cloned()),
            )
        };
        let byte = compiler_type_identity("u8");
        let word = compiler_type_identity("u32");
        let inside = generic(&[byte.clone(), word.clone()]);
        let outer = generic(&[inside.clone(), word.clone(), byte.clone()]);
        assert_eq!(
            named_application_operands(&outer, &family),
            Ok(Some(vec![inside.as_str(), word.as_str(), byte.as_str()]))
        );
        assert_eq!(
            named_application_operands(&outer, &compiler_type_name("Other")),
            Ok(None)
        );
        assert!(named_application_operands(&outer[..outer.len() - 1], &family).is_err());
    }
}

#[cfg(test)]
mod signature_region_tests {
    use super::*;

    #[test]
    fn word_policy_identity_checks_operand_carriers_and_operation() {
        fn accepts(identity: &str) -> bool {
            let mut reader = framing::Reader::new(identity);
            index::expression(&mut reader, &mut DeclarationIdentitySyntax::default()).is_ok()
                && reader.finish().is_ok()
        }
        let addition = "add(domain(Wrapping),type(i8),type(i8),integer(127),integer(1))";
        assert!(accepts(addition));
        assert!(accepts(&addition.replace("Wrapping", "Trapping")));
        assert!(accepts(&addition.replace("Wrapping", "Saturating")));
        assert!(accepts(
            "shift-left(domain(Wrapping),type(i8),type(u16),integer(1),integer(2))"
        ));
        for invalid in [
            addition.replace("Wrapping", "Exact"),
            addition.replace("Wrapping", "unknown"),
            addition.replacen("type(i8)", "type(u8)", 1),
            addition.replacen("type(i8)", "type(i16)", 1),
            addition.replace("i8", "i08"),
            addition.replacen("type(i8),", "", 1),
            addition.replace("add(", "equal("),
            addition.replace("add(", "bitwise-and("),
        ] {
            assert!(!accepts(&invalid), "{invalid}");
        }
    }

    #[test]
    fn selected_carrier_reopens_only_the_declared_region_nodes() {
        use encoding::{atom, bare, compound};
        use vocabulary::{Label, NameForm, OwnerForm, TypeForm};
        let name = |s| {
            atom(
                Label::Name,
                &compound(
                    NameForm::Nominal,
                    [bare(OwnerForm::Toolchain), atom(Label::Path, s)],
                ),
            )
        };
        let packet = compound(TypeForm::Generic, [name("Packet"), schema_region(2)]);
        let bare_packet = compound(TypeForm::Named, [name("Packet")]);
        let declared = compound(TypeForm::MutableReference, [packet, schema_region(1)]);
        let carrier = compound(TypeForm::MutableReference, [bare_packet.clone()]);
        assert_eq!(
            schema_carrier_region_count(&declared, &carrier, Some(1)),
            Some(2)
        );
        assert_eq!(
            schema_carrier_region_count(&declared, &carrier, Some(2)),
            None
        );
        for changed in [
            declared.replace("ordinal(2)", "ordinal(1)"),
            declared.replace("owner(schema)", "owner(local)"),
            declared.replace("Packet", "Other"),
            declared.replace("ref-mut", "ref"),
        ] {
            assert_eq!(
                schema_carrier_region_count(&changed, &carrier, Some(1)),
                None
            );
        }
        let with_type = compound(
            TypeForm::Generic,
            [name("View"), schema_region(4), bare_packet.clone()],
        );
        let erased = compound(TypeForm::Generic, [name("View"), bare_packet]);
        assert_eq!(
            schema_carrier_region_count(&with_type, &erased, None),
            Some(1)
        );
        assert_eq!(
            schema_carrier_region_count(&with_type, &erased.replace("Packet", "Other"), None),
            None
        );
    }

    #[test]
    fn schema_regions_describe_binders_without_admitting_value_regions() {
        #[derive(Default)]
        struct Schema(Vec<u32>);
        impl TypeIdentityPackageOwnerVisitor for Schema {
            fn enter(&mut self) -> Result {
                Ok(())
            }
            fn leave(&mut self) {}
            fn reserve(&mut self, _: usize) -> Result {
                Ok(())
            }
            fn package_owner(&mut self, _: [u8; 32]) -> Result {
                Ok(())
            }
            fn embedded_name(&mut self, _: &str) -> Result {
                Ok(())
            }
            fn schema_region(&mut self, ordinal: u32) -> Result {
                self.0.push(ordinal);
                Ok(())
            }
        }
        let identity = "ref-mut(ref(compiler-type(atom(i64)),region(owner(schema),ordinal(1))),region(owner(schema),ordinal(0)))";
        assert!(
            malformed_identity_offset(identity).is_some(),
            "ordinary portable identities still refuse signature regions"
        );
        let mut schema = Schema::default();
        visit_type_identity_package_owners(identity, &mut schema).unwrap();
        assert_eq!(schema.0, vec![1, 0]);
        for invalid in [
            identity.replace("ordinal(1)", "ordinal(01)"),
            identity.replace("owner(schema)", "owner(42:1)"),
            identity.replace("ordinal(1)", "ordinal(4294967296)"),
        ] {
            assert!(visit_type_identity_package_owners(&invalid, &mut Schema::default()).is_err());
        }
    }
}
