// Cursor-based lexer and framing reader for canonical `tag(arg,...)` identities, escaped atoms, and byte atoms.

use super::vocabulary::{Spelled, Vocabulary, is_vocabulary_spelling};
use super::{Error, Result, TypeIdentityPackageOwnerVisitor, scoped};
use std::borrow::Cow;

pub(super) struct Reader<'a> {
    text: &'a str,                     // Full canonical identity slice being walked.
    position: usize,                   // Current byte offset in `text`; always on a UTF-8 boundary.
    pub(super) callable_regions: bool, // True inside `callable(...)` or callable-coordinate wrappers where region forms are permitted.
    pub(super) erased_schema: Option<Box<super::ErasedSchema>>, // Populated when erasing schema regions to compare against a carrier.
    projected_owners: Option<Vec<(usize, usize, Box<str>)>>, // Recorded `(start, end, replacement)` edits when stripping toolchain source digests.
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

    pub(super) fn replace_owner(&mut self, start: usize, replacement: impl Into<Box<str>>) {
        if let Some(edits) = &mut self.projected_owners {
            edits.push((start, self.position, replacement.into()));
        }
    }

    pub(super) fn projected(self) -> Option<String> {
        let edits = self.projected_owners.filter(|edits| !edits.is_empty())?;
        let mut projected_len = self.text.len();
        for (start, end, replacement) in &edits {
            projected_len = projected_len - (end - start) + replacement.len();
        }
        let mut projected = String::with_capacity(projected_len);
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

    pub(super) fn opaque<V: TypeIdentityPackageOwnerVisitor + ?Sized>(
        &mut self,
        tag: impl Spelled,
        visitor: &mut V,
    ) -> Result {
        scoped(visitor, |_| {
            self.expect_tag(tag)
                .and_then(|()| self.raw_value())
                .map(|_| ())
        })
    }

    pub(super) fn leaf_opaque<V: TypeIdentityPackageOwnerVisitor + ?Sized>(
        &mut self,
        visitor: &mut V,
    ) -> Result {
        scoped(visitor, |_| self.raw_value().map(|_| ()))
    }

    pub(super) fn atom<V: TypeIdentityPackageOwnerVisitor + ?Sized>(
        &mut self,
        tag: impl Spelled,
        visitor: &mut V,
    ) -> Result<Cow<'a, str>> {
        scoped(visitor, |visitor| {
            self.expect_tag(tag)
                .and_then(|()| self.unescaped_value(visitor))
        })
    }

    pub(super) fn leaf_atom<V: TypeIdentityPackageOwnerVisitor + ?Sized>(
        &mut self,
        visitor: &mut V,
    ) -> Result<Cow<'a, str>> {
        scoped(visitor, |visitor| self.unescaped_value(visitor))
    }

    fn unescaped_value<V: TypeIdentityPackageOwnerVisitor + ?Sized>(
        &mut self,
        visitor: &mut V,
    ) -> Result<Cow<'a, str>> {
        let (raw, decoded) = self.raw_value()?;
        // Borrow directly when no escape sequences appeared, skipping both allocation and visitor byte reservation.
        if raw.len() == decoded {
            return Ok(Cow::Borrowed(raw));
        }
        visitor.reserve(decoded)?;
        let mut output = String::new();
        output
            .try_reserve_exact(decoded)
            .map_err(|_| Error::AllocationFailed)?;
        let bytes = raw.as_bytes();
        let mut index = 0usize;
        let mut chunk_start = 0usize;
        while index < bytes.len() {
            if bytes[index] == b'\\' {
                if chunk_start < index {
                    output.push_str(&raw[chunk_start..index]);
                }
                output.push(bytes[index + 1] as char);
                index += 2;
                chunk_start = index;
            } else {
                index += 1;
            }
        }
        if chunk_start < bytes.len() {
            output.push_str(&raw[chunk_start..]);
        }
        Ok(Cow::Owned(output))
    }

    pub(super) fn leaf_byte_atom<V: TypeIdentityPackageOwnerVisitor + ?Sized>(
        &mut self,
        visitor: &mut V,
    ) -> Result<&'a str> {
        scoped(visitor, |_| self.hexadecimal_value())
    }

    fn hexadecimal_value(&mut self) -> Result<&'a str> {
        let (raw, _) = self.raw_value()?;
        let (length, hexadecimal) = raw.split_once(':').ok_or(Error::MalformedIdentity)?;
        // Reject leading zeros on multi-digit lengths so every byte atom has one canonical decimal prefix.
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
