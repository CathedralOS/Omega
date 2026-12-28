//! Executable `.text` and initialized data are placed and replayed the same
//! way: their regions must partition the extent in order, every byte outside a
//! region becomes an explicit gap digest, and each region carries the digest of
//! its own bytes. This module owns that walk and the inventory digests once;
//! each inventory supplies its digest domains, its diagnostic words and the
//! evidence its regions add.

use diagnostics::Diagnostic;

use crate::digest_encoder::DomainDigestEncoder;
use crate::final_image::{
    FNV_OFFSET, byte_report_fingerprint, digest_bytes, digest_bytes_parallel, fingerprint_bytes,
};

pub trait ImageDigest: Copy + Eq {
    fn from_digest(digest: [u8; 32]) -> Self;
    fn as_bytes(&self) -> &[u8; 32];
}

/// A run of extent bytes that no region claims.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PlacedGap<Digest> {
    pub section_offset: usize, // Byte offset from the start of the extent.
    pub address: u64,          // `base_address + section_offset`.
    pub byte_count: usize,     // Always non-zero; empty spans do not produce gap rows.
    pub byte_digest: Digest,   // Strong domain-separated digest over the gap's bytes.
    pub byte_report_fingerprint: u64, // Compact 64-bit FNV-1a reporting fingerprint.
}

/// A region row before or after placement.
pub(crate) trait Region {
    fn section_offset(&self) -> usize;
    fn byte_count(&self) -> usize;
    fn symbol(&self) -> &str;
}

impl<T: Region> Region for &T {
    fn section_offset(&self) -> usize {
        (*self).section_offset()
    }
    fn byte_count(&self) -> usize {
        (*self).byte_count()
    }
    fn symbol(&self) -> &str {
        (*self).symbol()
    }
}

/// A placed region row and the evidence its inventory digests.
pub(crate) trait PlacedRegion: Region {
    type Digest: ImageDigest;
    fn address(&self) -> u64;
    fn byte_digest(&self) -> Self::Digest;
    fn byte_report_fingerprint(&self) -> u64;
    fn origin_tag(&self) -> u8;
    /// Evidence this kind adds after each region's common inventory fields.
    fn digest_more(&self, _digest: &mut DomainDigestEncoder) {}
    fn fingerprint_more(&self, _hash: &mut u64) {}
}

/// What distinguishes one kind of placed extent.
pub(crate) struct ExtentKind {
    /// `executable` or `initialized-data`, as replay diagnostics name it.
    pub(crate) name: &'static str,
    /// `text` or `data`, the final bytes replay checks against.
    pub(crate) noun: &'static str,
    /// Qualifies the whole-extent digest and fingerprint in replay diagnostics.
    pub(crate) whole: &'static str,
    /// How placement words a region that runs past the extent of this length.
    pub(crate) exceeds_prefix: &'static str,
    pub(crate) exceeds_suffix: &'static str,
    /// The earlier region placement names when two regions overlap.
    pub(crate) preceding: &'static str,
    pub(crate) extent_domain: &'static [u8],
    pub(crate) region_domain: &'static [u8],
    pub(crate) gap_domain: &'static [u8],
    pub(crate) inventory_domain: &'static [u8],
}

impl ExtentKind {
    pub(crate) fn extent_digest<D: ImageDigest>(&self, bytes: &[u8]) -> D {
        D::from_digest(digest_bytes(self.extent_domain, bytes))
    }

    pub(crate) fn extent_digest_parallel<D: ImageDigest>(&self, bytes: &[u8]) -> D {
        D::from_digest(digest_bytes_parallel(self.extent_domain, bytes))
    }

    fn gap_address(&self, base_address: u64, section_offset: usize) -> Result<u64, Diagnostic> {
        base_address
            .checked_add(section_offset as u64)
            .ok_or_else(|| {
                crate::layout_error(format!("final {} gap address overflows", self.name))
            })
    }

    fn build_gap<D: ImageDigest>(
        gap_domain: &[u8],
        bytes: &[u8],
        section_offset: usize,
        address: u64,
        byte_count: usize,
    ) -> PlacedGap<D> {
        let gap_bytes = &bytes[section_offset..section_offset + byte_count];
        PlacedGap {
            section_offset,
            address,
            byte_count,
            byte_digest: D::from_digest(digest_bytes(gap_domain, gap_bytes)),
            byte_report_fingerprint: byte_report_fingerprint(gap_bytes),
        }
    }

    fn gap<D: ImageDigest>(
        &self,
        base_address: u64,
        bytes: &[u8],
        section_offset: usize,
        byte_count: usize,
    ) -> Result<PlacedGap<D>, Diagnostic> {
        let address = self.gap_address(base_address, section_offset)?;
        Ok(Self::build_gap(
            self.gap_domain,
            bytes,
            section_offset,
            address,
            byte_count,
        ))
    }

    fn validate_region_span<R: Region>(
        &self,
        extent_name: &str,
        bytes_len: usize,
        base_address: u64,
        cursor: usize,
        row: &R,
    ) -> Result<(usize, usize, u64), Diagnostic> {
        let region_error = |claim: &str| {
            crate::layout_error(format!(
                "final {extent_name} region `{}` {claim}",
                row.symbol()
            ))
        };
        if row.byte_count() == 0 {
            return Err(region_error("has zero width"));
        }
        let start = row.section_offset();
        let end = start
            .checked_add(row.byte_count())
            .ok_or_else(|| region_error("range overflows"))?;
        if end > bytes_len {
            return Err(region_error(&format!(
                "[{start}..{end}) {}{}{}",
                self.exceeds_prefix, bytes_len, self.exceeds_suffix,
            )));
        }
        if start < cursor {
            return Err(region_error(&format!("overlaps {}", self.preceding)));
        }
        let address = base_address.checked_add(start as u64).ok_or_else(|| {
            crate::layout_error(format!("final {extent_name} region address overflows"))
        })?;
        Ok((start, end, address))
    }

    fn gap_matches<D: ImageDigest>(
        &self,
        base_address: u64,
        bytes: &[u8],
        section_offset: usize,
        byte_count: usize,
        actual: Option<&PlacedGap<D>>,
    ) -> Result<bool, Diagnostic> {
        let address = self.gap_address(base_address, section_offset)?;
        let Some(actual) = actual else {
            return Ok(false);
        };
        if actual.section_offset != section_offset
            || actual.address != address
            || actual.byte_count != byte_count
        {
            return Ok(false);
        }
        let gap_bytes = &bytes[section_offset..section_offset + byte_count];
        if actual.byte_report_fingerprint != byte_report_fingerprint(gap_bytes) {
            return Ok(false);
        }
        Ok(*actual.byte_digest.as_bytes() == digest_bytes(self.gap_domain, gap_bytes))
    }

    /// Place `regions`, sorted by offset, over `bytes` at `base_address`.
    /// `extent_name` names the extent in placement diagnostics. Each placed
    /// region is built by `place` from its row, address and byte evidence.
    pub(crate) fn place<R: Region, P, D: ImageDigest, G: ImageDigest>(
        &self,
        extent_name: &str,
        bytes: &[u8],
        base_address: u64,
        regions: impl IntoIterator<Item = R, IntoIter: ExactSizeIterator>,
        place: impl Fn(R, u64, D, u64) -> P,
    ) -> Result<(Vec<P>, Vec<PlacedGap<G>>), Diagnostic> {
        let regions = regions.into_iter();
        let mut placed = Vec::with_capacity(regions.len());
        let mut gaps = Vec::new();
        let mut cursor = 0usize;
        for row in regions {
            let (start, end, address) =
                self.validate_region_span(extent_name, bytes.len(), base_address, cursor, &row)?;
            if start > cursor {
                gaps.push(self.gap(base_address, bytes, cursor, start - cursor)?);
            }
            cursor = end;
            let region_bytes = &bytes[start..end];
            let digest = D::from_digest(digest_bytes(self.region_domain, region_bytes));
            let fingerprint = byte_report_fingerprint(region_bytes);
            placed.push(place(row, address, digest, fingerprint));
        }
        if cursor < bytes.len() {
            gaps.push(self.gap(base_address, bytes, cursor, bytes.len() - cursor)?);
        }
        Ok((placed, gaps))
    }

    /// Parallel variant of [`Self::place`]: validates bounds, ordering, and gap
    /// partitions sequentially (preserving exact first-error diagnostics), then
    /// computes per-region and per-gap BLAKE3 digests and FNV-1a fingerprints
    /// across the worker budget pool.
    pub(crate) fn place_parallel<R, P, D, G>(
        &self,
        extent_name: &str,
        bytes: &[u8],
        base_address: u64,
        regions: impl IntoIterator<Item = R, IntoIter: ExactSizeIterator>,
        place: impl Fn(R, u64, D, u64) -> P + Sync,
    ) -> Result<(Vec<P>, Vec<PlacedGap<G>>), Diagnostic>
    where
        R: Region + Send,
        P: Send,
        D: ImageDigest + Send,
        G: ImageDigest + Send,
    {
        use worker_budget::prelude::*;

        let region_iter = regions.into_iter();
        if region_iter.len() < 64 || worker_budget::current_workers() <= 1 {
            return self.place(extent_name, bytes, base_address, region_iter, place);
        }

        let mut planned_regions = Vec::with_capacity(region_iter.len());
        let mut planned_gaps: Vec<(usize, u64, usize)> = Vec::new();
        let mut cursor = 0usize;
        for row in region_iter {
            let (start, end, address) =
                self.validate_region_span(extent_name, bytes.len(), base_address, cursor, &row)?;
            if start > cursor {
                let gap_address = self.gap_address(base_address, cursor)?;
                planned_gaps.push((cursor, gap_address, start - cursor));
            }
            cursor = end;
            planned_regions.push((row, address, start, end));
        }
        if cursor < bytes.len() {
            let gap_address = self.gap_address(base_address, cursor)?;
            planned_gaps.push((cursor, gap_address, bytes.len() - cursor));
        }

        let region_domain = self.region_domain;
        let gap_domain = self.gap_domain;
        let placed: Vec<P> = planned_regions
            .into_par_iter()
            .map(|(row, address, start, end)| {
                let region_bytes = &bytes[start..end];
                let digest = D::from_digest(digest_bytes(region_domain, region_bytes));
                let fingerprint = byte_report_fingerprint(region_bytes);
                place(row, address, digest, fingerprint)
            })
            .collect();
        let gaps: Vec<PlacedGap<G>> = if planned_gaps.len() >= 64 {
            planned_gaps
                .into_par_iter()
                .map(|(section_offset, address, byte_count)| {
                    Self::build_gap(gap_domain, bytes, section_offset, address, byte_count)
                })
                .collect()
        } else {
            planned_gaps
                .into_iter()
                .map(|(section_offset, address, byte_count)| {
                    Self::build_gap(gap_domain, bytes, section_offset, address, byte_count)
                })
                .collect()
        };
        Ok((placed, gaps))
    }

    /// Replay a retained inventory against the final `bytes`: the whole-extent
    /// evidence, every region row, the gap partition, and the inventory's
    /// digest and fingerprint over all of them.
    pub(crate) fn replay<R: PlacedRegion, E: ImageDigest, G: ImageDigest, I: ImageDigest>(
        &self,
        base_address: u64,
        byte_count: usize,
        extent_digest: E,
        extent_fingerprint: u64,
        regions: &[R],
        gaps: &[PlacedGap<G>],
        inventory_digest: I,
        inventory_fingerprint: u64,
        bytes: &[u8],
    ) -> Result<(), Diagnostic> {
        let (name, noun, whole) = (self.name, self.noun, self.whole);
        if byte_count != bytes.len() {
            return Err(crate::layout_error(format!(
                "final {name} inventory records {byte_count} {noun} byte(s), but final {noun} contains {}",
                bytes.len()
            )));
        }
        if extent_digest != self.extent_digest(bytes) {
            return Err(crate::layout_error(format!(
                "final {name} inventory {whole}digest does not match final {noun}"
            )));
        }
        if extent_fingerprint != byte_report_fingerprint(bytes) {
            return Err(crate::layout_error(format!(
                "final {name} inventory {whole}fingerprint does not match final {noun}"
            )));
        }

        // Defer returning a gap-partition mismatch until every region row has
        // been checked so a corrupt region surfaces its own diagnostic first.
        let mut gap_index = 0usize;
        let mut gaps_ok = true;
        let mut cursor = 0usize;
        for row in regions {
            let region_error = |claim: &str| {
                crate::layout_error(format!("placed {name} region `{}` {claim}", row.symbol()))
            };
            if row.byte_count() == 0 {
                return Err(region_error("has zero width"));
            }
            let start = row.section_offset();
            let end = start
                .checked_add(row.byte_count())
                .filter(|end| *end <= bytes.len())
                .ok_or_else(|| region_error(&format!("exceeds final {noun}")))?;
            if start < cursor {
                return Err(region_error(
                    "is out of order or overlaps a preceding region",
                ));
            }
            if start > cursor {
                let matched = self.gap_matches(
                    base_address,
                    bytes,
                    cursor,
                    start - cursor,
                    gaps_ok.then(|| gaps.get(gap_index)).flatten(),
                )?;
                gaps_ok &= matched;
                gap_index += 1;
            }
            let expected_address = base_address.checked_add(start as u64).ok_or_else(|| {
                crate::layout_error(format!("placed {name} region address overflows"))
            })?;
            if row.address() != expected_address {
                return Err(region_error(&format!(
                    "address does not match its final {noun} offset"
                )));
            }
            let region_bytes = &bytes[start..end];
            if *row.byte_digest().as_bytes() != digest_bytes(self.region_domain, region_bytes) {
                return Err(region_error(&format!(
                    "byte digest does not match final {noun}"
                )));
            }
            if row.byte_report_fingerprint() != byte_report_fingerprint(region_bytes) {
                return Err(region_error(&format!(
                    "byte fingerprint does not match final {noun}"
                )));
            }
            cursor = end;
        }
        if cursor < bytes.len() {
            let matched = self.gap_matches(
                base_address,
                bytes,
                cursor,
                bytes.len() - cursor,
                gaps_ok.then(|| gaps.get(gap_index)).flatten(),
            )?;
            gaps_ok &= matched;
            gap_index += 1;
        }
        if !gaps_ok || gap_index != gaps.len() {
            return Err(crate::layout_error(format!(
                "final {name} inventory gap partition does not match final {noun} regions"
            )));
        }

        let fingerprint = inventory_report_fingerprint(
            base_address,
            byte_count,
            extent_fingerprint,
            regions,
            gaps,
        );
        if inventory_fingerprint != fingerprint {
            return Err(crate::layout_error(format!(
                "final {name} inventory fingerprint does not match its retained rows"
            )));
        }
        let digest: I =
            self.inventory_digest(base_address, byte_count, extent_digest, regions, gaps);
        if inventory_digest != digest {
            return Err(crate::layout_error(format!(
                "final {name} inventory digest does not match its retained rows"
            )));
        }
        Ok(())
    }

    pub(crate) fn inventory_digest<
        R: PlacedRegion,
        E: ImageDigest,
        G: ImageDigest,
        I: ImageDigest,
    >(
        &self,
        base_address: u64,
        byte_count: usize,
        extent_digest: E,
        regions: &[R],
        gaps: &[PlacedGap<G>],
    ) -> I {
        let mut digest = DomainDigestEncoder::new(self.inventory_domain);
        digest.u64(base_address);
        digest.len(byte_count);
        digest.raw(extent_digest.as_bytes());
        digest.len(regions.len());
        for region in regions {
            digest.byte(region.origin_tag());
            digest.len(region.section_offset());
            digest.u64(region.address());
            digest.len(region.byte_count());
            digest.raw(region.byte_digest().as_bytes());
            digest.string(region.symbol());
            region.digest_more(&mut digest);
        }
        digest.len(gaps.len());
        for gap in gaps {
            digest.len(gap.section_offset);
            digest.u64(gap.address);
            digest.len(gap.byte_count);
            digest.raw(gap.byte_digest.as_bytes());
        }
        I::from_digest(digest.finish())
    }
}

pub(crate) fn inventory_report_fingerprint<R: PlacedRegion, G>(
    base_address: u64,
    byte_count: usize,
    extent_fingerprint: u64,
    regions: &[R],
    gaps: &[PlacedGap<G>],
) -> u64 {
    let mut hash = FNV_OFFSET;
    fingerprint_bytes(&mut hash, &base_address.to_le_bytes());
    fingerprint_bytes(&mut hash, &(byte_count as u64).to_le_bytes());
    fingerprint_bytes(&mut hash, &extent_fingerprint.to_le_bytes());
    for region in regions {
        fingerprint_bytes(&mut hash, &[region.origin_tag()]);
        fingerprint_bytes(&mut hash, &(region.section_offset() as u64).to_le_bytes());
        fingerprint_bytes(&mut hash, &region.address().to_le_bytes());
        fingerprint_bytes(&mut hash, &(region.byte_count() as u64).to_le_bytes());
        fingerprint_bytes(&mut hash, &region.byte_report_fingerprint().to_le_bytes());
        fingerprint_bytes(&mut hash, region.symbol().as_bytes());
        fingerprint_bytes(&mut hash, &[0]);
        region.fingerprint_more(&mut hash);
    }
    for gap in gaps {
        fingerprint_bytes(&mut hash, &(gap.section_offset as u64).to_le_bytes());
        fingerprint_bytes(&mut hash, &gap.address.to_le_bytes());
        fingerprint_bytes(&mut hash, &(gap.byte_count as u64).to_le_bytes());
        fingerprint_bytes(&mut hash, &gap.byte_report_fingerprint.to_le_bytes());
    }
    hash
}
