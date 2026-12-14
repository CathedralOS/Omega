use arena::Handle;
use std::borrow::Borrow;
use std::sync::{
    Arc,
    atomic::{AtomicU32, Ordering},
};

static NEXT_SOURCE_GENERATION: AtomicU32 = AtomicU32::new(1);

#[derive(Clone)]
pub struct RetainedSource {
    generation: u32,
    text: Arc<str>,
}

pub trait SyntaxTextContext {
    fn source_text(&self, source: Handle<RetainedSource>) -> &str;
}

#[derive(Clone, Default)]
pub struct SyntaxTextOwner {
    sources: Vec<RetainedSource>,
}

impl SyntaxTextOwner {
    pub fn retain(&mut self, text: Arc<str>) -> Handle<RetainedSource> {
        let generation = NEXT_SOURCE_GENERATION
            .try_update(Ordering::Relaxed, Ordering::Relaxed, |current| {
                current.checked_add(1)
            })
            .expect("retained syntax source generation exhausted");
        self.sources.push(RetainedSource { generation, text });
        Handle::from_parts(1, generation)
    }

    pub fn retain_from(&mut self, other: &Self) {
        self.merge_sources(other.sources.iter(), RetainedSource::clone);
    }

    pub fn adopt(&mut self, other: Self) {
        if self.sources.is_empty() {
            self.sources = other.sources;
        } else {
            self.merge_sources(other.sources.into_iter(), std::convert::identity);
        }
    }

    // Syntax copies often retain the same file repeatedly. Leave the destination
    // in place until a new generation actually falls between existing entries.
    fn merge_sources<Source: Borrow<RetainedSource>>(
        &mut self,
        incoming: impl ExactSizeIterator<Item = Source>,
        retain: impl Fn(Source) -> RetainedSource,
    ) {
        let mut incoming = incoming.peekable();
        let Some(first) = incoming.peek() else {
            return;
        };
        let first_generation = first.borrow().generation;
        if self
            .sources
            .last()
            .is_none_or(|last| last.generation < first_generation)
        {
            self.sources.extend(incoming.map(retain));
            return;
        }

        let mut position = self
            .sources
            .partition_point(|entry| entry.generation < first_generation);
        while let Some(source) = incoming.peek() {
            let generation = source.borrow().generation;
            while position < self.sources.len() && self.sources[position].generation < generation {
                position += 1;
            }
            if position == self.sources.len() {
                self.sources.extend(incoming.map(retain));
                return;
            }
            if self.sources[position].generation != generation {
                break;
            }
            incoming.next();
            position += 1;
        }
        match incoming.len() {
            0 => return,
            1 => {
                self.sources
                    .insert(position, retain(incoming.next().unwrap()));
                return;
            }
            _ => {}
        }

        let mut existing = std::mem::take(&mut self.sources).into_iter().peekable();
        let mut merged = Vec::with_capacity(existing.len() + incoming.len());
        merged.extend(existing.by_ref().take(position));
        while let (Some(previous), Some(next)) = (existing.peek(), incoming.peek()) {
            match previous.generation.cmp(&next.borrow().generation) {
                std::cmp::Ordering::Less => merged.push(existing.next().unwrap()),
                std::cmp::Ordering::Equal => {
                    merged.push(existing.next().unwrap());
                    incoming.next();
                }
                std::cmp::Ordering::Greater => merged.push(retain(incoming.next().unwrap())),
            }
        }
        merged.extend(existing);
        merged.extend(incoming.map(retain));
        self.sources = merged;
    }
}

impl SyntaxTextContext for SyntaxTextOwner {
    #[inline]
    fn source_text(&self, source: Handle<RetainedSource>) -> &str {
        assert_eq!(
            source.arena_index(),
            1,
            "invalid retained syntax source handle"
        );
        if let Some(last) = self.sources.last()
            && last.generation == source.generation()
        {
            return &last.text;
        }
        let position = self
            .sources
            .binary_search_by_key(&source.generation(), |source| source.generation)
            .expect("retained syntax source does not belong to this forest");
        &self.sources[position].text
    }
}

impl std::fmt::Debug for SyntaxTextOwner {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_struct("SyntaxTextOwner")
            .field("source_count", &self.sources.len())
            .finish()
    }
}
impl std::fmt::Debug for RetainedSource {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_struct("RetainedSource")
            .field("generation", &self.generation)
            .field("bytes", &self.text.len())
            .finish()
    }
}

impl RetainedSource {
    fn read_storage<Context>(
        input: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<(u32, Self), record_storage::RecordError> {
        let original: u32 = record_storage::Record::read(input)?;
        if original == 0 {
            return Err(input.error("retained syntax source has a zero generation"));
        }
        let text: Arc<str> = record_storage::Record::read(input)?;
        let generation = input.define_generation::<Self, _>(original, &text, || {
            NEXT_SOURCE_GENERATION
                .try_update(Ordering::Relaxed, Ordering::Relaxed, |current| {
                    current.checked_add(1)
                })
                .map_err(|_| "retained syntax source generation exhausted")
        })?;
        Ok((original, Self { generation, text }))
    }
}
impl record_storage::Record for RetainedSource {
    fn write(
        &self,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        record_storage::Record::write(&self.generation, output)?;
        record_storage::Record::write(&self.text, output)
    }
    fn read<Context>(
        input: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        Self::read_storage(input).map(|(_, source)| source)
    }
}
impl record_storage::Record for SyntaxTextOwner {
    fn write(
        &self,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        record_storage::Record::write(&self.sources, output)
    }
    fn read<Context>(
        input: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        input.remap_generations::<RetainedSource>();
        let mut sources = input.record(|input| {
            let length = input.sequence::<RetainedSource>()?;
            let mut sources = Vec::with_capacity(length);
            let mut previous = 0;
            for _ in 0..length {
                let (original, source) = RetainedSource::read_storage(input)?;
                if original <= previous {
                    return Err(
                        input.error("retained syntax sources are not in unique generation order")
                    );
                }
                previous = original;
                sources.push(source);
            }
            Ok(sources)
        })?;
        if !sources.is_sorted_by_key(|source| source.generation) {
            sources.sort_unstable_by_key(|source| source.generation);
        }
        Ok(Self { sources })
    }
}

#[cfg(test)]
mod tests;

#[cfg(test)]
mod storage_tests;
