// Shared test helpers for constructing minimal `FinalImage` fixtures in `image-macho`.

use arena::Handle;
use image::{FinalImage, FinalImageMemory, FinalImageRelocation};

pub(crate) fn image(target: target::NativeTarget, memory: FinalImageMemory) -> FinalImage {
    FinalImage::with_capacity(target, memory, Handle::invalid(), 0, 0, 0)
}

pub(crate) fn relocation_mut(
    image: &mut FinalImage,
    handle: Handle<FinalImageRelocation>,
) -> &mut FinalImageRelocation {
    image.relocation_table.relocations.get_mut(handle)
}
