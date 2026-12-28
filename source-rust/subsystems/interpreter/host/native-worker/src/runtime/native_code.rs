// Fixed-frame native shared-library loader (`LoadedFrame`) and aligned value
// storage (`NativeValue`) for `runtime`.

use std::{
    alloc::{Layout, alloc_zeroed, dealloc},
    ffi::CString,
    io,
    mem::ManuallyDrop,
    path::Path,
    ptr::NonNull,
};

use runtime_abi::NativeForeignFrame;
type FrameEntry = unsafe extern "C" fn(*mut NativeForeignFrame);

// Allocate at least 1 byte because `alloc_zeroed` has UB on zero-sized layouts;
// `NativeValue::extent` still records 0 so `bytes()` returns an empty slice.
fn validate_native_value_layout(extent: usize, alignment: usize) -> io::Result<Layout> {
    Layout::from_size_align(extent.max(1), alignment).map_err(|_| {
        io::Error::new(
            io::ErrorKind::InvalidInput,
            "invalid native value allocation geometry",
        )
    })
}

pub(crate) struct NativeValue {
    address: NonNull<u8>, // Heap allocation sized by `layout` (`extent.max(1)` bytes).
    layout: Layout,       // Allocation layout passed back to `dealloc` on drop.
    extent: usize,        // Logical byte extent exposed to the foreign adapter (may be 0).
}
impl NativeValue {
    pub(crate) fn zeroed(extent: usize, alignment: usize) -> io::Result<Self> {
        let layout = validate_native_value_layout(extent, alignment)?;
        let address = NonNull::new(unsafe { alloc_zeroed(layout) })
            .ok_or_else(|| io::Error::other("native value allocation exhausted"))?;
        Ok(Self {
            address,
            layout,
            extent,
        })
    }
    pub(crate) fn initialize(&mut self, bytes: &[u8]) -> io::Result<()> {
        if bytes.len() != self.extent {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "native argument differs from complete value extent",
            ));
        }
        unsafe {
            std::ptr::copy_nonoverlapping(bytes.as_ptr(), self.address.as_ptr(), bytes.len());
        }
        Ok(())
    }
    pub(crate) fn pointer(&self) -> *mut u8 {
        self.address.as_ptr()
    }
    pub(crate) fn bytes(&self) -> Vec<u8> {
        unsafe { std::slice::from_raw_parts(self.address.as_ptr(), self.extent).to_vec() }
    }
}
impl Drop for NativeValue {
    fn drop(&mut self) {
        unsafe {
            dealloc(self.address.as_ptr(), self.layout);
        }
    }
}

pub(crate) struct LoadedFrame {
    entry: FrameEntry, // Fixed two-pointer `NativeForeignFrame` entry; never cast to arbitrary C signatures.
    _library: ManuallyDrop<Library>, // @Leak: retained until worker exit so atexit/TLS callbacks never jump into unloaded code.
}
impl LoadedFrame {
    // SAFETY: the isolated worker has authenticated its producing parent, and
    // that parent admitted these exact bytes and this fixed-frame export.
    pub(crate) unsafe fn load(path: &Path, export: &str) -> io::Result<Self> {
        let export = CString::new(export).map_err(|_| {
            io::Error::new(
                io::ErrorKind::InvalidInput,
                "native frame export contains NUL",
            )
        })?;
        let library = ManuallyDrop::new(Library::open(path)?);
        let address = library.symbol(&export)?;
        let entry = unsafe { std::mem::transmute::<*mut std::ffi::c_void, FrameEntry>(address) };
        Ok(Self {
            entry,
            _library: library,
        })
    }
    // SAFETY: each argument names an aligned complete value of this product's
    // admitted extent; `result` names its complete aligned output storage. Any
    // native loans name live mapped homes for their full admitted lifetime.
    pub(crate) unsafe fn call(&self, arguments: &[*const u8], result: *mut u8) {
        let mut frame = NativeForeignFrame {
            arguments: arguments.as_ptr(),
            result,
        };
        unsafe {
            (self.entry)(&mut frame);
        }
    }
}

struct Library(NonNull<std::ffi::c_void>);
#[cfg(unix)]
impl Library {
    fn open(path: &Path) -> io::Result<Self> {
        use std::os::unix::ffi::OsStrExt;
        let path = CString::new(path.as_os_str().as_bytes()).map_err(|_| {
            io::Error::new(
                io::ErrorKind::InvalidInput,
                "native image path contains NUL",
            )
        })?;
        NonNull::new(unsafe { libc::dlopen(path.as_ptr(), libc::RTLD_NOW | libc::RTLD_LOCAL) })
            .map(Self)
            .ok_or_else(loader_error)
    }
    fn symbol(&self, symbol: &CString) -> io::Result<*mut std::ffi::c_void> {
        NonNull::new(unsafe { libc::dlsym(self.0.as_ptr(), symbol.as_ptr()) })
            .map(NonNull::as_ptr)
            .ok_or_else(loader_error)
    }
}
#[cfg(unix)]
fn loader_error() -> io::Error {
    let error = unsafe { libc::dlerror() };
    let text = if error.is_null() {
        "native loader returned no address".to_owned()
    } else {
        unsafe { std::ffi::CStr::from_ptr(error) }
            .to_string_lossy()
            .into_owned()
    };
    io::Error::other(text)
}
#[cfg(unix)]
impl Drop for Library {
    fn drop(&mut self) {
        unsafe {
            libc::dlclose(self.0.as_ptr());
        }
    }
}

#[cfg(any(windows, test))]
fn encode_wide_nul_terminated(units: impl IntoIterator<Item = u16>) -> io::Result<Vec<u16>> {
    let mut encoded = Vec::new();
    for unit in units {
        if unit == 0 {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "native image path contains NUL",
            ));
        }
        encoded.push(unit);
    }
    encoded.push(0);
    Ok(encoded)
}

#[cfg(windows)]
impl Library {
    fn open(path: &Path) -> io::Result<Self> {
        use std::os::windows::ffi::OsStrExt;
        let path = encode_wide_nul_terminated(path.as_os_str().encode_wide())?;
        let raw = unsafe {
            windows_sys::Win32::System::LibraryLoader::LoadLibraryExW(
                path.as_ptr(),
                std::ptr::null_mut(),
                windows_sys::Win32::System::LibraryLoader::LOAD_WITH_ALTERED_SEARCH_PATH,
            )
        };
        NonNull::new(raw)
            .map(Self)
            .ok_or_else(io::Error::last_os_error)
    }
    fn symbol(&self, symbol: &CString) -> io::Result<*mut std::ffi::c_void> {
        unsafe {
            windows_sys::Win32::System::LibraryLoader::GetProcAddress(
                self.0.as_ptr(),
                symbol.as_ptr().cast(),
            )
        }
        .map(|address| address as *mut std::ffi::c_void)
        .ok_or_else(io::Error::last_os_error)
    }
}
#[cfg(windows)]
impl Drop for Library {
    fn drop(&mut self) {
        unsafe {
            windows_sys::Win32::Foundation::FreeLibrary(self.0.as_ptr());
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn native_value_layout_and_round_trip_validation() {
        assert!(validate_native_value_layout(8, 0).is_err());
        assert!(validate_native_value_layout(8, 3).is_err());
        assert_eq!(validate_native_value_layout(0, 8).unwrap().size(), 1);

        let mut value = NativeValue::zeroed(4, 4).unwrap();
        assert_eq!(value.bytes(), vec![0, 0, 0, 0]);
        assert!(value.initialize(&[1, 2, 3]).is_err());
        value.initialize(&[10, 20, 30, 40]).unwrap();
        assert_eq!(value.bytes(), vec![10, 20, 30, 40]);

        let zero_extent = NativeValue::zeroed(0, 1).unwrap();
        assert!(zero_extent.bytes().is_empty());
    }

    #[test]
    fn wide_image_path_encoding_rejects_interior_nul() {
        assert_eq!(
            encode_wide_nul_terminated("adapter.dll".encode_utf16()).unwrap(),
            "adapter.dll\0".encode_utf16().collect::<Vec<_>>()
        );
        let error = encode_wide_nul_terminated("safe.dll\0ignored".encode_utf16()).unwrap_err();
        assert_eq!(error.kind(), io::ErrorKind::InvalidInput);
    }
}
