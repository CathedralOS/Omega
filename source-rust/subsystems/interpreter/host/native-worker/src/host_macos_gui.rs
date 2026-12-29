// Use the same framework and export declarations for Mach-O admission
// and the runtime loader. The loader requires a trailing NUL and Mach-O
// uses a leading underscore on each C symbol.
macro_rules! framework_exports {
    ($( $framework:ident: $path:literal { $( $operation:ident => $symbol:literal, )+ } )+) => {
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        pub enum MacosGuiSymbol { $($( $operation, )+)+ }

        impl MacosGuiSymbol {
            pub fn resolve(install_name: &[u8], symbol: &[u8]) -> Option<Self> {
                $(
                    if install_name == $path.as_bytes() {
                        $(if symbol == concat!("_", $symbol).as_bytes() { return Some(Self::$operation); })+
                    }
                )+
                None
            }

            #[cfg(target_os = "macos")]
            fn loader_name(self) -> &'static [u8] {
                match self { $($(Self::$operation => concat!($symbol, "\0").as_bytes(),)+)+ }
            }
        }
        $(#[cfg(target_os = "macos")]
        const $framework: &[u8] = concat!($path, "\0").as_bytes();)+
    };
}

framework_exports! {
APPKIT: "/System/Library/Frameworks/AppKit.framework/AppKit" {
    NsApplicationLoad => "NSApplicationLoad",
}
OBJC: "/usr/lib/libobjc.A.dylib" {
    ObjcGetClass => "objc_getClass",
    SelRegisterName => "sel_registerName",
    ObjcMsgSend => "objc_msgSend",
    ObjcAutoreleasePoolPush => "objc_autoreleasePoolPush",
    ObjcAutoreleasePoolPop => "objc_autoreleasePoolPop",
}
CORE_GRAPHICS: "/System/Library/Frameworks/CoreGraphics.framework/CoreGraphics" {
    CgColorSpaceCreateDeviceRgb => "CGColorSpaceCreateDeviceRGB",
    CgColorSpaceRelease => "CGColorSpaceRelease",
    CgEventSourceKeyState => "CGEventSourceKeyState",
    CgDataProviderCreateWithCfData => "CGDataProviderCreateWithCFData",
    CgDataProviderRelease => "CGDataProviderRelease",
    CgImageRelease => "CGImageRelease",
    CgImageCreate => "CGImageCreate",
}
CORE_FOUNDATION: "/System/Library/Frameworks/CoreFoundation.framework/CoreFoundation" {
    CfDataCreate => "CFDataCreate",
    CfRelease => "CFRelease",
}
}
// Validated macOS AppKit, Objective-C, CoreGraphics, and CoreFoundation host
// wrappers for `terminal-runtime`'s modeled macOS GUI import adapter.

#[cfg(any(target_os = "macos", test))]
fn validate_c_string_buffer(bytes: &[u8], context: &'static str) -> Result<(), &'static str> {
    if bytes.is_empty() || !bytes.contains(&0) {
        return Err(context);
    }
    Ok(())
}

#[cfg(any(target_os = "macos", test))]
fn validate_cf_data_create_inputs(
    allocator: u64,
    byte_length: usize,
) -> Result<isize, &'static str> {
    if allocator != 0 {
        return Err("CFDataCreate requires the default null allocator");
    }
    isize::try_from(byte_length).map_err(|_| "CFDataCreate byte length exceeds CFIndex")
}

#[cfg(any(target_os = "macos", test))]
fn validate_cg_image_create_decode(decode: u64) -> Result<(), &'static str> {
    if decode != 0 {
        return Err("CGImageCreate does not admit a non-null raw decode pointer");
    }
    Ok(())
}

#[cfg(any(target_os = "macos", test))]
fn unpack_cocoa_rect(bytes: &[u8; crate::host_storage::COCOA_RECT]) -> [f64; 4] {
    let mut coordinates = [0.0f64; 4];
    for (slot, chunk) in coordinates.iter_mut().zip(bytes.as_chunks::<8>().0) {
        *slot = f64::from_le_bytes(*chunk);
    }
    coordinates
}

#[cfg(target_os = "macos")]
pub mod macos_gui {
    use core::ffi::{c_char, c_void};
    use std::sync::OnceLock;

    use super::{
        unpack_cocoa_rect, validate_c_string_buffer, validate_cf_data_create_inputs,
        validate_cg_image_create_decode,
    };

    #[repr(C)]
    #[derive(Clone, Copy)]
    struct CGRect {
        origin_x: f64,
        origin_y: f64,
        width: f64,
        height: f64,
    }

    #[repr(C)]
    #[derive(Clone, Copy)]
    struct CGSize {
        width: f64,
        height: f64,
    }

    struct ResolvedSymbols {
        ns_application_load: unsafe extern "C" fn() -> u8,
        objc_get_class: unsafe extern "C" fn(*const c_char) -> usize,
        sel_register_name: unsafe extern "C" fn(*const c_char) -> usize,
        objc_msg_send: *mut c_void,
        objc_autorelease_pool_push: unsafe extern "C" fn() -> usize,
        objc_autorelease_pool_pop: unsafe extern "C" fn(usize),
        cg_color_space_create_device_rgb: unsafe extern "C" fn() -> usize,
        cg_color_space_release: unsafe extern "C" fn(usize),
        cg_event_source_key_state: unsafe extern "C" fn(i32, u16) -> u8,
        cg_data_provider_create_with_cf_data: unsafe extern "C" fn(usize) -> usize,
        cg_data_provider_release: unsafe extern "C" fn(usize),
        cg_image_release: unsafe extern "C" fn(usize),
        cg_image_create: unsafe extern "C" fn(
            usize,
            usize,
            usize,
            usize,
            usize,
            usize,
            u32,
            usize,
            *const f64,
            bool,
            u32,
        ) -> usize,
        cf_data_create: unsafe extern "C" fn(*const c_void, *const u8, isize) -> usize,
        cf_release: unsafe extern "C" fn(usize),
    }

    // SAFETY: resolved function pointers from loaded system frameworks remain
    // resident for the process lifetime and are safe to share across threads.
    unsafe impl Send for ResolvedSymbols {}
    unsafe impl Sync for ResolvedSymbols {}

    fn open_framework(
        path_with_nul: &[u8],
        error: &'static str,
    ) -> Result<*mut c_void, &'static str> {
        let handle = unsafe {
            libc::dlopen(
                path_with_nul.as_ptr().cast::<c_char>(),
                libc::RTLD_LAZY | libc::RTLD_LOCAL,
            )
        };
        if handle.is_null() {
            return Err(error);
        }
        Ok(handle)
    }

    fn resolve_symbol(
        handle: *mut c_void,
        symbol_with_nul: &[u8],
        error: &'static str,
    ) -> Result<*mut c_void, &'static str> {
        let address = unsafe { libc::dlsym(handle, symbol_with_nul.as_ptr().cast::<c_char>()) };
        if address.is_null() {
            return Err(error);
        }
        Ok(address)
    }

    // Open system frameworks lazily via `dlopen` on the first GUI call so
    // non-GUI CLI invocations neither link AppKit nor pay framework init cost.
    fn symbols() -> Result<&'static ResolvedSymbols, &'static str> {
        static SYMBOLS: OnceLock<Result<ResolvedSymbols, &'static str>> = OnceLock::new();
        SYMBOLS
            .get_or_init(|| {
                let appkit = open_framework(
                    super::APPKIT,
                    "failed to load macOS AppKit framework",
                )?;
                let objc = open_framework(
                    super::OBJC,
                    "failed to load macOS libobjc.A.dylib",
                )?;
                let core_graphics = open_framework(
                    super::CORE_GRAPHICS,
                    "failed to load macOS CoreGraphics framework",
                )?;
                let core_foundation = open_framework(
                    super::CORE_FOUNDATION,
                    "failed to load macOS CoreFoundation framework",
                )?;

                let ns_application_load = resolve_symbol(
                    appkit,
                    super::MacosGuiSymbol::NsApplicationLoad.loader_name(),
                    "missing AppKit NSApplicationLoad symbol",
                )?;
                let objc_get_class = resolve_symbol(
                    objc,
                    super::MacosGuiSymbol::ObjcGetClass.loader_name(),
                    "missing libobjc objc_getClass symbol",
                )?;
                let sel_register_name = resolve_symbol(
                    objc,
                    super::MacosGuiSymbol::SelRegisterName.loader_name(),
                    "missing libobjc sel_registerName symbol",
                )?;
                let objc_msg_send = resolve_symbol(
                    objc,
                    super::MacosGuiSymbol::ObjcMsgSend.loader_name(),
                    "missing libobjc objc_msgSend symbol",
                )?;
                let objc_autorelease_pool_push = resolve_symbol(
                    objc,
                    super::MacosGuiSymbol::ObjcAutoreleasePoolPush.loader_name(),
                    "missing libobjc objc_autoreleasePoolPush symbol",
                )?;
                let objc_autorelease_pool_pop = resolve_symbol(
                    objc,
                    super::MacosGuiSymbol::ObjcAutoreleasePoolPop.loader_name(),
                    "missing libobjc objc_autoreleasePoolPop symbol",
                )?;
                let cg_color_space_create_device_rgb = resolve_symbol(
                    core_graphics,
                    super::MacosGuiSymbol::CgColorSpaceCreateDeviceRgb.loader_name(),
                    "missing CoreGraphics CGColorSpaceCreateDeviceRGB symbol",
                )?;
                let cg_color_space_release = resolve_symbol(
                    core_graphics,
                    super::MacosGuiSymbol::CgColorSpaceRelease.loader_name(),
                    "missing CoreGraphics CGColorSpaceRelease symbol",
                )?;
                let cg_event_source_key_state = resolve_symbol(
                    core_graphics,
                    super::MacosGuiSymbol::CgEventSourceKeyState.loader_name(),
                    "missing CoreGraphics CGEventSourceKeyState symbol",
                )?;
                let cg_data_provider_create_with_cf_data = resolve_symbol(
                    core_graphics,
                    super::MacosGuiSymbol::CgDataProviderCreateWithCfData.loader_name(),
                    "missing CoreGraphics CGDataProviderCreateWithCFData symbol",
                )?;
                let cg_data_provider_release = resolve_symbol(
                    core_graphics,
                    super::MacosGuiSymbol::CgDataProviderRelease.loader_name(),
                    "missing CoreGraphics CGDataProviderRelease symbol",
                )?;
                let cg_image_release = resolve_symbol(
                    core_graphics,
                    super::MacosGuiSymbol::CgImageRelease.loader_name(),
                    "missing CoreGraphics CGImageRelease symbol",
                )?;
                let cg_image_create = resolve_symbol(
                    core_graphics,
                    super::MacosGuiSymbol::CgImageCreate.loader_name(),
                    "missing CoreGraphics CGImageCreate symbol",
                )?;
                let cf_data_create = resolve_symbol(
                    core_foundation,
                    super::MacosGuiSymbol::CfDataCreate.loader_name(),
                    "missing CoreFoundation CFDataCreate symbol",
                )?;
                let cf_release = resolve_symbol(
                    core_foundation,
                    super::MacosGuiSymbol::CfRelease.loader_name(),
                    "missing CoreFoundation CFRelease symbol",
                )?;

                // SAFETY: each address was resolved from the matching Apple
                // system framework or libobjc with its documented C ABI.
                Ok(unsafe {
                    ResolvedSymbols {
                        ns_application_load: core::mem::transmute::<
                            *mut c_void,
                            unsafe extern "C" fn() -> u8,
                        >(ns_application_load),
                        objc_get_class: core::mem::transmute::<
                            *mut c_void,
                            unsafe extern "C" fn(*const c_char) -> usize,
                        >(objc_get_class),
                        sel_register_name: core::mem::transmute::<
                            *mut c_void,
                            unsafe extern "C" fn(*const c_char) -> usize,
                        >(sel_register_name),
                        objc_msg_send,
                        objc_autorelease_pool_push: core::mem::transmute::<
                            *mut c_void,
                            unsafe extern "C" fn() -> usize,
                        >(objc_autorelease_pool_push),
                        objc_autorelease_pool_pop: core::mem::transmute::<
                            *mut c_void,
                            unsafe extern "C" fn(usize),
                        >(objc_autorelease_pool_pop),
                        cg_color_space_create_device_rgb: core::mem::transmute::<
                            *mut c_void,
                            unsafe extern "C" fn() -> usize,
                        >(
                            cg_color_space_create_device_rgb,
                        ),
                        cg_color_space_release: core::mem::transmute::<
                            *mut c_void,
                            unsafe extern "C" fn(usize),
                        >(cg_color_space_release),
                        cg_event_source_key_state: core::mem::transmute::<
                            *mut c_void,
                            unsafe extern "C" fn(i32, u16) -> u8,
                        >(cg_event_source_key_state),
                        cg_data_provider_create_with_cf_data: core::mem::transmute::<
                            *mut c_void,
                            unsafe extern "C" fn(usize) -> usize,
                        >(
                            cg_data_provider_create_with_cf_data,
                        ),
                        cg_data_provider_release: core::mem::transmute::<
                            *mut c_void,
                            unsafe extern "C" fn(usize),
                        >(cg_data_provider_release),
                        cg_image_release: core::mem::transmute::<
                            *mut c_void,
                            unsafe extern "C" fn(usize),
                        >(cg_image_release),
                        cg_image_create: core::mem::transmute::<
                            *mut c_void,
                            unsafe extern "C" fn(
                                usize,
                                usize,
                                usize,
                                usize,
                                usize,
                                usize,
                                u32,
                                usize,
                                *const f64,
                                bool,
                                u32,
                            ) -> usize,
                        >(cg_image_create),
                        cf_data_create: core::mem::transmute::<
                            *mut c_void,
                            unsafe extern "C" fn(*const c_void, *const u8, isize) -> usize,
                        >(cf_data_create),
                        cf_release: core::mem::transmute::<*mut c_void, unsafe extern "C" fn(usize)>(
                            cf_release,
                        ),
                    }
                })
            })
            .as_ref()
            .map_err(|error| *error)
    }

    fn to_handle(raw: u64, error: &'static str) -> Result<usize, &'static str> {
        usize::try_from(raw).map_err(|_| error)
    }

    pub fn appkit_load() -> Result<bool, &'static str> {
        let table = symbols()?;
        // SAFETY: `NSApplicationLoad` takes no arguments and returns BOOL.
        Ok(unsafe { (table.ns_application_load)() } != 0)
    }

    pub fn objc_get_class(name: &[u8]) -> Result<u64, &'static str> {
        validate_c_string_buffer(name, "objc_getClass requires a NUL-terminated class name")?;
        let table = symbols()?;
        // SAFETY: `name` is validated NUL-terminated for this synchronous call.
        Ok(unsafe { (table.objc_get_class)(name.as_ptr().cast::<c_char>()) } as u64)
    }

    pub fn sel_register_name(name: &[u8]) -> Result<u64, &'static str> {
        validate_c_string_buffer(
            name,
            "sel_registerName requires a NUL-terminated selector name",
        )?;
        let table = symbols()?;
        // SAFETY: `name` is validated NUL-terminated for this synchronous call.
        Ok(unsafe { (table.sel_register_name)(name.as_ptr().cast::<c_char>()) } as u64)
    }

    pub fn objc_msg_send(receiver: u64, selector: u64) -> Result<u64, &'static str> {
        let table = symbols()?;
        let receiver = to_handle(receiver, "Objective-C receiver exceeds usize")?;
        let selector = to_handle(selector, "Objective-C selector exceeds usize")?;
        // SAFETY: casting `objc_msgSend` to the exact call signature is
        // required by Apple's Objective-C runtime ABI.
        let dispatch = unsafe {
            core::mem::transmute::<*mut c_void, unsafe extern "C" fn(usize, usize) -> usize>(
                table.objc_msg_send,
            )
        };
        Ok(unsafe { dispatch(receiver, selector) } as u64)
    }

    pub fn objc_msg_send_scalar(
        receiver: u64,
        selector: u64,
        argument: u64,
    ) -> Result<u64, &'static str> {
        let table = symbols()?;
        let receiver = to_handle(receiver, "Objective-C receiver exceeds usize")?;
        let selector = to_handle(selector, "Objective-C selector exceeds usize")?;
        let argument = to_handle(argument, "Objective-C scalar argument exceeds usize")?;
        let dispatch = unsafe {
            core::mem::transmute::<*mut c_void, unsafe extern "C" fn(usize, usize, usize) -> usize>(
                table.objc_msg_send,
            )
        };
        Ok(unsafe { dispatch(receiver, selector, argument) } as u64)
    }

    pub fn objc_msg_send_void(receiver: u64, selector: u64) -> Result<(), &'static str> {
        let table = symbols()?;
        let receiver = to_handle(receiver, "Objective-C receiver exceeds usize")?;
        let selector = to_handle(selector, "Objective-C selector exceeds usize")?;
        let dispatch = unsafe {
            core::mem::transmute::<*mut c_void, unsafe extern "C" fn(usize, usize)>(
                table.objc_msg_send,
            )
        };
        unsafe { dispatch(receiver, selector) };
        Ok(())
    }

    pub fn objc_msg_send_scalar_void(
        receiver: u64,
        selector: u64,
        argument: u64,
    ) -> Result<(), &'static str> {
        let table = symbols()?;
        let receiver = to_handle(receiver, "Objective-C receiver exceeds usize")?;
        let selector = to_handle(selector, "Objective-C selector exceeds usize")?;
        let argument = to_handle(argument, "Objective-C scalar argument exceeds usize")?;
        let dispatch = unsafe {
            core::mem::transmute::<*mut c_void, unsafe extern "C" fn(usize, usize, usize)>(
                table.objc_msg_send,
            )
        };
        unsafe { dispatch(receiver, selector, argument) };
        Ok(())
    }

    pub fn objc_msg_send_bool_void(
        receiver: u64,
        selector: u64,
        flag: u8,
    ) -> Result<(), &'static str> {
        let table = symbols()?;
        let receiver = to_handle(receiver, "Objective-C receiver exceeds usize")?;
        let selector = to_handle(selector, "Objective-C selector exceeds usize")?;
        let dispatch = unsafe {
            core::mem::transmute::<*mut c_void, unsafe extern "C" fn(usize, usize, u8)>(
                table.objc_msg_send,
            )
        };
        unsafe { dispatch(receiver, selector, flag) };
        Ok(())
    }

    pub fn objc_msg_send_size_void(
        receiver: u64,
        selector: u64,
        width: f64,
        height: f64,
    ) -> Result<(), &'static str> {
        let table = symbols()?;
        let receiver = to_handle(receiver, "Objective-C receiver exceeds usize")?;
        let selector = to_handle(selector, "Objective-C selector exceeds usize")?;
        let size = CGSize { width, height };
        let dispatch = unsafe {
            core::mem::transmute::<*mut c_void, unsafe extern "C" fn(usize, usize, CGSize)>(
                table.objc_msg_send,
            )
        };
        unsafe { dispatch(receiver, selector, size) };
        Ok(())
    }

    pub fn objc_msg_send_delayed(
        receiver: u64,
        selector: u64,
        action: u64,
        object: u64,
        delay: f64,
    ) -> Result<(), &'static str> {
        let table = symbols()?;
        let receiver = to_handle(receiver, "Objective-C receiver exceeds usize")?;
        let selector = to_handle(selector, "Objective-C selector exceeds usize")?;
        let action = to_handle(action, "Objective-C action selector exceeds usize")?;
        let object = to_handle(object, "Objective-C object argument exceeds usize")?;
        let dispatch = unsafe {
            core::mem::transmute::<*mut c_void, unsafe extern "C" fn(usize, usize, usize, usize, f64)>(
                table.objc_msg_send,
            )
        };
        unsafe { dispatch(receiver, selector, action, object, delay) };
        Ok(())
    }

    pub fn objc_msg_send_rect(
        receiver: u64,
        selector: u64,
        origin_x: f64,
        origin_y: f64,
        width: f64,
        height: f64,
        first_flag: u64,
        second_flag: u64,
        third_flag: u64,
    ) -> Result<u64, &'static str> {
        let table = symbols()?;
        let receiver = to_handle(receiver, "Objective-C receiver exceeds usize")?;
        let selector = to_handle(selector, "Objective-C selector exceeds usize")?;
        let first_flag = to_handle(first_flag, "Objective-C rect argument exceeds usize")?;
        let second_flag = to_handle(second_flag, "Objective-C rect argument exceeds usize")?;
        let third_flag = to_handle(third_flag, "Objective-C rect argument exceeds usize")?;
        let rect = CGRect {
            origin_x,
            origin_y,
            width,
            height,
        };
        // SAFETY: `CGRect` uses the native platform ABI (four `f64` HFA
        // registers on ARM64; 32-byte stack aggregate on x86-64).
        let dispatch = unsafe {
            core::mem::transmute::<
                *mut c_void,
                unsafe extern "C" fn(usize, usize, CGRect, usize, usize, usize) -> usize,
            >(table.objc_msg_send)
        };
        Ok(unsafe {
            dispatch(
                receiver,
                selector,
                rect,
                first_flag,
                second_flag,
                third_flag,
            )
        } as u64)
    }

    pub fn objc_msg_send_rect_bytes(
        receiver: u64,
        selector: u64,
        rect_bytes: &[u8; crate::host_storage::COCOA_RECT],
        first_flag: u64,
        second_flag: u64,
        third_flag: u64,
    ) -> Result<u64, &'static str> {
        let [origin_x, origin_y, width, height] = unpack_cocoa_rect(rect_bytes);
        objc_msg_send_rect(
            receiver,
            selector,
            origin_x,
            origin_y,
            width,
            height,
            first_flag,
            second_flag,
            third_flag,
        )
    }

    pub fn objc_msg_send_image_size(
        receiver: u64,
        selector: u64,
        image: u64,
        width: f64,
        height: f64,
    ) -> Result<u64, &'static str> {
        let table = symbols()?;
        let receiver = to_handle(receiver, "Objective-C receiver exceeds usize")?;
        let selector = to_handle(selector, "Objective-C selector exceeds usize")?;
        let image = to_handle(image, "Objective-C image handle exceeds usize")?;
        let size = CGSize { width, height };
        let dispatch = unsafe {
            core::mem::transmute::<
                *mut c_void,
                unsafe extern "C" fn(usize, usize, usize, CGSize) -> usize,
            >(table.objc_msg_send)
        };
        Ok(unsafe { dispatch(receiver, selector, image, size) } as u64)
    }

    pub fn objc_msg_send_c_string(
        receiver: u64,
        selector: u64,
        text: &[u8],
    ) -> Result<u64, &'static str> {
        validate_c_string_buffer(
            text,
            "objc_msgSend string argument requires a NUL-terminated buffer",
        )?;
        let table = symbols()?;
        let receiver = to_handle(receiver, "Objective-C receiver exceeds usize")?;
        let selector = to_handle(selector, "Objective-C selector exceeds usize")?;
        let dispatch = unsafe {
            core::mem::transmute::<
                *mut c_void,
                unsafe extern "C" fn(usize, usize, *const c_char) -> usize,
            >(table.objc_msg_send)
        };
        // SAFETY: `text` is validated NUL-terminated for this synchronous call.
        Ok(unsafe { dispatch(receiver, selector, text.as_ptr().cast::<c_char>()) } as u64)
    }

    pub fn objc_msg_send_scalar4(
        receiver: u64,
        selector: u64,
        first: u64,
        second: u64,
        third: u64,
        fourth: u64,
    ) -> Result<u64, &'static str> {
        let table = symbols()?;
        let receiver = to_handle(receiver, "Objective-C receiver exceeds usize")?;
        let selector = to_handle(selector, "Objective-C selector exceeds usize")?;
        let first = to_handle(first, "Objective-C scalar4 argument exceeds usize")?;
        let second = to_handle(second, "Objective-C scalar4 argument exceeds usize")?;
        let third = to_handle(third, "Objective-C scalar4 argument exceeds usize")?;
        let fourth = to_handle(fourth, "Objective-C scalar4 argument exceeds usize")?;
        let dispatch = unsafe {
            core::mem::transmute::<
                *mut c_void,
                unsafe extern "C" fn(usize, usize, usize, usize, usize, usize) -> usize,
            >(table.objc_msg_send)
        };
        Ok(unsafe { dispatch(receiver, selector, first, second, third, fourth) } as u64)
    }

    pub fn objc_autorelease_pool_push() -> Result<u64, &'static str> {
        let table = symbols()?;
        // SAFETY: `objc_autoreleasePoolPush` takes no arguments and returns an opaque pool token.
        Ok(unsafe { (table.objc_autorelease_pool_push)() } as u64)
    }

    pub fn objc_autorelease_pool_pop(pool: u64) -> Result<u64, &'static str> {
        let table = symbols()?;
        let pool = to_handle(pool, "Objective-C autorelease pool handle exceeds usize")?;
        // SAFETY: `objc_autoreleasePoolPop` drains an opaque pool token.
        unsafe { (table.objc_autorelease_pool_pop)(pool) };
        Ok(0)
    }

    pub fn cg_color_space_create_device_rgb() -> Result<u64, &'static str> {
        let table = symbols()?;
        Ok(unsafe { (table.cg_color_space_create_device_rgb)() } as u64)
    }

    pub fn cg_color_space_release(space: u64) -> Result<(), &'static str> {
        let table = symbols()?;
        let space = to_handle(space, "CoreGraphics color space handle exceeds usize")?;
        unsafe { (table.cg_color_space_release)(space) };
        Ok(())
    }

    pub fn cg_event_source_key_state(state_id: u64, keycode: u64) -> Result<u64, &'static str> {
        let table = symbols()?;
        let state_id =
            i32::try_from(state_id).map_err(|_| "CGEventSourceKeyState state_id exceeds i32")?;
        let keycode =
            u16::try_from(keycode).map_err(|_| "CGEventSourceKeyState keycode exceeds u16")?;
        Ok(u64::from(
            unsafe { (table.cg_event_source_key_state)(state_id, keycode) } != 0,
        ))
    }

    pub fn cf_data_create(allocator: u64, bytes: &[u8]) -> Result<u64, &'static str> {
        let length = validate_cf_data_create_inputs(allocator, bytes.len())?;
        let table = symbols()?;
        let pointer = if bytes.is_empty() {
            core::ptr::null()
        } else {
            bytes.as_ptr()
        };
        // SAFETY: `CFDataCreate` copies `length` bytes synchronously and retains no borrow.
        Ok(unsafe { (table.cf_data_create)(core::ptr::null(), pointer, length) } as u64)
    }

    pub fn cf_release(object: u64) -> Result<(), &'static str> {
        let table = symbols()?;
        let object = to_handle(object, "CoreFoundation handle exceeds usize")?;
        if object != 0 {
            unsafe { (table.cf_release)(object) };
        }
        Ok(())
    }

    pub fn cg_data_provider_create_with_cf_data(data: u64) -> Result<u64, &'static str> {
        let table = symbols()?;
        let data = to_handle(data, "CFData handle exceeds usize")?;
        Ok(unsafe { (table.cg_data_provider_create_with_cf_data)(data) } as u64)
    }

    pub fn cg_data_provider_release(provider: u64) -> Result<(), &'static str> {
        let table = symbols()?;
        let provider = to_handle(provider, "CGDataProvider handle exceeds usize")?;
        unsafe { (table.cg_data_provider_release)(provider) };
        Ok(())
    }

    pub fn cg_image_release(image: u64) -> Result<(), &'static str> {
        let table = symbols()?;
        let image = to_handle(image, "CGImage handle exceeds usize")?;
        unsafe { (table.cg_image_release)(image) };
        Ok(())
    }

    pub fn cg_image_create(
        width: u64,
        height: u64,
        bits_per_component: u64,
        bits_per_pixel: u64,
        bytes_per_row: u64,
        space: u64,
        bitmap_info: u32,
        provider: u64,
        decode: u64,
        interpolate: bool,
        intent: u32,
    ) -> Result<u64, &'static str> {
        validate_cg_image_create_decode(decode)?;
        let table = symbols()?;
        let width = to_handle(width, "CGImageCreate width exceeds usize")?;
        let height = to_handle(height, "CGImageCreate height exceeds usize")?;
        let bits_per_component = to_handle(
            bits_per_component,
            "CGImageCreate bits_per_component exceeds usize",
        )?;
        let bits_per_pixel =
            to_handle(bits_per_pixel, "CGImageCreate bits_per_pixel exceeds usize")?;
        let bytes_per_row = to_handle(bytes_per_row, "CGImageCreate bytes_per_row exceeds usize")?;
        let space = to_handle(space, "CGImageCreate color space handle exceeds usize")?;
        let provider = to_handle(provider, "CGImageCreate data provider handle exceeds usize")?;
        // SAFETY: `decode` is validated null; `space` and `provider` are opaque CoreGraphics handles.
        Ok(unsafe {
            (table.cg_image_create)(
                width,
                height,
                bits_per_component,
                bits_per_pixel,
                bytes_per_row,
                space,
                bitmap_info,
                provider,
                core::ptr::null(),
                interpolate,
                intent,
            )
        } as u64)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn macos_gui_input_validation_and_rect_unpack() {
        assert!(validate_c_string_buffer(b"NSWindow\0", "err").is_ok());
        assert!(validate_c_string_buffer(b"NSWindow", "err").is_err());
        assert!(validate_c_string_buffer(b"", "err").is_err());

        assert_eq!(validate_cf_data_create_inputs(0, 64).unwrap(), 64);
        assert!(validate_cf_data_create_inputs(1, 64).is_err());
        assert!(validate_cg_image_create_decode(0).is_ok());
        assert!(validate_cg_image_create_decode(16).is_err());

        let mut rect = [0u8; 32];
        rect[0..8].copy_from_slice(&10.5f64.to_le_bytes());
        rect[8..16].copy_from_slice(&20.25f64.to_le_bytes());
        rect[16..24].copy_from_slice(&256.0f64.to_le_bytes());
        rect[24..32].copy_from_slice(&192.0f64.to_le_bytes());
        assert_eq!(unpack_cocoa_rect(&rect), [10.5, 20.25, 256.0, 192.0]);
    }
}
