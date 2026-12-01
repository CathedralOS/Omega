/*
Safe Win32 user32/gdi32 host wrappers for `terminal-runtime`'s modeled Windows
GUI import adapter.

Every pointer passed into Win32 is backed by a Rust slice whose required length
or NUL termination has been validated before entering `unsafe`. No raw guest
pointers or unvalidated extents cross this boundary.
*/

#[cfg(windows)]
pub mod windows_gui {
    use core::ffi::c_void;

    #[link(name = "user32")]
    unsafe extern "system" {
        fn CreateWindowExA(
            dw_ex_style: u32,
            lp_class_name: *const u8,
            lp_window_name: *const u8,
            dw_style: u32,
            x: i32,
            y: i32,
            n_width: i32,
            n_height: i32,
            hwnd_parent: usize,
            h_menu: usize,
            h_instance: usize,
            lp_param: *const c_void,
        ) -> usize;
        fn GetForegroundWindow() -> usize;
        fn IsWindow(hwnd: usize) -> i32;
        fn DestroyWindow(hwnd: usize) -> i32;
        fn PeekMessageA(
            lp_msg: *mut u8,
            hwnd: usize,
            w_msg_filter_min: u32,
            w_msg_filter_max: u32,
            w_remove_msg: u32,
        ) -> i32;
        fn TranslateMessage(lp_msg: *const u8) -> i32;
        fn DispatchMessageA(lp_msg: *const u8) -> isize;
        fn GetAsyncKeyState(v_key: i32) -> i16;
        fn AdjustWindowRectEx(
            lp_rect: *mut u8,
            dw_style: u32,
            b_menu: i32,
            dw_ex_style: u32,
        ) -> i32;
        fn GetDC(hwnd: usize) -> usize;
        fn ReleaseDC(hwnd: usize, hdc: usize) -> i32;
        fn GetClientRect(hwnd: usize, lp_rect: *mut u8) -> i32;
    }

    #[link(name = "gdi32")]
    unsafe extern "system" {
        fn StretchDIBits(
            hdc: usize,
            x_dest: i32,
            y_dest: i32,
            dest_width: i32,
            dest_height: i32,
            x_src: i32,
            y_src: i32,
            src_width: i32,
            src_height: i32,
            lp_bits: *const c_void,
            lp_bmi: *const c_void,
            i_usage: u32,
            rop: u32,
        ) -> i32;
    }

    #[allow(clippy::too_many_arguments)]
    pub fn create_window_ex_a(
        ex_style: u32,
        class_name: &[u8],
        title: &[u8],
        style: u32,
        x: i32,
        y: i32,
        width: i32,
        height: i32,
        parent: u64,
        menu: u64,
        instance: u64,
        creation_data: u64,
    ) -> Result<u64, &'static str> {
        if !class_name.contains(&0) || !title.contains(&0) {
            return Err("CreateWindowExA requires NUL-terminated class and title buffers");
        }
        if creation_data != 0 {
            return Err("CreateWindowExA does not admit non-null raw creation_data pointers");
        }
        let parent = usize::try_from(parent).map_err(|_| "parent handle exceeds usize")?;
        let menu = usize::try_from(menu).map_err(|_| "menu handle exceeds usize")?;
        let instance = usize::try_from(instance).map_err(|_| "instance handle exceeds usize")?;
        // SAFETY: `class_name` and `title` are validated NUL-terminated byte slices
        // alive for the duration of this synchronous call; `lp_param` is null.
        let hwnd = unsafe {
            CreateWindowExA(
                ex_style,
                class_name.as_ptr(),
                title.as_ptr(),
                style,
                x,
                y,
                width,
                height,
                parent,
                menu,
                instance,
                core::ptr::null(),
            )
        };
        Ok(hwnd as u64)
    }

    pub fn get_foreground_window() -> u64 {
        // SAFETY: `GetForegroundWindow` takes no pointer arguments.
        unsafe { GetForegroundWindow() as u64 }
    }

    pub fn is_window(hwnd: u64) -> Result<i32, &'static str> {
        let hwnd = usize::try_from(hwnd).map_err(|_| "window handle exceeds usize")?;
        // SAFETY: `IsWindow` validates an opaque HWND handle.
        Ok(unsafe { IsWindow(hwnd) })
    }

    pub fn destroy_window(hwnd: u64) -> Result<i32, &'static str> {
        let hwnd = usize::try_from(hwnd).map_err(|_| "window handle exceeds usize")?;
        // SAFETY: `DestroyWindow` operates on an opaque HWND handle.
        Ok(unsafe { DestroyWindow(hwnd) })
    }

    pub fn peek_message_a(
        msg: &mut [u8; 48],
        hwnd: u64,
        min: u32,
        max: u32,
        remove: u32,
    ) -> Result<i32, &'static str> {
        let hwnd = usize::try_from(hwnd).map_err(|_| "window handle exceeds usize")?;
        let mut aligned = [0u64; 6];
        for (slot, chunk) in aligned.iter_mut().zip(msg.chunks_exact(8)) {
            *slot = u64::from_le_bytes(chunk.try_into().unwrap());
        }
        // SAFETY: `aligned` is an 8-byte-aligned 48-byte Win64 MSG buffer.
        let result =
            unsafe { PeekMessageA(aligned.as_mut_ptr().cast::<u8>(), hwnd, min, max, remove) };
        for (slot, chunk) in aligned.iter().zip(msg.chunks_exact_mut(8)) {
            chunk.copy_from_slice(&slot.to_le_bytes());
        }
        Ok(result)
    }

    pub fn translate_message(msg: &[u8; 48]) -> i32 {
        let mut aligned = [0u64; 6];
        for (slot, chunk) in aligned.iter_mut().zip(msg.chunks_exact(8)) {
            *slot = u64::from_le_bytes(chunk.try_into().unwrap());
        }
        // SAFETY: `aligned` is an 8-byte-aligned 48-byte Win64 MSG buffer.
        unsafe { TranslateMessage(aligned.as_ptr().cast::<u8>()) }
    }

    pub fn dispatch_message_a(msg: &[u8; 48]) -> i64 {
        let mut aligned = [0u64; 6];
        for (slot, chunk) in aligned.iter_mut().zip(msg.chunks_exact(8)) {
            *slot = u64::from_le_bytes(chunk.try_into().unwrap());
        }
        // SAFETY: `aligned` is an 8-byte-aligned 48-byte Win64 MSG buffer.
        unsafe { DispatchMessageA(aligned.as_ptr().cast::<u8>()) as i64 }
    }

    pub fn get_async_key_state(vkey: u32) -> i32 {
        // SAFETY: `GetAsyncKeyState` takes a scalar virtual-key code.
        i32::from(unsafe { GetAsyncKeyState(vkey as i32) })
    }

    pub fn adjust_window_rect_ex(rect: &mut [u8; 16], style: u32, menu: i32, ex_style: u32) -> i32 {
        let mut aligned = [0i32; 4];
        for (slot, chunk) in aligned.iter_mut().zip(rect.chunks_exact(4)) {
            *slot = i32::from_le_bytes(chunk.try_into().unwrap());
        }
        // SAFETY: `aligned` is a 4-byte-aligned 16-byte Win32 RECT buffer.
        let result =
            unsafe { AdjustWindowRectEx(aligned.as_mut_ptr().cast::<u8>(), style, menu, ex_style) };
        for (slot, chunk) in aligned.iter().zip(rect.chunks_exact_mut(4)) {
            chunk.copy_from_slice(&slot.to_le_bytes());
        }
        result
    }

    pub fn get_dc(hwnd: u64) -> Result<u64, &'static str> {
        let hwnd = usize::try_from(hwnd).map_err(|_| "window handle exceeds usize")?;
        // SAFETY: `GetDC` operates on an opaque HWND handle.
        Ok(unsafe { GetDC(hwnd) as u64 })
    }

    pub fn release_dc(hwnd: u64, hdc: u64) -> Result<i32, &'static str> {
        let hwnd = usize::try_from(hwnd).map_err(|_| "window handle exceeds usize")?;
        let hdc = usize::try_from(hdc).map_err(|_| "device context handle exceeds usize")?;
        // SAFETY: `ReleaseDC` operates on opaque HWND and HDC handles.
        Ok(unsafe { ReleaseDC(hwnd, hdc) })
    }

    pub fn get_client_rect(hwnd: u64, rect: &mut [u8; 16]) -> Result<i32, &'static str> {
        let hwnd = usize::try_from(hwnd).map_err(|_| "window handle exceeds usize")?;
        let mut aligned = [0i32; 4];
        for (slot, chunk) in aligned.iter_mut().zip(rect.chunks_exact(4)) {
            *slot = i32::from_le_bytes(chunk.try_into().unwrap());
        }
        // SAFETY: `aligned` is a 4-byte-aligned 16-byte Win32 RECT buffer.
        let result = unsafe { GetClientRect(hwnd, aligned.as_mut_ptr().cast::<u8>()) };
        for (slot, chunk) in aligned.iter().zip(rect.chunks_exact_mut(4)) {
            chunk.copy_from_slice(&slot.to_le_bytes());
        }
        Ok(result)
    }

    #[allow(clippy::too_many_arguments)]
    pub fn stretch_dibits(
        hdc: u64,
        dx: i32,
        dy: i32,
        dw: i32,
        dh: i32,
        sx: i32,
        sy: i32,
        sw: i32,
        sh: i32,
        pixels: &[u8],
        info: &[u8],
        usage: u32,
        rop: u32,
    ) -> Result<i32, &'static str> {
        let hdc = usize::try_from(hdc).map_err(|_| "device context handle exceeds usize")?;
        if info.len() < 40 {
            return Err("StretchDIBits requires at least a 40-byte BITMAPINFOHEADER");
        }
        if sx < 0 || sy < 0 || sw <= 0 || sh <= 0 {
            return Err("StretchDIBits requires positive source dimensions");
        }
        let header_size = u32::from_le_bytes(info[0..4].try_into().unwrap());
        let width = i32::from_le_bytes(info[4..8].try_into().unwrap());
        let height = i32::from_le_bytes(info[8..12].try_into().unwrap()).unsigned_abs();
        let bit_count = u16::from_le_bytes(info[14..16].try_into().unwrap());
        if header_size < 40
            || usize::try_from(header_size)
                .ok()
                .is_none_or(|n| n > info.len())
        {
            return Err("StretchDIBits BITMAPINFOHEADER biSize exceeds borrowed info buffer");
        }
        if width <= 0 || height == 0 || bit_count != 32 {
            return Err("StretchDIBits modeled host adapter requires a 32bpp BI_RGB bitmap");
        }
        let required_bytes = usize::try_from(width)
            .ok()
            .and_then(|w| usize::try_from(height).ok().and_then(|h| w.checked_mul(h)))
            .and_then(|px| px.checked_mul(4))
            .ok_or("StretchDIBits bitmap extent overflow")?;
        if pixels.len() < required_bytes {
            return Err(
                "StretchDIBits borrowed pixel buffer is smaller than BITMAPINFO dimensions",
            );
        }
        // Copy into 4-byte-aligned buffers before passing to GDI.
        let info_words: Vec<u32> = info
            .chunks_exact(4)
            .map(|chunk| u32::from_le_bytes(chunk.try_into().unwrap()))
            .collect();
        let pixel_words: Vec<u32> = pixels
            .chunks_exact(4)
            .map(|chunk| u32::from_le_bytes(chunk.try_into().unwrap()))
            .collect();
        // SAFETY: `pixel_words` covers the full `width * height * 4` 32bpp bitmap
        // and `info_words` covers the validated BITMAPINFOHEADER.
        Ok(unsafe {
            StretchDIBits(
                hdc,
                dx,
                dy,
                dw,
                dh,
                sx,
                sy,
                sw,
                sh,
                pixel_words.as_ptr().cast::<c_void>(),
                info_words.as_ptr().cast::<c_void>(),
                usage,
                rop,
            )
        })
    }
}
