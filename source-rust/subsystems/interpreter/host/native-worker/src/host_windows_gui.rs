windows_provider! { WindowsGuiOp {
"user32" {
        CreateWindowExA => fn CreateWindowExA(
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
            lp_param: *const core::ffi::c_void,
        ) -> usize;
        GetForegroundWindow => fn GetForegroundWindow() -> usize;
        IsWindow => fn IsWindow(hwnd: usize) -> i32;
        DestroyWindow => fn DestroyWindow(hwnd: usize) -> i32;
        PeekMessageA => fn PeekMessageA(
            lp_msg: *mut u8,
            hwnd: usize,
            w_msg_filter_min: u32,
            w_msg_filter_max: u32,
            w_remove_msg: u32,
        ) -> i32;
        TranslateMessage => fn TranslateMessage(lp_msg: *const u8) -> i32;
        DispatchMessageA => fn DispatchMessageA(lp_msg: *const u8) -> isize;
        GetAsyncKeyState => fn GetAsyncKeyState(v_key: i32) -> i16;
        AdjustWindowRectEx => fn AdjustWindowRectEx(
            lp_rect: *mut u8,
            dw_style: u32,
            b_menu: i32,
            dw_ex_style: u32,
        ) -> i32;
        GetDC => fn GetDC(hwnd: usize) -> usize;
        ReleaseDC => fn ReleaseDC(hwnd: usize, hdc: usize) -> i32;
        GetClientRect => fn GetClientRect(hwnd: usize, lp_rect: *mut u8) -> i32;
}
"gdi32" {
        StretchDIBits => fn StretchDIBits(
            hdc: usize,
            x_dest: i32,
            y_dest: i32,
            dest_width: i32,
            dest_height: i32,
            x_src: i32,
            y_src: i32,
            src_width: i32,
            src_height: i32,
            lp_bits: *const core::ffi::c_void,
            lp_bmi: *const core::ffi::c_void,
            i_usage: u32,
            rop: u32,
        ) -> i32;
}
} }
// Validated Win32 `user32`/`gdi32` host wrappers for `terminal-runtime`'s
// modeled Windows GUI import adapter.

#[cfg(any(windows, test))]
fn validate_create_window_ex_a_inputs(
    class_name: &[u8],
    title: &[u8],
    creation_data: u64,
) -> Result<(), &'static str> {
    if !class_name.contains(&0) || !title.contains(&0) {
        return Err("CreateWindowExA requires NUL-terminated class and title buffers");
    }
    if creation_data != 0 {
        return Err("CreateWindowExA does not admit non-null raw creation_data pointers");
    }
    Ok(())
}

// Guest byte arrays have alignment 1; copy into 8-byte-aligned words before
// handing a Win64 `MSG` pointer to `user32`.
#[cfg(any(windows, test))]
#[inline]
fn pack_win64_message(message_bytes: &[u8; crate::host_storage::WINDOWS_MESSAGE]) -> [u64; 6] {
    let mut aligned = [0u64; 6];
    for (slot, &chunk) in aligned.iter_mut().zip(message_bytes.as_chunks::<8>().0) {
        *slot = u64::from_le_bytes(chunk);
    }
    aligned
}

#[cfg(any(windows, test))]
#[inline]
fn unpack_win64_message(
    aligned: &[u64; 6],
    message_bytes: &mut [u8; crate::host_storage::WINDOWS_MESSAGE],
) {
    for (slot, chunk) in aligned.iter().zip(message_bytes.as_chunks_mut::<8>().0) {
        *chunk = slot.to_le_bytes();
    }
}

// Copy guest bytes into 4-byte-aligned `i32`s before passing a Win32 `RECT` pointer.
#[cfg(any(windows, test))]
#[inline]
fn pack_win32_rect(rect_bytes: &[u8; crate::host_storage::WINDOWS_RECT]) -> [i32; 4] {
    let mut aligned = [0i32; 4];
    for (slot, &chunk) in aligned.iter_mut().zip(rect_bytes.as_chunks::<4>().0) {
        *slot = i32::from_le_bytes(chunk);
    }
    aligned
}

#[cfg(any(windows, test))]
#[inline]
fn unpack_win32_rect(aligned: &[i32; 4], rect_bytes: &mut [u8; crate::host_storage::WINDOWS_RECT]) {
    for (slot, chunk) in aligned.iter().zip(rect_bytes.as_chunks_mut::<4>().0) {
        *chunk = slot.to_le_bytes();
    }
}

#[cfg(any(windows, test))]
fn validate_stretch_dibits_inputs(
    source_x: i32,
    source_y: i32,
    source_width: i32,
    source_height: i32,
    pixels: &[u8],
    info: &[u8],
    usage: u32,
) -> Result<(usize, usize), &'static str> {
    if usage != 0 {
        return Err("StretchDIBits modeled host adapter requires DIB_RGB_COLORS");
    }
    if info.len() < crate::host_storage::BITMAP_HEADER {
        return Err("StretchDIBits requires at least a 40-byte BITMAPINFOHEADER");
    }
    if source_x < 0 || source_y < 0 || source_width <= 0 || source_height <= 0 {
        return Err("StretchDIBits requires positive source dimensions");
    }
    let header_size = u32::from_le_bytes(info[0..4].try_into().unwrap());
    let width = i32::from_le_bytes(info[4..8].try_into().unwrap());
    let height = i32::from_le_bytes(info[8..12].try_into().unwrap())
        .checked_abs()
        .ok_or("StretchDIBits BITMAPINFOHEADER biHeight overflows i32")? as u32;
    let planes = u16::from_le_bytes(info[12..14].try_into().unwrap());
    let bit_count = u16::from_le_bytes(info[14..16].try_into().unwrap());
    let compression = u32::from_le_bytes(info[16..20].try_into().unwrap());
    let colors_used = u32::from_le_bytes(info[32..36].try_into().unwrap());
    let header_bytes = usize::try_from(header_size)
        .ok()
        .filter(|&size| {
            size >= crate::host_storage::BITMAP_HEADER
                && size <= info.len()
                && size.is_multiple_of(4)
        })
        .ok_or("StretchDIBits BITMAPINFOHEADER biSize exceeds or misaligns borrowed info buffer")?;
    if width <= 0 || height == 0 || planes != 1 || bit_count != 32 || compression != 0 {
        return Err("StretchDIBits modeled host adapter requires a 32bpp BI_RGB bitmap");
    }
    if colors_used != 0 {
        return Err("StretchDIBits modeled host adapter does not admit a BITMAPINFO color table");
    }
    let source_right = i64::from(source_x)
        .checked_add(i64::from(source_width))
        .ok_or("StretchDIBits source width extent overflow")?;
    let source_bottom = i64::from(source_y)
        .checked_add(i64::from(source_height))
        .ok_or("StretchDIBits source height extent overflow")?;
    if source_right > i64::from(width) || source_bottom > i64::from(height) {
        return Err("StretchDIBits source rectangle exceeds BITMAPINFO dimensions");
    }
    let required_bytes = usize::try_from(width)
        .ok()
        .and_then(|width_px| {
            usize::try_from(height)
                .ok()
                .and_then(|height_px| width_px.checked_mul(height_px))
        })
        .and_then(|pixel_count| pixel_count.checked_mul(4))
        .ok_or("StretchDIBits bitmap extent overflow")?;
    if pixels.len() < required_bytes {
        return Err("StretchDIBits borrowed pixel buffer is smaller than BITMAPINFO dimensions");
    }
    Ok((header_bytes, required_bytes))
}

#[cfg(windows)]
pub mod windows_gui {
    use super::{
        AdjustWindowRectEx, CreateWindowExA, DestroyWindow, DispatchMessageA, GetAsyncKeyState,
        GetClientRect, GetDC, GetForegroundWindow, IsWindow, PeekMessageA, ReleaseDC,
        StretchDIBits, TranslateMessage,
    };
    use core::ffi::c_void;

    use super::{
        pack_win32_rect, pack_win64_message, unpack_win32_rect, unpack_win64_message,
        validate_create_window_ex_a_inputs, validate_stretch_dibits_inputs,
    };

    pub fn create_window_ex_a(
        ex_style: u32,
        class_name: &[u8],
        title: &[u8],
        style: u32,
        window_x: i32,
        window_y: i32,
        width: i32,
        height: i32,
        parent: u64,
        menu: u64,
        instance: u64,
        creation_data: u64,
    ) -> Result<u64, &'static str> {
        validate_create_window_ex_a_inputs(class_name, title, creation_data)?;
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
                window_x,
                window_y,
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
        msg: &mut [u8; crate::host_storage::WINDOWS_MESSAGE],
        hwnd: u64,
        min: u32,
        max: u32,
        remove: u32,
    ) -> Result<i32, &'static str> {
        let hwnd = usize::try_from(hwnd).map_err(|_| "window handle exceeds usize")?;
        let mut aligned = pack_win64_message(msg);
        // SAFETY: `aligned` is an 8-byte-aligned 48-byte Win64 MSG buffer.
        let result =
            unsafe { PeekMessageA(aligned.as_mut_ptr().cast::<u8>(), hwnd, min, max, remove) };
        unpack_win64_message(&aligned, msg);
        Ok(result)
    }

    pub fn translate_message(msg: &[u8; crate::host_storage::WINDOWS_MESSAGE]) -> i32 {
        let aligned = pack_win64_message(msg);
        // SAFETY: `aligned` is an 8-byte-aligned 48-byte Win64 MSG buffer.
        unsafe { TranslateMessage(aligned.as_ptr().cast::<u8>()) }
    }

    pub fn dispatch_message_a(msg: &[u8; crate::host_storage::WINDOWS_MESSAGE]) -> i64 {
        let aligned = pack_win64_message(msg);
        // SAFETY: `aligned` is an 8-byte-aligned 48-byte Win64 MSG buffer.
        unsafe { DispatchMessageA(aligned.as_ptr().cast::<u8>()) as i64 }
    }

    pub fn get_async_key_state(vkey: u32) -> i32 {
        // SAFETY: `GetAsyncKeyState` takes a scalar virtual-key code.
        i32::from(unsafe { GetAsyncKeyState(vkey as i32) })
    }

    pub fn adjust_window_rect_ex(
        rect: &mut [u8; crate::host_storage::WINDOWS_RECT],
        style: u32,
        menu: i32,
        ex_style: u32,
    ) -> i32 {
        let mut aligned = pack_win32_rect(rect);
        // SAFETY: `aligned` is a 4-byte-aligned 16-byte Win32 RECT buffer.
        let result =
            unsafe { AdjustWindowRectEx(aligned.as_mut_ptr().cast::<u8>(), style, menu, ex_style) };
        unpack_win32_rect(&aligned, rect);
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

    pub fn get_client_rect(
        hwnd: u64,
        rect: &mut [u8; crate::host_storage::WINDOWS_RECT],
    ) -> Result<i32, &'static str> {
        let hwnd = usize::try_from(hwnd).map_err(|_| "window handle exceeds usize")?;
        let mut aligned = pack_win32_rect(rect);
        // SAFETY: `aligned` is a 4-byte-aligned 16-byte Win32 RECT buffer.
        let result = unsafe { GetClientRect(hwnd, aligned.as_mut_ptr().cast::<u8>()) };
        unpack_win32_rect(&aligned, rect);
        Ok(result)
    }

    pub fn stretch_dibits(
        hdc: u64,
        dest_x: i32,
        dest_y: i32,
        dest_width: i32,
        dest_height: i32,
        source_x: i32,
        source_y: i32,
        source_width: i32,
        source_height: i32,
        pixels: &[u8],
        info: &[u8],
        usage: u32,
        rop: u32,
    ) -> Result<i32, &'static str> {
        let hdc = usize::try_from(hdc).map_err(|_| "device context handle exceeds usize")?;
        let (header_bytes, required_bytes) = validate_stretch_dibits_inputs(
            source_x,
            source_y,
            source_width,
            source_height,
            pixels,
            info,
            usage,
        )?;
        // Copy into 4-byte-aligned buffers before passing to GDI, copying only the
        // validated `header_bytes` header and `required_bytes` pixel extents.
        let info_words: Vec<u32> = info[..header_bytes]
            .as_chunks::<4>()
            .0
            .iter()
            .copied()
            .map(u32::from_le_bytes)
            .collect();
        let pixel_words: Vec<u32> = pixels[..required_bytes]
            .as_chunks::<4>()
            .0
            .iter()
            .copied()
            .map(u32::from_le_bytes)
            .collect();
        // SAFETY: `pixel_words` covers the full `width * height * 4` 32bpp bitmap
        // and `info_words` covers the validated BITMAPINFOHEADER.
        Ok(unsafe {
            StretchDIBits(
                hdc,
                dest_x,
                dest_y,
                dest_width,
                dest_height,
                source_x,
                source_y,
                source_width,
                source_height,
                pixel_words.as_ptr().cast::<c_void>(),
                info_words.as_ptr().cast::<c_void>(),
                usage,
                rop,
            )
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn gui_validation_and_aligned_packing_round_trip() {
        assert!(validate_create_window_ex_a_inputs(b"cls\0", b"title\0", 0).is_ok());
        assert!(validate_create_window_ex_a_inputs(b"cls", b"title\0", 0).is_err());
        assert!(validate_create_window_ex_a_inputs(b"cls\0", b"title", 0).is_err());
        assert!(validate_create_window_ex_a_inputs(b"cls\0", b"title\0", 1).is_err());

        let mut msg = [0u8; 48];
        for (byte_index, byte_slot) in msg.iter_mut().enumerate() {
            *byte_slot = (byte_index as u8).wrapping_mul(7).wrapping_add(3);
        }
        let packed_msg = pack_win64_message(&msg);
        let mut unpacked_msg = [0u8; 48];
        unpack_win64_message(&packed_msg, &mut unpacked_msg);
        assert_eq!(unpacked_msg, msg);

        let mut rect = [0u8; 16];
        rect[0..4].copy_from_slice(&(-10i32).to_le_bytes());
        rect[4..8].copy_from_slice(&20i32.to_le_bytes());
        rect[8..12].copy_from_slice(&640i32.to_le_bytes());
        rect[12..16].copy_from_slice(&480i32.to_le_bytes());
        let packed_rect = pack_win32_rect(&rect);
        assert_eq!(packed_rect, [-10, 20, 640, 480]);
        let mut unpacked_rect = [0u8; 16];
        unpack_win32_rect(&packed_rect, &mut unpacked_rect);
        assert_eq!(unpacked_rect, rect);

        let mut info = [0u8; 40];
        info[0..4].copy_from_slice(&40u32.to_le_bytes());
        info[4..8].copy_from_slice(&4i32.to_le_bytes());
        info[8..12].copy_from_slice(&(-3i32).to_le_bytes());
        info[12..14].copy_from_slice(&1u16.to_le_bytes());
        info[14..16].copy_from_slice(&32u16.to_le_bytes());
        let pixels = [0u8; 48];
        assert_eq!(
            validate_stretch_dibits_inputs(0, 0, 4, 3, &pixels, &info, 0).unwrap(),
            (40, 48)
        );
        assert!(validate_stretch_dibits_inputs(0, 0, 4, 3, &pixels[..47], &info, 0).is_err());
        assert!(validate_stretch_dibits_inputs(-1, 0, 4, 3, &pixels, &info, 0).is_err());
        assert!(validate_stretch_dibits_inputs(0, 0, 4, 3, &pixels, &info[..39], 0).is_err());
        // Reject non-DIB_RGB_COLORS usage, out-of-bounds source rect, and color-table/bitfields headers.
        assert!(validate_stretch_dibits_inputs(0, 0, 4, 3, &pixels, &info, 1).is_err());
        assert!(validate_stretch_dibits_inputs(1, 0, 4, 3, &pixels, &info, 0).is_err());
        assert!(validate_stretch_dibits_inputs(0, 1, 4, 3, &pixels, &info, 0).is_err());

        let mut bitfields = info;
        bitfields[16..20].copy_from_slice(&3u32.to_le_bytes());
        assert!(validate_stretch_dibits_inputs(0, 0, 4, 3, &pixels, &bitfields, 0).is_err());

        let mut with_palette = info;
        with_palette[32..36].copy_from_slice(&1u32.to_le_bytes());
        assert!(validate_stretch_dibits_inputs(0, 0, 4, 3, &pixels, &with_palette, 0).is_err());

        let mut bad_planes = info;
        bad_planes[12..14].copy_from_slice(&0u16.to_le_bytes());
        assert!(validate_stretch_dibits_inputs(0, 0, 4, 3, &pixels, &bad_planes, 0).is_err());

        let mut unaligned_header = [0u8; 42];
        unaligned_header[..40].copy_from_slice(&info);
        unaligned_header[0..4].copy_from_slice(&42u32.to_le_bytes());
        assert!(validate_stretch_dibits_inputs(0, 0, 4, 3, &pixels, &unaligned_header, 0).is_err());

        let mut min_height = info;
        min_height[8..12].copy_from_slice(&i32::MIN.to_le_bytes());
        assert!(validate_stretch_dibits_inputs(0, 0, 4, 3, &pixels, &min_height, 0).is_err());
    }
}
