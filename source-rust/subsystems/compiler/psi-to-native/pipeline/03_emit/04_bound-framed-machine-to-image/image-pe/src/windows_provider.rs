//! Lay out already encoded helper exports in a minimal Windows DLL. This
//! writer creates headers, sections and exports; it never chooses instructions.
pub fn emit_windows_internet_provider(code: &machine_code::WindowsInternetProviderCode) -> Vec<u8> {
    let make = &code.make_address.bytes;
    let host = &code.local_address.bytes;
    let text_len = make.len() + host.len();
    let text_rva_make = 0x1000u32;
    let text_rva_host = 0x1000 + u32::try_from(make.len()).expect("make body fits in a u32");
    let text_raw_len = text_len.div_ceil(0x200) * 0x200;

    let name_lna = b"inet_lnaof\0";
    let name_make = b"inet_makeaddr\0";
    let dll_name = b"omega_host.dll\0";
    let names_off = 48usize;
    let ordinals_off = 56usize;
    let strings_off = 60usize;
    let str_lna = strings_off;
    let str_make = str_lna + name_lna.len();
    let str_dll = str_make + name_make.len();
    let rdata_len = str_dll + dll_name.len();
    let rdata_raw_len = rdata_len.div_ceil(0x200) * 0x200;

    let rdata_file_off = 0x200 + text_raw_len;
    let mut image = vec![0u8; rdata_file_off + rdata_raw_len];

    // DOS + PE + Optional + section headers (0x000..0x200).
    image[0] = b'M';
    image[1] = b'Z';
    put_u32(&mut image, 0x3C, 0x80);
    image[0x80..0x84].copy_from_slice(b"PE\0\0");
    put_u16(&mut image, 0x84, 0x8664);
    put_u16(&mut image, 0x86, 2);
    put_u16(&mut image, 0x94, 240);
    put_u16(&mut image, 0x96, 0x2000 | 0x0002 | 0x0020);
    let opt = 0x98;
    put_u16(&mut image, opt, 0x20B);
    image[opt + 2] = 14;
    put_u32(&mut image, opt + 4, u32::try_from(text_raw_len).unwrap());
    put_u32(&mut image, opt + 8, u32::try_from(rdata_raw_len).unwrap());
    put_u32(&mut image, opt + 20, 0x1000);
    put_u64(&mut image, opt + 24, 0x1_8000_0000);
    put_u32(&mut image, opt + 32, 0x1000);
    put_u32(&mut image, opt + 36, 0x200);
    put_u16(&mut image, opt + 40, 6);
    put_u16(&mut image, opt + 48, 6);
    put_u32(&mut image, opt + 56, 0x3000);
    put_u32(&mut image, opt + 60, 0x200);
    put_u16(&mut image, opt + 68, 3);
    put_u16(&mut image, opt + 70, 0x0160);
    put_u64(&mut image, opt + 72, 0x100000);
    put_u64(&mut image, opt + 80, 0x1000);
    put_u64(&mut image, opt + 88, 0x100000);
    put_u64(&mut image, opt + 96, 0x1000);
    put_u32(&mut image, opt + 108, 16);
    put_u32(&mut image, opt + 112, 0x2000);
    put_u32(&mut image, opt + 116, u32::try_from(rdata_len).unwrap());

    write_section(
        &mut image,
        0x188,
        b".text\0\0\0",
        u32::try_from(text_len).unwrap(),
        0x1000,
        u32::try_from(text_raw_len).unwrap(),
        0x200,
        0x6000_0020,
    );
    write_section(
        &mut image,
        0x188 + 40,
        b".rdata\0\0",
        u32::try_from(rdata_len).unwrap(),
        0x2000,
        u32::try_from(rdata_raw_len).unwrap(),
        u32::try_from(rdata_file_off).unwrap(),
        0x4000_0040,
    );

    // .text payload (0x200..0x200 + text_len).
    image[0x200..0x200 + make.len()].copy_from_slice(make);
    image[0x200 + make.len()..0x200 + text_len].copy_from_slice(host);

    // .rdata export directory (rdata_file_off..rdata_file_off + rdata_len).
    let rdata = &mut image[rdata_file_off..rdata_file_off + rdata_len];
    put_u32(rdata, 12, 0x2000 + u32::try_from(str_dll).unwrap());
    put_u32(rdata, 16, 1);
    put_u32(rdata, 20, 2);
    put_u32(rdata, 24, 2);
    put_u32(rdata, 28, 0x2000 + 40);
    put_u32(rdata, 32, 0x2000 + u32::try_from(names_off).unwrap());
    put_u32(rdata, 36, 0x2000 + u32::try_from(ordinals_off).unwrap());
    put_u32(rdata, 40, text_rva_host);
    put_u32(rdata, 44, text_rva_make);
    put_u32(rdata, names_off, 0x2000 + u32::try_from(str_lna).unwrap());
    put_u32(
        rdata,
        names_off + 4,
        0x2000 + u32::try_from(str_make).unwrap(),
    );
    put_u16(rdata, ordinals_off, 0);
    put_u16(rdata, ordinals_off + 2, 1);
    rdata[str_lna..str_make].copy_from_slice(name_lna);
    rdata[str_make..str_dll].copy_from_slice(name_make);
    rdata[str_dll..rdata_len].copy_from_slice(dll_name);

    image
}

fn put_u16(bytes: &mut [u8], offset: usize, value: u16) {
    bytes[offset..offset + 2].copy_from_slice(&value.to_le_bytes());
}

fn put_u32(bytes: &mut [u8], offset: usize, value: u32) {
    bytes[offset..offset + 4].copy_from_slice(&value.to_le_bytes());
}

fn put_u64(bytes: &mut [u8], offset: usize, value: u64) {
    bytes[offset..offset + 8].copy_from_slice(&value.to_le_bytes());
}

fn write_section(
    pe: &mut [u8],
    offset: usize,
    name: &[u8; 8],
    virtual_size: u32,
    virtual_address: u32,
    raw_size: u32,
    raw_pointer: u32,
    flags: u32,
) {
    pe[offset..offset + 8].copy_from_slice(name);
    put_u32(pe, offset + 8, virtual_size);
    put_u32(pe, offset + 12, virtual_address);
    put_u32(pe, offset + 16, raw_size);
    put_u32(pe, offset + 20, raw_pointer);
    put_u32(pe, offset + 36, flags);
}

#[cfg(test)]
mod tests;
