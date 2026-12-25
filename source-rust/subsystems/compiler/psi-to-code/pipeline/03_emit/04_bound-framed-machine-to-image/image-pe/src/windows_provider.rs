//! Lay out already encoded helper exports in a minimal Windows DLL. This
//! writer creates headers, sections and exports; it never chooses instructions.
const NAME_LNA: &[u8] = b"inet_lnaof\0";
const NAME_MAKE: &[u8] = b"inet_makeaddr\0";
const DLL_NAME: &[u8] = b"omega_host.dll\0";
const NAMES_OFF: usize = 48;
const ORDINALS_OFF: usize = 56;
const STRINGS_OFF: usize = 60;
const STR_LNA: usize = STRINGS_OFF;
const STR_MAKE: usize = STR_LNA + NAME_LNA.len();
const STR_DLL: usize = STR_MAKE + NAME_MAKE.len();
const RDATA_LEN: usize = STR_DLL + DLL_NAME.len();
const RDATA_RAW_LEN: usize = RDATA_LEN.div_ceil(0x200) * 0x200;

const fn write_const_u16(bytes: &mut [u8], offset: usize, value: u16) {
    let le = value.to_le_bytes();
    bytes[offset] = le[0];
    bytes[offset + 1] = le[1];
}

const fn write_const_u32(bytes: &mut [u8], offset: usize, value: u32) {
    let le = value.to_le_bytes();
    bytes[offset] = le[0];
    bytes[offset + 1] = le[1];
    bytes[offset + 2] = le[2];
    bytes[offset + 3] = le[3];
}

const fn write_const_u64(bytes: &mut [u8], offset: usize, value: u64) {
    let le = value.to_le_bytes();
    let mut index = 0;
    while index < 8 {
        bytes[offset + index] = le[index];
        index += 1;
    }
}

const fn write_const_slice(bytes: &mut [u8], offset: usize, source: &[u8]) {
    let mut index = 0;
    while index < source.len() {
        bytes[offset + index] = source[index];
        index += 1;
    }
}

// @Volatile: template layout and fixed RVAs must stay byte-exact with
// `tests/fixtures/windows-internet-provider/expected.pe`.
const HEADER_TEMPLATE: [u8; 0x200] = {
    let mut header = [0u8; 0x200];
    header[0] = b'M';
    header[1] = b'Z';
    write_const_u32(&mut header, 0x3C, 0x80);
    write_const_slice(&mut header, 0x80, b"PE\0\0");
    write_const_u16(&mut header, 0x84, 0x8664);
    write_const_u16(&mut header, 0x86, 2);
    write_const_u16(&mut header, 0x94, 240);
    write_const_u16(&mut header, 0x96, 0x2000 | 0x0002 | 0x0020);
    let opt = 0x98;
    write_const_u16(&mut header, opt, 0x20B);
    header[opt + 2] = 14;
    write_const_u32(&mut header, opt + 8, RDATA_RAW_LEN as u32);
    write_const_u32(&mut header, opt + 20, 0x1000);
    write_const_u64(&mut header, opt + 24, 0x1_8000_0000);
    write_const_u32(&mut header, opt + 32, 0x1000);
    write_const_u32(&mut header, opt + 36, 0x200);
    write_const_u16(&mut header, opt + 40, 6);
    write_const_u16(&mut header, opt + 48, 6);
    write_const_u32(&mut header, opt + 56, 0x3000);
    write_const_u32(&mut header, opt + 60, 0x200);
    write_const_u16(&mut header, opt + 68, 3);
    write_const_u16(&mut header, opt + 70, 0x0160);
    write_const_u64(&mut header, opt + 72, 0x100000);
    write_const_u64(&mut header, opt + 80, 0x1000);
    write_const_u64(&mut header, opt + 88, 0x100000);
    write_const_u64(&mut header, opt + 96, 0x1000);
    write_const_u32(&mut header, opt + 108, 16);
    write_const_u32(&mut header, opt + 112, 0x2000);
    write_const_u32(&mut header, opt + 116, RDATA_LEN as u32);

    write_const_slice(&mut header, 0x188, b".text\0\0\0");
    write_const_u32(&mut header, 0x188 + 12, 0x1000);
    write_const_u32(&mut header, 0x188 + 20, 0x200);
    write_const_u32(&mut header, 0x188 + 36, 0x6000_0020);

    write_const_slice(&mut header, 0x188 + 40, b".rdata\0\0");
    write_const_u32(&mut header, 0x188 + 40 + 8, RDATA_LEN as u32);
    write_const_u32(&mut header, 0x188 + 40 + 12, 0x2000);
    write_const_u32(&mut header, 0x188 + 40 + 16, RDATA_RAW_LEN as u32);
    write_const_u32(&mut header, 0x188 + 40 + 36, 0x4000_0040);
    header
};

const RDATA_TEMPLATE: [u8; RDATA_LEN] = {
    let mut rdata = [0u8; RDATA_LEN];
    write_const_u32(&mut rdata, 12, 0x2000 + STR_DLL as u32);
    write_const_u32(&mut rdata, 16, 1);
    write_const_u32(&mut rdata, 20, 2);
    write_const_u32(&mut rdata, 24, 2);
    write_const_u32(&mut rdata, 28, 0x2000 + 40);
    write_const_u32(&mut rdata, 32, 0x2000 + NAMES_OFF as u32);
    write_const_u32(&mut rdata, 36, 0x2000 + ORDINALS_OFF as u32);
    write_const_u32(&mut rdata, 44, 0x1000);
    write_const_u32(&mut rdata, NAMES_OFF, 0x2000 + STR_LNA as u32);
    write_const_u32(&mut rdata, NAMES_OFF + 4, 0x2000 + STR_MAKE as u32);
    write_const_u16(&mut rdata, ORDINALS_OFF, 0);
    write_const_u16(&mut rdata, ORDINALS_OFF + 2, 1);
    write_const_slice(&mut rdata, STR_LNA, NAME_LNA);
    write_const_slice(&mut rdata, STR_MAKE, NAME_MAKE);
    write_const_slice(&mut rdata, STR_DLL, DLL_NAME);
    rdata
};

pub fn emit_windows_internet_provider(code: &machine_code::WindowsInternetProviderCode) -> Vec<u8> {
    let make = &code.make_address.bytes;
    let host = &code.local_address.bytes;
    let text_len = make
        .len()
        .checked_add(host.len())
        .expect("windows internet provider .text length overflows");
    assert!(
        text_len <= 0x1000,
        "windows internet provider .text ({text_len} bytes) exceeds 0x1000-byte reservation before .rdata"
    );
    let text_rva_host = 0x1000 + u32::try_from(make.len()).expect("make body fits in a u32");
    let text_raw_len = image::align_to(text_len, 0x200);
    let rdata_file_off = 0x200 + text_raw_len;
    let mut image = vec![0u8; rdata_file_off + RDATA_RAW_LEN];

    image[..0x200].copy_from_slice(&HEADER_TEMPLATE);
    let text_len_u32 = u32::try_from(text_len).unwrap();
    let text_raw_u32 = u32::try_from(text_raw_len).unwrap();
    // Patch the four `.text`-size-dependent fields: OptionalHeader.SizeOfCode,
    // `.text` VirtualSize & SizeOfRawData, and `.rdata` PointerToRawData.
    put_u32(&mut image, 0x98 + 4, text_raw_u32);
    put_u32(&mut image, 0x188 + 8, text_len_u32);
    put_u32(&mut image, 0x188 + 16, text_raw_u32);
    put_u32(
        &mut image,
        0x188 + 40 + 20,
        u32::try_from(rdata_file_off).unwrap(),
    );

    // .text payload (0x200..0x200 + text_len).
    image[0x200..0x200 + make.len()].copy_from_slice(make);
    image[0x200 + make.len()..0x200 + text_len].copy_from_slice(host);

    // .rdata export directory (rdata_file_off..rdata_file_off + RDATA_LEN).
    let rdata = &mut image[rdata_file_off..rdata_file_off + RDATA_LEN];
    rdata.copy_from_slice(&RDATA_TEMPLATE);
    // Patch EAT slot 0 (`inet_lnaof`, sorted before `inet_makeaddr`) to its RVA right after `make`.
    put_u32(rdata, 40, text_rva_host);

    image
}

fn put_u32(bytes: &mut [u8], offset: usize, value: u32) {
    bytes[offset..offset + 4].copy_from_slice(&value.to_le_bytes());
}

#[cfg(test)]
mod tests;
