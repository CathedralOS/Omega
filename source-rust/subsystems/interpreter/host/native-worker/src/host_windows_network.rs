windows_provider! { WindowsNetworkOp {
"ws2_32" {
        WsaStartup => fn WSAStartup(w_version_requested: u16, lp_wsa_data: *mut u8) -> i32;
        WsaCleanup => fn WSACleanup() -> i32;
        WsaGetLastError => fn WSAGetLastError() -> i32;
        Socket => fn socket(af: i32, sock_type: i32, protocol: i32) -> usize;
        Connect => fn connect(s: usize, name: *const u8, namelen: i32) -> i32;
        Bind => fn bind(s: usize, name: *const u8, namelen: i32) -> i32;
        Listen => fn listen(s: usize, backlog: i32) -> i32;
        Accept => fn accept(s: usize, addr: *mut u8, addrlen: *mut i32) -> usize;
        GetSockName => fn getsockname(s: usize, name: *mut u8, namelen: *mut i32) -> i32;
        SetSockOpt => fn setsockopt(s: usize, level: i32, optname: i32, optval: *const u8, optlen: i32) -> i32;
        Send => fn send(s: usize, buf: *const u8, len: i32, flags: i32) -> i32;
        Recv => fn recv(s: usize, buf: *mut u8, len: i32, flags: i32) -> i32;
        SendTo => fn sendto(s: usize, buf: *const u8, len: i32, flags: i32, to: *const u8, tolen: i32)
        -> i32;
        RecvFrom => fn recvfrom(
            s: usize,
            buf: *mut u8,
            len: i32,
            flags: i32,
            from: *mut u8,
            fromlen: *mut i32,
        ) -> i32;
        Shutdown => fn shutdown(s: usize, how: i32) -> i32;
        CloseSocket => fn closesocket(s: usize) -> i32;
}
} }
// Validated Winsock2 (`ws2_32.dll`) host wrappers for `terminal-runtime`'s
// modeled Windows network import adapter.

// Winsock takes signed `i32` buffer lengths; reject negative or over-capacity
// values before passing Rust slice pointers across FFI.
#[cfg(any(windows, test))]
fn validate_winsock_length(
    length: i32,
    capacity: usize,
    error: &'static str,
) -> Result<(), &'static str> {
    if !usize::try_from(length).is_ok_and(|value| value <= capacity) {
        return Err(error);
    }
    Ok(())
}

#[cfg(windows)]
pub mod windows_network {
    use super::validate_winsock_length as validate_length;
    use super::{
        WSACleanup, WSAGetLastError, WSAStartup, accept, bind, closesocket, connect, getsockname,
        listen, recv, recvfrom, send, sendto, setsockopt, shutdown, socket,
    };

    fn socket_handle(socket_id: u64) -> Result<usize, &'static str> {
        usize::try_from(socket_id).map_err(|_| "socket handle exceeds usize")
    }

    pub fn wsa_startup(
        version_requested: u16,
        wsa_data: &mut [u8; crate::host_storage::WINSOCK_STARTUP],
    ) -> i32 {
        // SAFETY: `wsa_data` is a 512-byte writable buffer, larger than `WSADATA` (408 bytes on x64/arm64).
        unsafe { WSAStartup(version_requested, wsa_data.as_mut_ptr()) }
    }

    pub fn wsa_cleanup() -> i32 {
        // SAFETY: `WSACleanup` takes no pointer arguments.
        unsafe { WSACleanup() }
    }

    pub fn wsa_get_last_error() -> i32 {
        // SAFETY: `WSAGetLastError` takes no pointer arguments.
        unsafe { WSAGetLastError() }
    }

    pub fn open_socket(af: i32, sock_type: i32, protocol: i32) -> u64 {
        // SAFETY: `socket` takes only scalar arguments.
        unsafe { socket(af, sock_type, protocol) as u64 }
    }

    pub fn connect_socket(
        socket_id: u64,
        address: &[u8; crate::host_storage::SOCKET_ADDRESS],
        addrlen: i32,
    ) -> Result<i32, &'static str> {
        let socket_value = socket_handle(socket_id)?;
        validate_length(
            addrlen,
            address.len(),
            "connect addrlen exceeds 28-byte buffer",
        )?;
        // SAFETY: `addr` is readable for at least `addrlen` bytes.
        Ok(unsafe { connect(socket_value, address.as_ptr(), addrlen) })
    }

    pub fn bind_socket(
        socket_id: u64,
        address: &[u8; crate::host_storage::SOCKET_ADDRESS],
        addrlen: i32,
    ) -> Result<i32, &'static str> {
        let socket_value = socket_handle(socket_id)?;
        validate_length(
            addrlen,
            address.len(),
            "bind addrlen exceeds 28-byte buffer",
        )?;
        // SAFETY: `addr` is readable for at least `addrlen` bytes.
        Ok(unsafe { bind(socket_value, address.as_ptr(), addrlen) })
    }

    pub fn listen_socket(socket_id: u64, backlog: i32) -> Result<i32, &'static str> {
        let socket_value = socket_handle(socket_id)?;
        // SAFETY: `listen` takes only scalar arguments.
        Ok(unsafe { listen(socket_value, backlog) })
    }

    pub fn accept_socket(
        socket_id: u64,
        address: &mut [u8; crate::host_storage::SOCKET_ADDRESS],
        addrlen: &mut i32,
    ) -> Result<u64, &'static str> {
        let socket_value = socket_handle(socket_id)?;
        validate_length(
            *addrlen,
            address.len(),
            "accept addrlen exceeds 28-byte buffer",
        )?;
        // SAFETY: `addr` is writable for `*addrlen` bytes and `addrlen` is a valid mutable `i32`.
        Ok(unsafe { accept(socket_value, address.as_mut_ptr(), addrlen as *mut i32) as u64 })
    }

    pub fn get_sock_name(
        socket_id: u64,
        address: &mut [u8; crate::host_storage::SOCKET_ADDRESS],
        addrlen: &mut i32,
    ) -> Result<i32, &'static str> {
        let socket_value = socket_handle(socket_id)?;
        validate_length(
            *addrlen,
            address.len(),
            "getsockname addrlen exceeds 28-byte buffer",
        )?;
        // SAFETY: `addr` is writable for `*addrlen` bytes and `addrlen` is a valid mutable `i32`.
        Ok(unsafe { getsockname(socket_value, address.as_mut_ptr(), addrlen as *mut i32) })
    }

    pub fn set_sock_opt(
        socket_id: u64,
        level: i32,
        option_name: i32,
        option_value: &[u8; crate::host_storage::SOCKET_INTEGER],
        option_length: i32,
    ) -> Result<i32, &'static str> {
        let socket_value = socket_handle(socket_id)?;
        validate_length(
            option_length,
            option_value.len(),
            "setsockopt optlen exceeds 4-byte buffer",
        )?;
        // SAFETY: `optval` is readable for at least `option_length` bytes.
        Ok(unsafe {
            setsockopt(
                socket_value,
                level,
                option_name,
                option_value.as_ptr(),
                option_length,
            )
        })
    }

    pub fn send_bytes(
        socket_id: u64,
        buffer: &[u8],
        byte_length: i32,
        flags: i32,
    ) -> Result<i32, &'static str> {
        let socket_value = socket_handle(socket_id)?;
        validate_length(
            byte_length,
            buffer.len(),
            "send len exceeds buffer capacity",
        )?;
        // SAFETY: `buf` is readable for at least `len` bytes.
        Ok(unsafe { send(socket_value, buffer.as_ptr(), byte_length, flags) })
    }

    pub fn recv_bytes(
        socket_id: u64,
        buffer: &mut [u8],
        byte_length: i32,
        flags: i32,
    ) -> Result<i32, &'static str> {
        let socket_value = socket_handle(socket_id)?;
        validate_length(
            byte_length,
            buffer.len(),
            "recv len exceeds buffer capacity",
        )?;
        // SAFETY: `buf` is writable for at least `len` bytes.
        Ok(unsafe { recv(socket_value, buffer.as_mut_ptr(), byte_length, flags) })
    }

    pub fn send_to(
        socket_id: u64,
        buffer: &[u8],
        byte_length: i32,
        flags: i32,
        to: &[u8; crate::host_storage::SOCKET_ADDRESS],
        tolen: i32,
    ) -> Result<i32, &'static str> {
        let socket_value = socket_handle(socket_id)?;
        validate_length(
            byte_length,
            buffer.len(),
            "sendto len exceeds buffer capacity",
        )?;
        validate_length(tolen, to.len(), "sendto tolen exceeds 28-byte buffer")?;
        // SAFETY: `buf` is readable for `len` bytes and `to` is readable for `tolen` bytes.
        Ok(unsafe {
            sendto(
                socket_value,
                buffer.as_ptr(),
                byte_length,
                flags,
                to.as_ptr(),
                tolen,
            )
        })
    }

    pub fn recv_from(
        socket_id: u64,
        buffer: &mut [u8],
        byte_length: i32,
        flags: i32,
        from: &mut [u8; crate::host_storage::SOCKET_ADDRESS],
        fromlen: &mut i32,
    ) -> Result<i32, &'static str> {
        let socket_value = socket_handle(socket_id)?;
        validate_length(
            byte_length,
            buffer.len(),
            "recvfrom len exceeds buffer capacity",
        )?;
        validate_length(
            *fromlen,
            from.len(),
            "recvfrom fromlen exceeds 28-byte buffer",
        )?;
        // SAFETY: `buf` is writable for `len` bytes, `from` for `*fromlen` bytes, and `fromlen` is a valid mutable `i32`.
        Ok(unsafe {
            recvfrom(
                socket_value,
                buffer.as_mut_ptr(),
                byte_length,
                flags,
                from.as_mut_ptr(),
                fromlen as *mut i32,
            )
        })
    }

    pub fn shutdown_socket(socket_id: u64, how: i32) -> Result<i32, &'static str> {
        let socket_value = socket_handle(socket_id)?;
        // SAFETY: `shutdown` takes only scalar arguments.
        Ok(unsafe { shutdown(socket_value, how) })
    }

    pub fn close_socket(socket_id: u64) -> Result<i32, &'static str> {
        let socket_value = socket_handle(socket_id)?;
        // SAFETY: `closesocket` takes only scalar arguments.
        Ok(unsafe { closesocket(socket_value) })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn winsock_length_validation_enforces_nonnegative_capacity() {
        assert!(validate_winsock_length(0, 28, "err").is_ok());
        assert!(validate_winsock_length(16, 28, "err").is_ok());
        assert!(validate_winsock_length(28, 28, "err").is_ok());
        assert!(validate_winsock_length(-1, 28, "err").is_err());
        assert!(validate_winsock_length(29, 28, "err").is_err());
        assert!(validate_winsock_length(5, 4, "err").is_err());
    }
}
