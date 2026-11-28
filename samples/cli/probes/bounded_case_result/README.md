# First byte as a case value

The sample lends the two-byte UTF-8 array `OK` to a machine that returns either an empty case or a byte payload. The entry checks that the returned case carries 79, the byte for `O`. A missing or different byte traps.
