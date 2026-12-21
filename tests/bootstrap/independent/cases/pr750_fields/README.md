# Indexed field capacity

The twins differ by one comparison. The valid guard keeps the payload index
inside the two-byte record field. Allowing equality must refuse at the start
of `machine read`, source-arena byte 112.

To cross the old record limit without checking in 16,384 repeated fields,
run the following commands in Bash at the repository root. Set `constructor`
to the native `subject.elf` produced by the omega-constructor route.
The fixture loader places `main.omg` first. The extra records bring the
total to 16,385 record fields plus one case payload. The last record field
must have its own layout and extent metadata.

```bash
suite=tests/bootstrap/independent/cases/pr750_fields
trial=$(mktemp -d build/pr750.XXXXXX)
mkdir -p "$trial"/cases/pr750_payload_{ok,bad}
cp "$suite/cases.tsv" "$trial/cases/"
cp "$suite/pr750_payload_ok.omg" "$trial/cases/pr750_payload_ok/main.omg"
cp "$suite/pr750_payload_bad.omg" "$trial/cases/pr750_payload_bad/main.omg"
fields=$(printf 'field%d:u8;' {0..255})
printf "data Block%d{$fields}\n" {0..63} |
    split -l 1 --additional-suffix=.omg - "$trial/cases/pr750_payload_ok/block"
cp "$trial"/cases/pr750_payload_ok/block*.omg "$trial/cases/pr750_payload_bad/"
timeout 300 python3 tests/bootstrap/independent/cases/compiler_cases.py \
    "$trial/cases" "$constructor" "$trial/results" --seconds 130 </dev/null
```
