'use strict';

/*
 * Support tests for `src/formatter.js` and `src/extension.js`'s formatting
 * providers: covers indentation, operator/cast spacing, contract clauses,
 * comments, range formatting, and idempotency across `source/library`.
 */

const test = require('node:test');
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const { formatDocument, formatLineRange } = require('../src/formatter');
const { loadExtension } = require('./fake-vscode');

test('indents nested blocks and normalizes operator spacing', () => {
  const input = [
    'public   machine   add(a:u64,b:u64)->u64{',
    'let   x:u64=a+b;',
    'let y:u64=x+%1u64;',
    'if(y>10){',
    'return y-1u64;',
    '}',
    'y',
    '}',
  ].join('\n');

  const expected = [
    'public machine add(a: u64, b: u64) -> u64 {',
    '    let x: u64 = a + b;',
    '    let y: u64 = x +% 1u64;',
    '    if (y > 10) {',
    '        return y - 1u64;',
    '    }',
    '    y',
    '}',
    '',
  ].join('\n');

  assert.equal(formatDocument(input), expected);
  assert.equal(formatDocument(expected), expected);
});

test('preserves use paths, import aliases, lifetimes, borrows and generics', () => {
  const input = [
    'use   {omega}/language/core/memory/region.omg   as   range;',
    'use   main.omg   as   backing;',
    '',
    'public data   ActivationClaim   [linear];',
    'public data   VecCell   {value:u32;}',
    'public data   Empty   {}',
    'public machine with_alias<\'storage>(desc:@mutable   Dependency<\'storage>,alias:@\'storage   [u8])->@|range|::Region{',
    'let   v:u64=|integer|::max::<u64>();',
    'let   s:@[u8]=items[1..];',
    'let   neg:i64=-1i64;',
    'let   inv:bool8=!flag;',
    'let   shifted:u64=v>>%2u64;',
    'let   nested:Vec<Option<u64>>=empty;',
    'let   raw:u64=path as - |paths|::Path;',
    '}',
  ].join('\n');

  const expected = [
    'use {omega}/language/core/memory/region.omg as range;',
    'use main.omg as backing;',
    '',
    'public data ActivationClaim [linear];',
    'public data VecCell { value: u32; }',
    'public data Empty {}',
    'public machine with_alias<\'storage>(desc: @mutable Dependency<\'storage>, alias: @\'storage [u8]) -> @|range|::Region {',
    '    let v: u64 = |integer|::max::<u64>();',
    '    let s: @[u8] = items[1..];',
    '    let neg: i64 = -1i64;',
    '    let inv: bool8 = !flag;',
    '    let shifted: u64 = v >>% 2u64;',
    '    let nested: Vec<Option<u64>> = empty;',
    '    let raw: u64 = path as - |paths|::Path;',
    '}',
    '',
  ].join('\n');

  assert.equal(formatDocument(input), expected);
  assert.equal(formatDocument(expected), expected);
});

test('formats postfix as-casts and operator declarations per the spec', () => {
  const input = [
    'public machine + Km::add_wrapping(',
    'left: i32 in Km & Wrapping, right: i32 in Km & Wrapping',
    ') -> i32 in Km & Wrapping {',
    '((left as - Km - Wrapping) +% (right as -Km -Wrapping)) as + Km + Wrapping',
    '}',
    '',
    'machine [] read<Element [copy]>(items: @[Element], index: u64) -> Element',
    'requires index < items.length;',
    '',
    'machine casts(x: u32, a: bool8, b: bool8) {',
    'let w: u32 in Wrapping = x as + Wrapping;',
    'let k: u32 in Km = x as u32 + Km - Old = Kept;',
    'let d: u64 in |units|::u64::Distance = sum as + |units|::u64::Distance;',
    'let c: u32 = a + !b;',
    '}',
  ].join('\n');

  const expected = [
    'public machine + Km::add_wrapping(',
    '    left: i32 in Km & Wrapping, right: i32 in Km & Wrapping',
    ') -> i32 in Km & Wrapping {',
    '    ((left as -Km -Wrapping) +% (right as -Km -Wrapping)) as +Km +Wrapping',
    '}',
    '',
    'machine [] read<Element [copy]>(items: @[Element], index: u64) -> Element',
    '    requires index < items.length;',
    '',
    'machine casts(x: u32, a: bool8, b: bool8) {',
    '    let w: u32 in Wrapping = x as +Wrapping;',
    '    let k: u32 in Km = x as u32 +Km -Old =Kept;',
    '    let d: u64 in |units|::u64::Distance = sum as + |units|::u64::Distance;',
    '    let c: u32 = a + !b;',
    '}',
    '',
  ].join('\n');

  assert.equal(formatDocument(input), expected);
  assert.equal(formatDocument(expected), expected);
});

test('aligns contract clauses and indents continuation lines', () => {
  const input = [
    'boundary trait ArrayAccess {',
    '  machine index<T, const N: u64>(items: @[T; N], index: u64) -> T',
    '    reaches none',
    '  requires',
    '  index < items.length',
    '    crashes none;',
    '}',
    '',
    'public machine push<Role>(vec: Vec, value: u32) -> Vec',
    '  requires vec.length < vec.capacity',
    '  ensures result.length == vec.length + 1,',
    '  result.capacity == vec.capacity',
    '  crashes Trap',
    '{',
    'vec',
    '}',
  ].join('\n');

  const expected = [
    'boundary trait ArrayAccess {',
    '    machine index<T, const N: u64>(items: @[T; N], index: u64) -> T',
    '        reaches none',
    '        requires',
    '            index < items.length',
    '        crashes none;',
    '}',
    '',
    'public machine push<Role>(vec: Vec, value: u32) -> Vec',
    '    requires vec.length < vec.capacity',
    '    ensures result.length == vec.length + 1,',
    '        result.capacity == vec.capacity',
    '    crashes Trap',
    '{',
    '    vec',
    '}',
    '',
  ].join('\n');

  assert.equal(formatDocument(input), expected);
  assert.equal(formatDocument(expected), expected);
});

test('preserves line comments, nested block comments and collapses extra blank lines', () => {
  const input = [
    '',
    '',
    '// Top comment   ',
    '/* outer /* inner */ outer */',
    'machine foo() {',
    '  /* multi',
    '   * line',
    '   */',
    '  let x:u64=1;   // inline   ',
    '',
    '',
    '',
    '  x',
    '}',
    '',
    '',
  ].join('\n');

  const expected = [
    '// Top comment',
    '/* outer /* inner */ outer */',
    'machine foo() {',
    '    /* multi',
    '     * line',
    '     */',
    '    let x: u64 = 1; // inline',
    '',
    '    x',
    '}',
    '',
  ].join('\n');

  assert.equal(formatDocument(input), expected);
  assert.equal(formatDocument(expected), expected);
});

test('respects tabSize and insertSpaces, and normalizes CRLF to canonical LF', () => {
  const input = 'machine f() {\r\nlet x:u64=1;\r\n}\r\n';
  assert.equal(formatDocument(input, { tabSize: 2, insertSpaces: true }), 'machine f() {\n  let x: u64 = 1;\n}\n');
  assert.equal(formatDocument(input, { tabSize: 4, insertSpaces: false }), 'machine f() {\n\tlet x: u64 = 1;\n}\n');
});

test('formats a selected line range using surrounding indentation context', () => {
  const input = [
    'machine f() {',
    '  let a:u64=1;',
    'let b:u64=2+3;',
    '  let c:u64=4;',
    '}',
    '',
  ].join('\n');

  assert.equal(formatLineRange(input, 2, 2), '    let b: u64 = 2 + 3;');
});

test('VS Code document and range formatting providers work via extension activation', async () => {
  const workspace = loadExtension([path.resolve(__dirname, '..')]);
  const messy = 'machine f(){\nlet x:u64=1+2;\n}\n';
  const clean = 'machine f() {\n    let x: u64 = 1 + 2;\n}\n';
  assert.equal(await workspace.format(messy), clean);
  assert.equal(await workspace.format(clean), clean);
  assert.equal(await workspace.format('machine f() {\r\n    let x: u64 = 1 + 2;\r\n}\r\n'), clean);
  assert.equal(
    workspace.formatRange('machine f() {\nlet a:u64=1;\nlet b:u64=2;\n}\n', 2, 2),
    'machine f() {\nlet a:u64=1;\n    let b: u64 = 2;\n}\n',
  );
});

test('formatting is idempotent across every bundled library .omg file', () => {
  const libraryDir = path.resolve(__dirname, '../../../source/library');
  if (!fs.existsSync(libraryDir)) return;
  const files = [];
  const walk = (dir) => {
    for (const entry of fs.readdirSync(dir, { withFileTypes: true })) {
      const full = path.join(dir, entry.name);
      if (entry.isDirectory()) walk(full);
      else if (entry.name.endsWith('.omg')) files.push(full);
    }
  };
  walk(libraryDir);
  assert.ok(files.length > 0, 'expected bundled library .omg files');
  for (const file of files) {
    const source = fs.readFileSync(file, 'utf8');
    const once = formatDocument(source);
    const twice = formatDocument(once);
    assert.equal(twice, once, `formatter was not idempotent on ${file}`);
  }
});

test('keeps ? attached on effect clauses and aligns satisfies/crashes?/blocks? clauses', () => {
  const input = [
    'public machine run_case(',
    'x: u32',
    ')',
    'satisfies Suite::run',
    'blocks ?',
    'terminates ?',
    'crashes ? Trap {',
    'blocks ? helper(x);',
    'assert_true(true);',
    '}',
  ].join('\n');

  const expected = [
    'public machine run_case(',
    '    x: u32',
    ')',
    '    satisfies Suite::run',
    '    blocks?',
    '    terminates?',
    '    crashes? Trap {',
    '    blocks? helper(x);',
    '    assert_true(true);',
    '}',
    '',
  ].join('\n');

  assert.equal(formatDocument(input), expected);
  assert.equal(formatDocument(expected), expected);
});

test('preserves move spacing and indents multiline access and stack clauses', () => {
  const input = [
    'public data Handle [linear]',
    'access',
    'HandlePolicy;',
    '',
    'public machine transfer(erased count: u64, handle: Handle) -> Handle',
    'stack 1024 bytes',
    'reaches none',
    '{',
    'let next: Handle = move (handle);',
    'move next',
    '}',
  ].join('\n');

  const expected = [
    'public data Handle [linear]',
    '    access',
    '        HandlePolicy;',
    '',
    'public machine transfer(erased count: u64, handle: Handle) -> Handle',
    '    stack 1024 bytes',
    '    reaches none',
    '{',
    '    let next: Handle = move (handle);',
    '    move next',
    '}',
    '',
  ].join('\n');

  assert.equal(formatDocument(input), expected);
  assert.equal(formatDocument(expected), expected);
});

test('TextMate grammar is valid JSON with working contextual keyword rules', () => {
  const grammarPath = path.resolve(__dirname, '../syntaxes/omega.tmLanguage.json');
  const grammar = JSON.parse(fs.readFileSync(grammarPath, 'utf8'));
  const patterns = [];
  const collect = (node) => {
    if (!node || typeof node !== 'object') return;
    if (typeof node.match === 'string') patterns.push(node.match);
    if (typeof node.begin === 'string') patterns.push(node.begin);
    if (typeof node.end === 'string') patterns.push(node.end);
    for (const value of Object.values(node)) collect(value);
  };
  collect(grammar);
  for (const source of patterns) {
    assert.doesNotThrow(() => new RegExp(source), `invalid regex in grammar: ${source}`);
  }
  const control = new RegExp(grammar.repository.keywords.patterns.find((p) => p.name === 'keyword.control.omega').match);
  assert.ok(control.test('move handle'));
  assert.ok(control.test('move (handle)'));
  assert.ok(!control.test('move(handle)'));
  const contract = new RegExp(grammar.repository.keywords.patterns.find((p) => p.name === 'keyword.other.contract.omega').match);
  assert.ok(contract.test('access Policy'));
  assert.ok(!contract.test('access: u64'));
  const stackRule = new RegExp(grammar.repository['clause-values'].patterns[1].match);
  assert.ok(stackRule.test('stack 1024 bytes'));
  assert.ok(!stackRule.test('let stack: u64 = bytes;'));
  const utf16Rule = new RegExp(grammar.repository.keywords.patterns.find((p) => p.match && p.match.includes('utf16')).match);
  assert.ok(utf16Rule.test('utf16 "hello"'));
  assert.ok(!utf16Rule.test('|utf16|::to_utf8'));
});
