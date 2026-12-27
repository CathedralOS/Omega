'use strict';

/*
 * Support formatter for `extension.js`: lexes Omega source and normalizes
 * indentation, operator spacing, trailing whitespace, and blank-line runs
 * while preserving comments, strings, and line-break choices, with no VS Code
 * dependency so tests can run it on plain strings.
 */

const INDENT_CONTINUATION_KEYWORDS = new Set([
  'access', 'satisfies', 'requires', 'ensures', 'reaches', 'invokes', 'crashes',
  'blocks', 'suspends', 'terminates', 'stack', 'same_stack', 'registers', 'clobbers',
  'outcomes', 'selectors', 'invariant', 'preserves', 'where',
]);

const CONTROL_PARENTHESIS_KEYWORDS = new Set([
  'as', 'crashes', 'else', 'ensures', 'if', 'in', 'invariant', 'match', 'move',
  'preserves', 'reaches', 'requires', 'return', 'terminates', 'transition',
  'when', 'while',
]);

const SPACE_BEFORE_BRACKET_KEYWORDS = new Set([
  'as', 'else', 'ensures', 'if', 'in', 'invariant', 'let', 'machine', 'match', 'move', 'mutable',
  'preserves', 'reaches', 'requires', 'return', 'satisfies', 'terminates',
  'transition', 'when', 'where', 'while', 'crashes',
]);

const DECLARATION_HEADER_KEYWORDS = new Set([
  'machine', 'state', 'data', 'trait', 'struct', 'domain', 'proposition',
  'measure', 'capability',
]);

const ATTRIBUTE_OWNER_KEYWORDS = new Set(['data', 'struct']);

const UNARY_PRECEDING_KEYWORDS = new Set([
  'as', 'by', 'case', 'crashes', 'else', 'ensures', 'if', 'in', 'invariant',
  'let', 'match', 'move', 'preserves', 'reaches', 'requires', 'return', 'satisfies',
  'terminates', 'transition', 'when', 'where', 'while',
]);

// @Volatile: longest-match punctuation table; keep in sync with
// source-rust/subsystems/compiler/source-to-psi/representations/tokens/lexemes/punctuation.rs.
const MULTI_CHARACTER_PUNCTUATION = [
  '<<%', '<<|', '<<!', '..=',
  '+%', '+|', '+!', '+=',
  '-%', '-|', '-!', '->', '-=',
  '*%', '*|', '*!', '*=',
  '/%', '/|', '/!', '/=',
  '%%', '%|', '%!', '%=',
  '<<', '<=', '>=', '==', '!=', '&&', '||', '::', '..',
];

const BINARY_OPERATORS = new Set([
  '+', '+%', '+|', '+!', '+=',
  '-', '-%', '-|', '-!', '-=',
  '*', '*%', '*|', '*!', '*=',
  '/', '/%', '/|', '/!', '/=',
  '%', '%%', '%|', '%!', '%=',
  '<<', '<<%', '<<|', '<<!',
  '>>', '>>%', '>>|', '>>!',
  '=', '==', '!=', '<', '>', '<=', '>=',
  '&&', '||', '&', '|', '^', '->',
]);

const CONTINUATION_ENDING_PUNCTUATION = new Set([
  ',', '=', '+=', '-=', '*=', '/=', '%=', '->',
  '+', '+%', '+|', '+!', '-', '-%', '-|', '-!',
  '*', '*%', '*|', '*!', '/', '/%', '/|', '/!',
  '%', '%%', '%|', '%!', '<<', '<<%', '<<|', '<<!',
  '>>', '>>%', '>>|', '>>!',
  '==', '!=', '<', '>', '<=', '>=', '&&', '||', '&', '|', '^',
]);

const IDENTIFIER_START = /[A-Za-z_]/;
const IDENTIFIER_PART = /[A-Za-z_0-9]/;
const DIGIT = /[0-9]/;

function isWordStart(character) {
  return character !== undefined && IDENTIFIER_START.test(character);
}

function isWordPart(character) {
  return character !== undefined && IDENTIFIER_PART.test(character);
}

function isDigit(character) {
  return character !== undefined && DIGIT.test(character);
}

// Lexes Omega source into a flat stream of tokens including newlines and comments.
// Horizontal whitespace is omitted so the formatter can emit canonical spacing.
function tokenize(text) {
  const tokens = [];
  let index = 0;
  const length = text.length;
  let expectingUsePath = false;

  while (index < length) {
    const character = text[index];
    const nextCharacter = text[index + 1];

    // Newlines
    if (character === '\r' || character === '\n') {
      const start = index;
      if (character === '\r' && nextCharacter === '\n') index += 2;
      else index += 1;
      tokens.push({ kind: 'newline', text: text.slice(start, index), start, end: index });
      continue;
    }

    // Horizontal whitespace
    if (character === ' ' || character === '\t') {
      index += 1;
      while (index < length && (text[index] === ' ' || text[index] === '\t')) index += 1;
      continue;
    }

    // Line comments (`//` and `///`)
    if (character === '/' && nextCharacter === '/') {
      const start = index;
      index += 2;
      while (index < length && text[index] !== '\n' && text[index] !== '\r') index += 1;
      const commentText = text.slice(start, index).replace(/[ \t]+$/, '');
      tokens.push({ kind: 'lineComment', text: commentText, start, end: index });
      continue;
    }

    // Nested block comments (`/* ... /* ... */ ... */`)
    if (character === '/' && nextCharacter === '*') {
      const start = index;
      let depth = 0;
      while (index < length) {
        if (text[index] === '/' && text[index + 1] === '*') {
          depth += 1;
          index += 2;
        } else if (text[index] === '*' && text[index + 1] === '/') {
          depth -= 1;
          index += 2;
          if (depth === 0) break;
        } else {
          index += 1;
        }
      }
      tokens.push({ kind: 'blockComment', text: text.slice(start, index), start, end: index });
      continue;
    }

    // `use <path> [as <alias>];` path token so `{omega}/language/core/x.omg`
    // is never split around `{`, `}`, `/` or `.`.
    if (expectingUsePath) {
      expectingUsePath = false;
      const start = index;
      while (
        index < length &&
        text[index] !== ' ' &&
        text[index] !== '\t' &&
        text[index] !== '\r' &&
        text[index] !== '\n' &&
        text[index] !== ';'
      ) {
        index += 1;
      }
      if (index > start) {
        tokens.push({ kind: 'usePath', text: text.slice(start, index), start, end: index });
        continue;
      }
    }

    // String literals
    if (character === '"') {
      const start = index;
      index += 1;
      while (index < length && text[index] !== '"' && text[index] !== '\n' && text[index] !== '\r') {
        if (text[index] === '\\' && index + 1 < length && text[index + 1] !== '\n' && text[index + 1] !== '\r') {
          index += 2;
        } else {
          index += 1;
        }
      }
      if (index < length && text[index] === '"') index += 1;
      tokens.push({ kind: 'string', text: text.slice(start, index), start, end: index });
      continue;
    }

    // Lifetimes (`'a`, `'storage`)
    if (character === "'" && isWordStart(nextCharacter)) {
      const start = index;
      index += 2;
      while (index < length && isWordPart(text[index])) index += 1;
      tokens.push({ kind: 'lifetime', text: text.slice(start, index), start, end: index });
      continue;
    }

    // Import alias (`|alias|` immediately followed by `::`)
    if (character === '|' && nextCharacter !== '|' && isWordStart(nextCharacter)) {
      let aliasEnd = index + 2;
      while (aliasEnd < length && isWordPart(text[aliasEnd])) aliasEnd += 1;
      if (text[aliasEnd] === '|' && text[aliasEnd + 1] === ':' && text[aliasEnd + 2] === ':') {
        const start = index;
        index = aliasEnd + 1;
        tokens.push({ kind: 'alias', text: text.slice(start, index), start, end: index });
        continue;
      }
    }

    // Numeric literals (hex, binary, octal, decimal, floats, type suffixes)
    if (isDigit(character)) {
      const start = index;
      if (
        character === '0' &&
        (nextCharacter === 'x' || nextCharacter === 'X' ||
          nextCharacter === 'b' || nextCharacter === 'B' ||
          nextCharacter === 'o' || nextCharacter === 'O')
      ) {
        index += 2;
        while (index < length && /[0-9A-Fa-f_]/.test(text[index])) index += 1;
      } else {
        index += 1;
        while (index < length && /[0-9_]/.test(text[index])) index += 1;
        // Decimal fraction only when `.` is not `..` and followed by a digit.
        if (text[index] === '.' && text[index + 1] !== '.' && isDigit(text[index + 1])) {
          index += 1;
          while (index < length && /[0-9_]/.test(text[index])) index += 1;
        }
        // Exponent (`e10`, `e-3`, `E+2`)
        if (
          (text[index] === 'e' || text[index] === 'E') &&
          (isDigit(text[index + 1]) ||
            ((text[index + 1] === '+' || text[index + 1] === '-') && isDigit(text[index + 2])))
        ) {
          index += 1;
          if (text[index] === '+' || text[index] === '-') index += 1;
          while (index < length && /[0-9_]/.test(text[index])) index += 1;
        }
      }
      // Optional type suffix (`u64`, `i32`, `f64`, etc.)
      if (isWordStart(text[index])) {
        while (index < length && isWordPart(text[index])) index += 1;
      }
      tokens.push({ kind: 'number', text: text.slice(start, index), start, end: index });
      continue;
    }

    // Identifiers and keywords
    if (isWordStart(character)) {
      const start = index;
      index += 1;
      while (index < length && isWordPart(text[index])) index += 1;
      const word = text.slice(start, index);
      const precedingToken = previousCodeToken(tokens);
      if (
        word === 'use' &&
        (!precedingToken || precedingToken.text === ';' || precedingToken.text === '{' || precedingToken.text === '}')
      ) {
        expectingUsePath = true;
      }
      tokens.push({ kind: 'word', text: word, start, end: index });
      continue;
    }

    // Multi-character punctuation
    let matchedPunctuation = '';
    for (const candidate of MULTI_CHARACTER_PUNCTUATION) {
      if (text.startsWith(candidate, index)) {
        matchedPunctuation = candidate;
        break;
      }
    }
    if (matchedPunctuation) {
      const start = index;
      index += matchedPunctuation.length;
      tokens.push({ kind: 'punct', text: matchedPunctuation, start, end: index });
      continue;
    }

    // Single-character punctuation or unknown symbol
    const start = index;
    index += 1;
    tokens.push({ kind: 'punct', text: character, start, end: index });
  }

  return tokens;
}

function previousCodeToken(tokens) {
  for (let tokenIndex = tokens.length - 1; tokenIndex >= 0; tokenIndex -= 1) {
    const kind = tokens[tokenIndex].kind;
    if (kind !== 'newline' && kind !== 'lineComment' && kind !== 'blockComment') {
      return tokens[tokenIndex];
    }
  }
  return null;
}

// Annotates tokens with structural roles needed for spacing:
// - `genericOpen` / `genericClose` on `<` and `>` that delimit type/const parameters
// - merges touching `>` `>` (plus optional `%`/`|`/`!`) into right-shift tokens
//   when NOT closing a generic list
// - `unary` on `-` when used as unary negation
// - `attrOpen` on `[` when it opens a declaration attribute (`data Foo [linear];`)
function classifyTokens(rawTokens) {
  // Pre-pass: split `>=` into `>` + `=` when `>=` immediately closes a generic
  // argument list (e.g. `Vec<Option<u64>>=empty`).
  const expandedTokens = expandGenericTrailingEquals(rawTokens);

  // First pass: identify generic `<` and `>` pairs on non-comment/newline code indices.
  const codeIndices = [];
  for (let expandedTokenIndex = 0; expandedTokenIndex < expandedTokens.length; expandedTokenIndex += 1) {
    const tokenKind = expandedTokens[expandedTokenIndex].kind;
    if (tokenKind !== 'newline' && tokenKind !== 'lineComment' && tokenKind !== 'blockComment') {
      codeIndices.push(expandedTokenIndex);
    }
  }

  const genericOpen = new Set();
  const genericClose = new Set();

  for (let codeTokenIndex = 0; codeTokenIndex < codeIndices.length; codeTokenIndex += 1) {
    const expandedTokenIndex = codeIndices[codeTokenIndex];
    const expandedToken = expandedTokens[expandedTokenIndex];
    if (expandedToken.kind !== 'punct' || expandedToken.text !== '<') continue;

    const previousToken = codeTokenIndex > 0 ? expandedTokens[codeIndices[codeTokenIndex - 1]] : null;
    const tokenBeforePrevious = codeTokenIndex > 1 ? expandedTokens[codeIndices[codeTokenIndex - 2]] : null;
    if (!couldOpenGeneric(previousToken, tokenBeforePrevious, expandedTokens, codeIndices, codeTokenIndex)) continue;

    const closingCodeTokenIndex = findMatchingGenericClose(expandedTokens, codeIndices, codeTokenIndex);
    if (closingCodeTokenIndex >= 0) {
      genericOpen.add(expandedTokenIndex);
      genericClose.add(codeIndices[closingCodeTokenIndex]);
    }
  }

  // Second pass: copy tokens, merging touching right-shift operators when outside generics.
  const tokens = [];
  let expandedTokenIndex = 0;
  while (expandedTokenIndex < expandedTokens.length) {
    const expandedToken = expandedTokens[expandedTokenIndex];
    if (
      expandedToken.kind === 'punct' &&
      expandedToken.text === '>' &&
      !genericClose.has(expandedTokenIndex) &&
      expandedTokenIndex + 1 < expandedTokens.length &&
      expandedTokens[expandedTokenIndex + 1].kind === 'punct' &&
      expandedTokens[expandedTokenIndex + 1].text === '>' &&
      !genericClose.has(expandedTokenIndex + 1) &&
      expandedToken.end === expandedTokens[expandedTokenIndex + 1].start
    ) {
      // Check for policy suffix `%`, `|`, `!` touching the second `>`
      const policySuffix = expandedTokens[expandedTokenIndex + 2];
      if (
        policySuffix &&
        policySuffix.kind === 'punct' &&
        (policySuffix.text === '%' || policySuffix.text === '|' || policySuffix.text === '!') &&
        expandedTokens[expandedTokenIndex + 1].end === policySuffix.start
      ) {
        tokens.push({
          kind: 'punct',
          text: '>>' + policySuffix.text,
          start: expandedToken.start,
          end: policySuffix.end,
        });
        expandedTokenIndex += 3;
        continue;
      }
      tokens.push({
        kind: 'punct',
        text: '>>',
        start: expandedToken.start,
        end: expandedTokens[expandedTokenIndex + 1].end,
      });
      expandedTokenIndex += 2;
      continue;
    }

    const classifiedToken = { ...expandedToken };
    if (genericOpen.has(expandedTokenIndex)) classifiedToken.role = 'genericOpen';
    else if (genericClose.has(expandedTokenIndex)) classifiedToken.role = 'genericClose';
    tokens.push(classifiedToken);
    expandedTokenIndex += 1;
  }

  // Third pass: mark unary `-`, declaration/generic parameter attributes (`[copy]`,
  // `[linear]`), and postfix `as` cast entry signs (`+Wrapping`, `-Km`, `=Valid`).
  let previousToken = null;
  let tokenBeforePrevious = null;
  let genericDepth = 0;
  for (let tokenIndex = 0; tokenIndex < tokens.length; tokenIndex += 1) {
    const token = tokens[tokenIndex];
    if (token.kind === 'newline' || token.kind === 'lineComment' || token.kind === 'blockComment') {
      continue;
    }
    if (token.role === 'genericOpen') {
      genericDepth += 1;
    } else if (token.role === 'genericClose') {
      genericDepth = Math.max(0, genericDepth - 1);
    } else if (token.kind === 'punct' && token.text === '-') {
      if (isUnaryContext(previousToken)) {
        token.role = 'unary';
      }
    } else if (token.kind === 'punct' && token.text === '[') {
      if (
        (genericDepth > 0 && previousToken && previousToken.kind === 'word') ||
        (previousToken &&
          previousToken.kind === 'word' &&
          tokenBeforePrevious &&
          tokenBeforePrevious.kind === 'word' &&
          ATTRIBUTE_OWNER_KEYWORDS.has(tokenBeforePrevious.text))
      ) {
        token.role = 'attrOpen';
      }
    }
    tokenBeforePrevious = previousToken;
    previousToken = token;
  }

  markCastEntrySigns(tokens);

  return tokens;
}

// Marks `+`, `-`, and `=` tokens that introduce domain entries in a postfix
// `as` cast (wiki/spec/language/domains.md#grouping):
//   `x as +Wrapping`
//   `((left as -Km -Wrapping) +% (right as -Km -Wrapping)) as +Km +Wrapping`
//   `x as u32 +Km -Old =Kept`
//   `sum as + |units|::u64::Distance`
function markCastEntrySigns(tokens) {
  const codeIndices = [];
  for (let tokenIndex = 0; tokenIndex < tokens.length; tokenIndex += 1) {
    const tokenKind = tokens[tokenIndex].kind;
    if (tokenKind !== 'newline' && tokenKind !== 'lineComment' && tokenKind !== 'blockComment') {
      codeIndices.push(tokenIndex);
    }
  }

  const isCastSign = (token) =>
    token && token.kind === 'punct' && (token.text === '+' || token.text === '-' || token.text === '=');

  // Advances past one type or domain path starting at code position `startIndex`, returning
  // the next code position, or `startIndex` if no path starts here.
  const scanPath = (startIndex) => {
    let cursor = startIndex;
    const tokenAt = (position) => (position < codeIndices.length ? tokens[codeIndices[position]] : null);

    // Optional borrow prefix: `@['a] [mutable|write]`
    if (tokenAt(cursor) && tokenAt(cursor).kind === 'punct' && tokenAt(cursor).text === '@') {
      cursor += 1;
      if (tokenAt(cursor) && tokenAt(cursor).kind === 'lifetime') cursor += 1;
      if (
        tokenAt(cursor) && tokenAt(cursor).kind === 'word' &&
        (tokenAt(cursor).text === 'mutable' || tokenAt(cursor).text === 'write')
      ) {
        cursor += 1;
      }
    }

    const pathStart = tokenAt(cursor);
    if (!pathStart) return startIndex;

    // Bracketed carrier type `[u8]`, `[u8; 4]` (may be followed by `::Domain`)
    if (pathStart.kind === 'punct' && pathStart.text === '[') {
      let bracketDepth = 0;
      while (cursor < codeIndices.length) {
        const pathToken = tokenAt(cursor);
        if (pathToken.kind === 'punct' && pathToken.text === '[') bracketDepth += 1;
        else if (pathToken.kind === 'punct' && pathToken.text === ']') {
          bracketDepth -= 1;
          cursor += 1;
          if (bracketDepth === 0) break;
          continue;
        }
        cursor += 1;
      }
    } else if (pathStart.kind === 'alias' || pathStart.kind === 'word') {
      cursor += 1;
    } else {
      return startIndex;
    }

    // Consume chained `::segment` and `<...>` generic arguments.
    while (cursor < codeIndices.length) {
      const pathToken = tokenAt(cursor);
      if (pathToken.kind === 'punct' && pathToken.text === '::') {
        cursor += 1;
        if (tokenAt(cursor) && (tokenAt(cursor).kind === 'word' || tokenAt(cursor).kind === 'alias')) {
          cursor += 1;
        } else if (tokenAt(cursor) && tokenAt(cursor).role === 'genericOpen') {
          let genericDepth = 0;
          while (cursor < codeIndices.length) {
            if (tokenAt(cursor).role === 'genericOpen') genericDepth += 1;
            else if (tokenAt(cursor).role === 'genericClose') {
              genericDepth -= 1;
              cursor += 1;
              if (genericDepth === 0) break;
              continue;
            }
            cursor += 1;
          }
        }
      } else if (pathToken.role === 'genericOpen') {
        let genericDepth = 0;
        while (cursor < codeIndices.length) {
          if (tokenAt(cursor).role === 'genericOpen') genericDepth += 1;
          else if (tokenAt(cursor).role === 'genericClose') {
            genericDepth -= 1;
            cursor += 1;
            if (genericDepth === 0) break;
            continue;
          }
          cursor += 1;
        }
      } else {
        break;
      }
    }
    return cursor;
  };

  for (let codeTokenIndex = 0; codeTokenIndex < codeIndices.length; codeTokenIndex += 1) {
    const token = tokens[codeIndices[codeTokenIndex]];
    if (token.kind !== 'word' || token.text !== 'as') continue;

    // Skip `use path as alias;`
    const previousToken = codeTokenIndex > 0 ? tokens[codeIndices[codeTokenIndex - 1]] : null;
    if (previousToken && previousToken.kind === 'usePath') continue;

    let cursor = codeTokenIndex + 1;
    const tokenAt = (position) => (position < codeIndices.length ? tokens[codeIndices[position]] : null);

    // Optional carrier type (including optional `in Domain [& Domain]*`).
    if (tokenAt(cursor) && !isCastSign(tokenAt(cursor))) {
      const afterType = scanPath(cursor);
      if (afterType === cursor) continue;
      cursor = afterType;
      if (tokenAt(cursor) && tokenAt(cursor).kind === 'word' && tokenAt(cursor).text === 'in') {
        cursor += 1;
        cursor = scanPath(cursor);
        while (tokenAt(cursor) && tokenAt(cursor).kind === 'punct' && tokenAt(cursor).text === '&') {
          cursor += 1;
          cursor = scanPath(cursor);
        }
      }
    }

    // Longest run of `+D`, `-D`, `=D` domain cast entries.
    while (isCastSign(tokenAt(cursor))) {
      const signToken = tokenAt(cursor);
      const afterDomain = scanPath(cursor + 1);
      if (afterDomain === cursor + 1) break;
      signToken.role = 'castSign';
      cursor = afterDomain;
    }
  }
}

function expandGenericTrailingEquals(rawTokens) {
  const codeIndices = [];
  for (let rawTokenIndex = 0; rawTokenIndex < rawTokens.length; rawTokenIndex += 1) {
    const tokenKind = rawTokens[rawTokenIndex].kind;
    if (tokenKind !== 'newline' && tokenKind !== 'lineComment' && tokenKind !== 'blockComment') {
      codeIndices.push(rawTokenIndex);
    }
  }
  const splitIndices = new Set();
  for (let codeTokenIndex = 0; codeTokenIndex < codeIndices.length; codeTokenIndex += 1) {
    const rawTokenIndex = codeIndices[codeTokenIndex];
    const rawToken = rawTokens[rawTokenIndex];
    if (rawToken.kind !== 'punct' || rawToken.text !== '<') continue;
    const previousToken = codeTokenIndex > 0 ? rawTokens[codeIndices[codeTokenIndex - 1]] : null;
    const tokenBeforePrevious = codeTokenIndex > 1 ? rawTokens[codeIndices[codeTokenIndex - 2]] : null;
    if (!couldOpenGeneric(previousToken, tokenBeforePrevious, rawTokens, codeIndices, codeTokenIndex)) continue;

    let angleDepth = 1;
    let parenthesisDepth = 0;
    let bracketDepth = 0;
    for (let scanIndex = codeTokenIndex + 1; scanIndex < codeIndices.length; scanIndex += 1) {
      const candidate = rawTokens[codeIndices[scanIndex]];
      if (candidate.kind !== 'punct') continue;
      if (candidate.text === '(') parenthesisDepth += 1;
      else if (candidate.text === ')') {
        if (parenthesisDepth === 0) break;
        parenthesisDepth -= 1;
      } else if (candidate.text === '[') bracketDepth += 1;
      else if (candidate.text === ']') {
        if (bracketDepth === 0) break;
        bracketDepth -= 1;
      } else if (parenthesisDepth === 0 && bracketDepth === 0) {
        if (candidate.text === '<') angleDepth += 1;
        else if (candidate.text === '>') {
          angleDepth -= 1;
          if (angleDepth === 0) break;
        } else if (candidate.text === '>=' && angleDepth === 1) {
          splitIndices.add(codeIndices[scanIndex]);
          break;
        } else if (
          candidate.text === ';' ||
          candidate.text === '{' ||
          candidate.text === '}' ||
          candidate.text === '&&' ||
          candidate.text === '||' ||
          candidate.text === '==' ||
          candidate.text === '!=' ||
          candidate.text === '<='
        ) {
          break;
        }
      }
    }
  }

  if (splitIndices.size === 0) return rawTokens;
  const expandedTokens = [];
  for (let rawTokenIndex = 0; rawTokenIndex < rawTokens.length; rawTokenIndex += 1) {
    const rawToken = rawTokens[rawTokenIndex];
    if (splitIndices.has(rawTokenIndex)) {
      expandedTokens.push({ kind: 'punct', text: '>', start: rawToken.start, end: rawToken.start + 1 });
      expandedTokens.push({ kind: 'punct', text: '=', start: rawToken.start + 1, end: rawToken.end });
    } else {
      expandedTokens.push(rawToken);
    }
  }
  return expandedTokens;
}

function couldOpenGeneric(previousToken, tokenBeforePrevious, tokens, codeIndices, codeTokenIndex) {
  if (!previousToken) return false;
  // Turbofish: `foo::<T>`
  if (previousToken.kind === 'punct' && previousToken.text === '::') return true;
  if (previousToken.kind !== 'word') return false;
  // Declaration header, including qualified names and operator tokens:
  // `machine foo<T>`, `machine Foo::bar<T>`, `machine [] read<T>`, `machine + add<T>`.
  for (let lookbackIndex = codeTokenIndex - 2; lookbackIndex >= Math.max(0, codeTokenIndex - 12); lookbackIndex -= 1) {
    const candidate = tokens[codeIndices[lookbackIndex]];
    if (candidate.kind === 'word' && DECLARATION_HEADER_KEYWORDS.has(candidate.text)) return true;
    if (
      candidate.kind === 'punct' &&
      (candidate.text === ';' || candidate.text === '{' || candidate.text === '}' ||
        candidate.text === '(' || candidate.text === ')')
    ) {
      break;
    }
  }
  // PascalCase type name: `Vec<u32>`, `Source<'storage>`
  if (/^[A-Z]/.test(previousToken.text)) return true;
  return false;
}

function findMatchingGenericClose(tokens, codeIndices, openingCodeTokenIndex) {
  let angleDepth = 1;
  let parenthesisDepth = 0;
  let bracketDepth = 0;
  for (let codeTokenIndex = openingCodeTokenIndex + 1; codeTokenIndex < codeIndices.length; codeTokenIndex += 1) {
    const token = tokens[codeIndices[codeTokenIndex]];
    if (token.kind === 'punct') {
      if (token.text === '(') parenthesisDepth += 1;
      else if (token.text === ')') {
        if (parenthesisDepth === 0) return -1;
        parenthesisDepth -= 1;
      } else if (token.text === '[') bracketDepth += 1;
      else if (token.text === ']') {
        if (bracketDepth === 0) return -1;
        bracketDepth -= 1;
      } else if (parenthesisDepth === 0 && bracketDepth === 0) {
        if (token.text === '<') angleDepth += 1;
        else if (token.text === '>') {
          angleDepth -= 1;
          if (angleDepth === 0) return codeTokenIndex;
        } else if (
          token.text === ';' ||
          token.text === '{' ||
          token.text === '}' ||
          token.text === '&&' ||
          token.text === '||' ||
          token.text === '==' ||
          token.text === '!=' ||
          token.text === '<=' ||
          token.text === '>='
        ) {
          return -1;
        }
      }
    }
  }
  return -1;
}

function isUnaryContext(previousToken) {
  if (!previousToken) return true;
  if (previousToken.kind === 'word') return UNARY_PRECEDING_KEYWORDS.has(previousToken.text);
  if (previousToken.kind === 'punct') {
    if (previousToken.role === 'genericClose') return false;
    return (
      previousToken.text === '(' ||
      previousToken.text === '[' ||
      previousToken.text === '{' ||
      previousToken.text === ',' ||
      previousToken.text === ';' ||
      previousToken.text === ':' ||
      previousToken.text === '!' ||
      previousToken.text === '~' ||
      BINARY_OPERATORS.has(previousToken.text)
    );
  }
  return false;
}

// Decides whether a single space belongs between two adjacent tokens on the same line.
function needsSpace(previousToken, currentToken) {
  if (!previousToken || !currentToken) return false;

  // Comments on the same line always get a separating space.
  if (currentToken.kind === 'lineComment' || currentToken.kind === 'blockComment') return true;
  if (previousToken.kind === 'blockComment') {
    return !(
      currentToken.kind === 'punct' &&
      (currentToken.text === ',' || currentToken.text === ';' ||
        currentToken.text === ')' || currentToken.text === ']')
    );
  }

  const previousText = previousToken.text;
  const currentText = currentToken.text;

  // Empty delimiters: `()`, `[]`, `{}`
  if (previousText === '(' && currentText === ')') return false;
  if (previousText === '[' && currentText === ']') return false;
  if (previousText === '{' && currentText === '}') return false;

  // Path separator `::` never has surrounding spaces.
  if (previousText === '::' || currentText === '::') return false;

  // Member access `.` and ranges `..` / `..=` never have surrounding spaces.
  if (
    previousText === '.' || currentText === '.' ||
    previousText === '..' || currentText === '..' ||
    previousText === '..=' || currentText === '..='
  ) return false;

  // Borrow `@` and dereference `$` attach directly to their target (`@x`, `$view`, `@mutable x`, `@'a T`, `@[u8]`, `@|a|::T`).
  if (previousText === '@' || previousText === '$') return false;

  // Postfix `as` cast entry signs (`+Wrapping`, `-Km`, `=Valid`) attach to their
  // domain path, except before `|alias|::...` where `+ |a|::D` and `- |a|::D`
  // must keep a space so they do not lex as `+|` or `-|`.
  if (previousToken.role === 'castSign') {
    if (
      currentToken.kind === 'alias' ||
      currentText.startsWith('|') || currentText.startsWith('%') ||
      currentText.startsWith('!') || currentText.startsWith('=')
    ) {
      return true;
    }
    return false;
  }
  if (currentToken.role === 'castSign') return true;

  // Unary `!`, `~`, `-` attach directly to their operand, EXCEPT when joining
  // `-` with `|alias|::...` (or another punctuation token) would lex as `-|`.
  if (previousText === '!' || previousText === '~') return false;
  if (previousToken.role === 'unary') {
    if (
      currentToken.kind === 'alias' ||
      currentText.startsWith('|') || currentText.startsWith('%') ||
      currentText.startsWith('!') || currentText.startsWith('=')
    ) {
      return true;
    }
    return false;
  }

  // Generic `<` and `>`:
  if (previousToken.role === 'genericOpen') return false;
  if (currentToken.role === 'genericOpen') return false;
  if (currentToken.role === 'genericClose') return false;
  if (previousToken.role === 'genericClose') {
    if (currentToken.role === 'genericClose') return false;
    if (
      currentText === '(' || currentText === '[' || currentText === ',' || currentText === ';' ||
      currentText === ')' || currentText === ']' || currentText === ':'
    ) return false;
    return true;
  }

  // Opening/closing parens & brackets:
  if (previousText === '(' || previousText === '[') return false;
  if (currentText === ')' || currentText === ']') return false;

  // Commas, semicolons, colons, and effect `?` markers (`crashes?`, `blocks?`, `terminates?`, `suspends?`):
  if (currentText === ',' || currentText === ';' || currentText === ':' || currentText === '?') return false;
  if (previousText === ',' || previousText === ';' || previousText === ':') return true;

  // Inline braces:
  if (previousText === '{') return true;
  if (currentText === '}') return true;
  if (currentText === '{') {
    if (previousText === '(' || previousText === '[' || previousText === '{') return false;
    return true;
  }
  if (previousText === '}') {
    if (
      currentText === '(' || currentText === '[' || currentText === ',' || currentText === ';' ||
      currentText === ')' || currentText === ']' || currentText === '}'
    ) return false;
    return true;
  }

  // Binary operators always have spaces around them (note generic `<`/`>` already handled above).
  if (previousToken.kind === 'punct' && BINARY_OPERATORS.has(previousText)) return true;
  if (currentToken.kind === 'punct' && BINARY_OPERATORS.has(currentText)) return true;

  // Opening `(` after control keywords gets a space; after call/machine/case names no space.
  if (currentText === '(') {
    return previousToken.kind === 'word' && CONTROL_PARENTHESIS_KEYWORDS.has(previousText);
  }

  // Opening `[` after declaration attributes (`data Foo [linear]`), lifetimes
  // (`@'storage [u8]`) or keywords (`@mutable [T; N]`) gets a space; after
  // expressions/identifiers (`entries[0]`) no space.
  if (currentText === '[') {
    if (currentToken.role === 'attrOpen') return true;
    if (previousToken.kind === 'lifetime') return true;
    return previousToken.kind === 'word' && SPACE_BEFORE_BRACKET_KEYWORDS.has(previousText);
  }

  // Everything else between value-like tokens (words, numbers, strings, lifetimes, aliases, `@`, etc.) gets a space.
  return true;
}

// Formats a single line's token list (excluding leading/trailing whitespace and newlines).
function formatLineTokens(lineTokens) {
  let formattedLine = '';
  for (let tokenIndex = 0; tokenIndex < lineTokens.length; tokenIndex += 1) {
    const token = lineTokens[tokenIndex];
    if (tokenIndex > 0 && needsSpace(lineTokens[tokenIndex - 1], token)) {
      formattedLine += ' ';
    }
    formattedLine += token.text;
  }
  return formattedLine;
}

// Splits tokens into per-line arrays, preserving line count 1-to-1 with source lines.
// Multi-line block comments are split across lines while retaining their internal lines.
function splitIntoLines(tokens) {
  const lines = [[]];
  for (const token of tokens) {
    if (token.kind === 'newline') {
      lines.push([]);
    } else if (token.kind === 'blockComment' && token.text.includes('\n')) {
      const commentLines = token.text.split(/\r?\n/);
      lines[lines.length - 1].push({
        kind: 'blockComment',
        text: commentLines[0].replace(/[ \t]+$/, ''),
        multilineStart: true,
      });
      for (let commentLineIndex = 1; commentLineIndex < commentLines.length; commentLineIndex += 1) {
        lines.push([{
          kind: 'blockComment',
          text: commentLines[commentLineIndex].replace(/[ \t]+$/, ''),
          multilineContinuation: true,
        }]);
      }
    } else {
      lines[lines.length - 1].push(token);
    }
  }
  return lines;
}

function isOpener(token) {
  return token.kind === 'punct' && (token.text === '{' || token.text === '(' || token.text === '[');
}

function isCloser(token) {
  return token.kind === 'punct' && (token.text === '}' || token.text === ')' || token.text === ']');
}

// Computes the formatted lines for the entire document, returning an array of
// formatted line strings (one per source line, before blank-line collapsing).
function formatAllLines(text, indentUnit) {
  const rawTokens = tokenize(text);
  const tokens = classifyTokens(rawTokens);
  const sourceLines = splitIntoLines(tokens);

  const formattedLines = [];
  let blockDepth = 0;
  let inContinuation = false;
  let inClauseContinuation = false;
  let inHeaderOrClause = false;
  // Tracks whether we are inside a multi-line block comment and its base indent.
  let blockCommentBaseIndent = '';
  let blockCommentOriginalIndent = 0;

  const rawTextLines = text.split(/\r?\n/);

  for (let lineIndex = 0; lineIndex < sourceLines.length; lineIndex += 1) {
    const lineTokens = sourceLines[lineIndex];

    // Blank line
    if (lineTokens.length === 0) {
      formattedLines.push('');
      continue;
    }

    // Continuation line of a multi-line block comment: preserve relative indentation.
    if (lineTokens.length === 1 && lineTokens[0].multilineContinuation) {
      const rawLine = lineTokens[0].text;
      if (rawLine.trim().length === 0) {
        formattedLines.push('');
      } else {
        const leadingSpaces = rawLine.match(/^[ \t]*/)[0].length;
        const trimmed = rawLine.trimStart();
        if (trimmed.startsWith('*')) {
          formattedLines.push(blockCommentBaseIndent + ' ' + trimmed);
        } else {
          const extra = Math.max(0, leadingSpaces - blockCommentOriginalIndent);
          formattedLines.push(blockCommentBaseIndent + ' '.repeat(extra) + trimmed);
        }
      }
      continue;
    }

    const codeTokens = lineTokens.filter((token) => token.kind !== 'lineComment' && token.kind !== 'blockComment');
    const firstCode = codeTokens[0] || null;
    const lastCode = codeTokens.length > 0 ? codeTokens[codeTokens.length - 1] : null;

    // Count leading closers on this line that close outer scopes.
    let leadingClosers = 0;
    for (const token of codeTokens) {
      if (isCloser(token)) leadingClosers += 1;
      else break;
    }

    // Determine indentation level for this line.
    let lineDepth = Math.max(0, blockDepth - leadingClosers);

    // Contract clauses (`satisfies`, `requires`, `ensures`, `reaches`, `crashes?`,
    // `blocks?`, `suspends?`, `terminates?`, `where`, etc.) indent one level under
    // the declaration, matching `omega source format` (`clause_indent_width = 4`).
    // Call-site `blocks? expr()` / `suspends? expr()` statements in a body stay at `blockDepth`.
    const isBodyEffectCall =
      firstCode &&
      firstCode.kind === 'word' &&
      (firstCode.text === 'blocks' || firstCode.text === 'suspends') &&
      codeTokens.some((token, tokenIndex) =>
        tokenIndex > 0 && !(token.kind === 'punct' && (token.text === '?' || token.text === '{' || token.text === ';'))
      );
    const startsClause =
      firstCode &&
      firstCode.kind === 'word' &&
      INDENT_CONTINUATION_KEYWORDS.has(firstCode.text) &&
      !isBodyEffectCall;
    const startsBrace = firstCode && firstCode.kind === 'punct' && firstCode.text === '{';
    const startsArrow = firstCode && firstCode.kind === 'punct' && firstCode.text === '->';

    if (startsClause || startsBrace || leadingClosers > 0) {
      inContinuation = false;
      inClauseContinuation = false;
    }
    if (startsClause) {
      inHeaderOrClause = true;
    }
    if (startsBrace || leadingClosers > 0) {
      inHeaderOrClause = false;
    }

    let extraIndent = 0;
    if (inClauseContinuation) {
      extraIndent = 2;
    } else if (startsClause || startsArrow || inContinuation) {
      extraIndent = 1;
    }

    // Standalone comment line inherits current blockDepth (and continuation if active).
    const indent = indentUnit.repeat(lineDepth + extraIndent);

    // Remember block comment baseline if this line starts a multiline block comment.
    if (lineTokens.some((token) => token.multilineStart)) {
      blockCommentBaseIndent = indent;
      const rawLine = rawTextLines[lineIndex] || '';
      blockCommentOriginalIndent = rawLine.match(/^[ \t]*/)[0].length;
    }

    formattedLines.push(indent + formatLineTokens(lineTokens));

    // Update blockDepth from net open/close brackets on this line.
    let netDelta = 0;
    for (const token of codeTokens) {
      if (isOpener(token)) netDelta += 1;
      else if (isCloser(token)) netDelta -= 1;
    }
    blockDepth = Math.max(0, blockDepth + netDelta);

    // Update continuation state for the next line.
    if (codeTokens.length > 0) {
      const startsDeclaration =
        firstCode &&
        firstCode.kind === 'word' &&
        (firstCode.text === 'public' || firstCode.text === 'boundary' || DECLARATION_HEADER_KEYWORDS.has(firstCode.text));

      if (netDelta !== 0) {
        inContinuation = false;
        inClauseContinuation = false;
        inHeaderOrClause = false;
      } else if (lastCode.kind === 'punct' && (lastCode.text === ';' || lastCode.text === '{' || lastCode.text === '}')) {
        inContinuation = false;
        inClauseContinuation = false;
        inHeaderOrClause = false;
      } else if (
        lastCode.kind === 'word' &&
        INDENT_CONTINUATION_KEYWORDS.has(lastCode.text)
      ) {
        // Bare clause keyword (`requires\n        x < y`) indents the next line past the clause.
        inContinuation = false;
        inClauseContinuation = true;
        inHeaderOrClause = true;
      } else if (
        lastCode.kind === 'punct' &&
        CONTINUATION_ENDING_PUNCTUATION.has(lastCode.text)
      ) {
        // A trailing `,` inside a block (`transition` arms, record literals) separates
        // sibling entries; it only indents when continuing a declaration header or clause.
        if (startsClause || (inHeaderOrClause && !startsDeclaration)) {
          inClauseContinuation = true;
          inContinuation = false;
        } else if (lastCode.text !== ',' || startsDeclaration) {
          inContinuation = true;
        }
        if (startsDeclaration) inHeaderOrClause = true;
      } else if (startsDeclaration) {
        // Unterminated declaration header (`domain Foo::Bar\n    access Policy;`
        // or `machine foo(...)\n    -> Bar;`) continues on the next line unless
        // the next line starts a clause or `{`.
        inContinuation = true;
        inClauseContinuation = false;
        inHeaderOrClause = true;
      } else if (startsClause) {
        inContinuation = false;
        inClauseContinuation = false;
        inHeaderOrClause = true;
      }
    }
  }

  return formattedLines;
}

function detectLineEnding(text) {
  return text.includes('\r\n') ? '\r\n' : '\n';
}

function makeIndentUnit(options = {}) {
  const tabSize = typeof options.tabSize === 'number' && options.tabSize > 0 ? options.tabSize : 4;
  const insertSpaces = options.insertSpaces !== false;
  return insertSpaces ? ' '.repeat(tabSize) : '\t';
}

// Formats a full Omega source document with canonical LF (`\n`) line endings.
function formatDocument(text, options = {}) {
  if (text.trim().length === 0) return '';
  const indentUnit = makeIndentUnit(options);
  const lines = formatAllLines(text, indentUnit);

  // Strip leading/trailing blank lines and collapse consecutive blank lines to at most one.
  let start = 0;
  while (start < lines.length && lines[start] === '') start += 1;
  let end = lines.length;
  while (end > start && lines[end - 1] === '') end -= 1;

  const collapsed = [];
  let previousLineWasBlank = false;
  for (let lineIndex = start; lineIndex < end; lineIndex += 1) {
    const isBlank = lines[lineIndex] === '';
    if (isBlank && previousLineWasBlank) continue;
    collapsed.push(lines[lineIndex]);
    previousLineWasBlank = isBlank;
  }

  return collapsed.join('\n') + '\n';
}

// Formats a 0-based inclusive line range `[startLine, endLine]` using full-document
// indentation context. Returns the formatted text for those lines (without trailing EOL).
function formatLineRange(text, startLine, endLine, options = {}) {
  const lineEnding = detectLineEnding(text);
  const indentUnit = makeIndentUnit(options);
  const lines = formatAllLines(text, indentUnit);
  const clampedStart = Math.max(0, Math.min(startLine, lines.length - 1));
  const clampedEnd = Math.max(clampedStart, Math.min(endLine, lines.length - 1));
  return lines.slice(clampedStart, clampedEnd + 1).join(lineEnding);
}

module.exports = {
  formatDocument,
  formatLineRange,
  tokenize,
};

