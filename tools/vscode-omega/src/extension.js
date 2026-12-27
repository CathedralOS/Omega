'use strict';

/*
 * VS Code extension entry point for Omega: provides Go to Definition
 * (Ctrl+click, F12) plus whole-document and range formatting.
 *
 * Because the repository holds thousands of standalone samples that reuse
 * names such as `Main`, we resolve Go to Definition by searching the nearest
 * scope first and stopping at the first scope that declares the name:
 *   1. a local `let`, parameter, or generic parameter in an enclosing machine
 *      or state;
 *   2. the current file (or the imported file(s) named by `use` when the
 *      clicked reference carries an explicit `|alias|::` prefix);
 *   3. the current package (the nearest folder containing `build.omg`,
 *      excluding nested subfolders that have their own `build.omg`);
 *   4. the bundled library (`source/library` in the enclosing checkout, so
 *      worktrees resolve against their own copy);
 *   5. the whole workspace, only when nothing nearer declared the name.
 *
 * We cache parsed declarations per URI in `parsedFiles` (keyed by open
 * document version or `mtime:size` on disk) and path existence in
 * `knownPaths` (cleared when workspace folders change or `.omg` files are
 * created/deleted). Formatting delegates to `./formatter` and normalizes
 * CRLF documents to canonical LF.
 */

/*
 * Scope boundary: we do not invoke the Omega compiler or run semantic name
 * resolution. Declarations and scopes are matched textually, and
 * `dependencyRoots` only reads literal `Source::Path` and `Source::Bundled`
 * entries from `build.omg` (computed Build registrations require the Build
 * interpreter). Once an Omega language server exists, definition lookup and
 * formatting should move there.
 */

/*
 * Provenance: lexical scanning and declaration matching live in
 * `./declarations.js`, formatting in `./formatter.js`, and the editor-free
 * test suite in `../test/{declarations,extension,formatter}.test.js` (driven
 * by `../test/fake-vscode.js`).
 */

const { spawn } = require('node:child_process');
const vscode = require('vscode');
const scan = require('./declarations');
const formatter = require('./formatter');

// Folders skipped below any search root: VCS metadata, dependencies, build
// outputs, retired code, and `.agents` (whose worktree pool holds full copies
// of the repository and would duplicate every declaration in workspace search).
// @Volatile: keep aligned with repository archive/worktree directory names.
const SKIPPED_FOLDERS = new Set(['.git', 'node_modules', 'target', '_recycling', '.agents']);
const decoder = new TextDecoder('utf-8');

// Parsed files keyed by URI; reused while the open document's version or the
// on-disk `mtime:size` stamp is unchanged.
const parsedFiles = new Map();
// Path existence cache keyed by URI; cleared on workspace folder changes and
// `.omg` create/delete events.
const knownPaths = new Map();

function activate(context) {
  context.subscriptions.push(
    vscode.languages.registerDefinitionProvider({ language: 'omega' }, { provideDefinition }),
    vscode.languages.registerDocumentFormattingEditProvider(
      { language: 'omega' },
      { provideDocumentFormattingEdits },
    ),
    vscode.languages.registerDocumentRangeFormattingEditProvider(
      { language: 'omega' },
      { provideDocumentRangeFormattingEdits },
    ),
    vscode.workspace.onDidChangeWorkspaceFolders(() => knownPaths.clear()),
  );
  // Adding or removing a source or package file changes which paths exist.
  const watcher = vscode.workspace.createFileSystemWatcher('**/*.omg', false, true, false);
  watcher.onDidCreate(() => knownPaths.clear());
  watcher.onDidDelete(() => knownPaths.clear());
  context.subscriptions.push(watcher);
}

function deactivate() {
  parsedFiles.clear();
  knownPaths.clear();
}

async function provideDefinition(document, position, token) {
  const text = document.getText();
  const masked = scan.maskCommentsAndStrings(text);
  const identifier = scan.identifierAt(text, masked, document.offsetAt(position));
  if (!identifier) return undefined;
  const current = remember(document.uri, `v${document.version}`, text, masked);
  const reference = scan.referenceContext(masked, identifier.start, identifier.end);

  if (!reference.alias && !reference.qualifier && !reference.member) {
    const local = scan.findLocalBinding(masked, current.declarations, reference.name, identifier.start);
    if (local >= 0) {
      const start = document.positionAt(local);
      return new vscode.Location(document.uri, new vscode.Range(start, start.translate(0, reference.name.length)));
    }
  }

  // A qualified name keeps looking for a declaration with that qualifier,
  // but never walks the whole workspace once a nearer scope has the name.
  let nameOnly = null;
  const needsWorkspace = () => nameOnly === null;
  for await (const files of searchScopes(document.uri, current, reference, needsWorkspace)) {
    if (token.isCancellationRequested) return undefined;
    const found = { qualified: [], named: [] };
    for (const uri of files) {
      if (token.isCancellationRequested) return undefined;
      const parsed = await parse(uri, reference.name);
      if (!parsed) continue;
      const { matches, qualified } = scan.selectDeclarations(parsed.declarations, reference, stem(uri));
      for (const declaration of matches) (qualified ? found.qualified : found.named).push(location(uri, parsed, declaration));
    }
    if (found.qualified.length > 0) return unique(found.qualified);
    if (found.named.length > 0 && !nameOnly) {
      nameOnly = found.named;
      if (!reference.qualifier) break;
    }
  }
  return nameOnly ? unique(nameOnly) : undefined;
}

// Yields the files of each scope in search order. The current file comes
// first unless the click names an alias (`|abi|::plan`), whose file then leads.
async function* searchScopes(uri, current, reference, needsWorkspace) {
  const seen = new Set();
  const fresh = (uris) => uris.filter((item) => !seen.has(item.toString()) && seen.add(item.toString()));
  const folder = parent(uri);
  const workspaceFolder = vscode.workspace.getWorkspaceFolder(uri);
  const packageRoot = await findPackageRoot(folder, workspaceFolder);
  const libraryRoot = await findLibraryRoot(folder);

  if (reference.alias) {
    const imported = [];
    for (const use of current.uses) {
      const target = scan.importTarget(use, reference);
      if (target) imported.push(...(await importedFiles(target, packageRoot || folder, libraryRoot)));
    }
    yield fresh(imported);
    return;
  }
  yield fresh([uri]);
  yield fresh(packageRoot ? await omegaFiles(packageRoot, true, true) : await omegaFiles(folder, false));
  if (libraryRoot) yield fresh(await omegaFiles(libraryRoot, true));
  if (!needsWorkspace()) return;
  const roots = workspaceFolder ? [workspaceFolder.uri] : (vscode.workspace.workspaceFolders || []).map((item) => item.uri);
  const everything = [];
  for (const root of roots) everything.push(...(await omegaFiles(root, true)));
  yield fresh(everything);
}

async function importedFiles(target, packageRoot, libraryRoot) {
  if (target.library) {
    return libraryRoot ? existing([vscode.Uri.joinPath(libraryRoot, target.library, target.file)]) : [];
  }
  if (!target.dependency) return existing([vscode.Uri.joinPath(packageRoot, target.file)]);
  for (const root of await dependencyRoots(packageRoot, libraryRoot, target.dependency)) {
    const files = await existing([vscode.Uri.joinPath(root, target.file)]);
    if (files.length) return files;
  }
  return [];
}

// A literal Path or Bundled source lets the editor locate a dependency.
// Computed registrations require the Build interpreter.
async function dependencyRoots(packageRoot, libraryRoot, name) {
  if (!packageRoot) return [];
  let build;
  try {
    build = decoder.decode(await vscode.workspace.fs.readFile(vscode.Uri.joinPath(packageRoot, 'build.omg')));
  } catch {
    return [];
  }

  const roots = [];
  const seen = new Set();
  const addRoot = (uri) => {
    const key = uri.toString();
    if (!seen.has(key)) {
      seen.add(key);
      roots.push(uri);
    }
  };
  const namedDescriptions = new Map();
  for (const match of build.matchAll(/\bSource::Path\s*\{\s*location\s*:\s*"([^"]+)"/g)) {
    const location = match[1];
    const root = vscode.Uri.joinPath(packageRoot, location);
    let packageName = location.replace(/[\\/]+$/, '').split(/[\\/]/).pop();
    try {
      const source = decoder.decode(await vscode.workspace.fs.readFile(vscode.Uri.joinPath(root, 'build.omg')));
      const declaration = /\bBuildProduct::Package\s*\{\s*name\s*:\s*"([^"]+)"/.exec(source);
      if (declaration) packageName = declaration[1];
    } catch {
      // A source tree can use its directory name without an explicit package Build.
    }
    if (packageName === name) addRoot(root);
    const statement = build.slice(Math.max(0, match.index - 240), match.index);
    const binding = /(?:^|[;{}])\s*(?:let\s+)?mutable\s+([A-Za-z_][A-Za-z_0-9]*)\b[^;{}]*=\s*[^;{}]*$/.exec(statement);
    if (binding) namedDescriptions.set(binding[1], root);
  }
  if (libraryRoot) {
    for (const match of build.matchAll(/\bSource::Bundled\s*\{\s*name\s*:\s*"([^"]+)"/g)) {
      const root = vscode.Uri.joinPath(libraryRoot, match[1]);
      if (match[1] === name) addRoot(root);
      const statement = build.slice(Math.max(0, match.index - 240), match.index);
      const binding = /(?:^|[;{}])\s*(?:let\s+)?mutable\s+([A-Za-z_][A-Za-z_0-9]*)\b[^;{}]*=\s*[^;{}]*$/.exec(statement);
      if (binding) namedDescriptions.set(binding[1], root);
    }
  }
  for (const match of build.matchAll(/\bwith_alias\s*\(\s*@mutable\s+([A-Za-z_][A-Za-z_0-9]*)\s*,\s*"([^"]+)"\s*\)/g)) {
    if (match[2] === name && namedDescriptions.has(match[1])) {
      addRoot(namedDescriptions.get(match[1]));
    }
  }
  return roots;
}

async function existing(uris) {
  const found = [];
  for (const uri of uris) if (await exists(uri)) found.push(uri);
  return found;
}

// The package root is the nearest folder holding `build.omg`, without leaving
// the workspace folder.
async function findPackageRoot(folder, workspaceFolder) {
  const limit = workspaceFolder ? workspaceFolder.uri.toString() : '';
  let cursor = folder;
  for (;;) {
    if (await exists(vscode.Uri.joinPath(cursor, 'build.omg'))) return cursor;
    if (!limit || cursor.toString() === limit) return null;
    const up = parent(cursor);
    if (up.toString() === cursor.toString() || !up.toString().startsWith(limit)) return null;
    cursor = up;
  }
}

// The bundled library is `source/library` in the checkout that holds the
// current file, so a worktree finds its own copy.
async function findLibraryRoot(folder) {
  const candidates = [];
  let cursor = folder;
  for (;;) {
    candidates.push(cursor);
    const up = parent(cursor);
    if (up.toString() === cursor.toString()) break;
    cursor = up;
  }
  for (const item of vscode.workspace.workspaceFolders || []) candidates.push(item.uri);
  for (const base of candidates) {
    const library = vscode.Uri.joinPath(base, 'source', 'library');
    if (await exists(vscode.Uri.joinPath(library, 'core'))) return library;
  }
  return null;
}

// Lists the `.omg` files under `root`. With `ownPackageOnly`, a subfolder
// holding its own `build.omg` is a separate package (the compiler's test
// fixtures, say) and is left out.
async function omegaFiles(root, recursive, ownPackageOnly = false) {
  const files = [];
  const pending = [root];
  while (pending.length > 0) {
    const folder = pending.pop();
    let entries;
    try {
      entries = await vscode.workspace.fs.readDirectory(folder);
    } catch {
      continue;
    }
    if (ownPackageOnly && folder !== root && entries.some(([name]) => name === 'build.omg')) continue;
    for (const [name, type] of entries) {
      if (type & vscode.FileType.Directory) {
        if (recursive && !SKIPPED_FOLDERS.has(name)) pending.push(vscode.Uri.joinPath(folder, name));
      } else if (name.endsWith('.omg')) {
        files.push(vscode.Uri.joinPath(folder, name));
      }
    }
  }
  return files;
}

// Parses a file, or returns null when it cannot declare `name` because the
// spelling never appears in it. Open documents are read from the editor so
// unsaved edits count.
async function parse(uri, name) {
  const key = uri.toString();
  const open = vscode.workspace.textDocuments.find((document) => document.uri.toString() === key);
  let stamp;
  if (open) {
    stamp = `v${open.version}`;
  } else {
    try {
      const stat = await vscode.workspace.fs.stat(uri);
      stamp = `${stat.mtime}:${stat.size}`;
    } catch {
      return null;
    }
  }
  const cached = parsedFiles.get(key);
  if (cached && cached.stamp === stamp) return cached.names.has(name) ? cached : null;
  let text;
  try {
    text = open ? open.getText() : decoder.decode(await vscode.workspace.fs.readFile(uri));
  } catch {
    return null;
  }
  // Most workspace files never mention the name; skip parsing them.
  if (!text.includes(name)) return null;
  const parsed = remember(uri, stamp, text, scan.maskCommentsAndStrings(text));
  return parsed.names.has(name) ? parsed : null;
}

function remember(uri, stamp, text, masked) {
  const declarations = scan.parseDeclarations(text, masked);
  const lineStarts = [0];
  for (let index = 0; index < text.length; index += 1) if (text[index] === '\n') lineStarts.push(index + 1);
  const parsed = {
    stamp,
    declarations,
    uses: scan.parseUses(masked),
    names: new Set(declarations.map((declaration) => declaration.name)),
    lineStarts,
  };
  parsedFiles.set(uri.toString(), parsed);
  return parsed;
}

function location(uri, parsed, declaration) {
  const starts = parsed.lineStarts;
  let low = 0;
  let high = starts.length - 1;
  while (low < high) {
    const middle = (low + high + 1) >> 1;
    if (starts[middle] <= declaration.offset) low = middle;
    else high = middle - 1;
  }
  const start = new vscode.Position(low, declaration.offset - starts[low]);
  return new vscode.Location(uri, new vscode.Range(start, start.translate(0, declaration.name.length)));
}

function unique(locations) {
  const seen = new Set();
  return locations.filter((item) => {
    const key = `${item.uri.toString()}#${item.range.start.line}:${item.range.start.character}`;
    return !seen.has(key) && seen.add(key);
  });
}

async function exists(uri) {
  const key = uri.toString();
  if (knownPaths.has(key)) return knownPaths.get(key);
  let found = false;
  try {
    await vscode.workspace.fs.stat(uri);
    found = true;
  } catch {
    found = false;
  }
  knownPaths.set(key, found);
  return found;
}

function parent(uri) {
  return vscode.Uri.joinPath(uri, '..');
}

function stem(uri) {
  const name = uri.path.slice(uri.path.lastIndexOf('/') + 1);
  return name.endsWith('.omg') ? name.slice(0, -4) : name;
}

const OMEGA_BINARY_NAME = process.platform === 'win32' ? 'omega.exe' : 'omega';
const FORMAT_TIMEOUT_MS = 5000;

async function findOmegaBinary(documentUri) {
  if (documentUri && documentUri.scheme === 'file') {
    let cursor = parent(documentUri);
    for (;;) {
      const candidate = vscode.Uri.joinPath(cursor, 'target', 'release', OMEGA_BINARY_NAME);
      if (await exists(candidate)) return candidate.fsPath;
      const up = parent(cursor);
      if (up.toString() === cursor.toString()) break;
      cursor = up;
    }
  }
  for (const folder of vscode.workspace.workspaceFolders || []) {
    if (folder.uri.scheme !== 'file') continue;
    const candidate = vscode.Uri.joinPath(folder.uri, 'target', 'release', OMEGA_BINARY_NAME);
    if (await exists(candidate)) return candidate.fsPath;
  }
  return OMEGA_BINARY_NAME;
}

function runOmegaFormatStdin(binaryPath, text, token) {
  return new Promise((resolve) => {
    let settled = false;
    const finish = (result) => {
      if (settled) return;
      settled = true;
      clearTimeout(timer);
      if (cancelDisposable) cancelDisposable.dispose();
      resolve(result);
    };

    let child;
    try {
      child = spawn(binaryPath, ['source', 'format', '--stdin'], {
        stdio: ['pipe', 'pipe', 'pipe'],
        windowsHide: true,
      });
    } catch (error) {
      finish({ status: 'unavailable', error });
      return;
    }

    const stdoutChunks = [];
    child.stdout.on('data', (chunk) => stdoutChunks.push(chunk));
    child.on('error', (error) => {
      if (error && (error.code === 'ENOENT' || error.code === 'EACCES')) {
        finish({ status: 'unavailable', error });
      } else {
        finish({ status: 'failed', error });
      }
    });
    child.on('close', (code) => {
      if (code === 0) {
        finish({ status: 'ok', text: Buffer.concat(stdoutChunks).toString('utf8') });
      } else {
        finish({ status: 'failed', code });
      }
    });

    const timer = setTimeout(() => {
      try { child.kill(); } catch {}
      finish({ status: 'failed' });
    }, FORMAT_TIMEOUT_MS);

    const cancelDisposable = token && typeof token.onCancellationRequested === 'function'
      ? token.onCancellationRequested(() => {
          try { child.kill(); } catch {}
          finish({ status: 'cancelled' });
        })
      : null;

    child.stdin.on('error', () => {});
    child.stdin.end(text, 'utf8');
  });
}

async function provideDocumentFormattingEdits(document, options, token) {
  const original = document.getText();
  let formatted;
  const binaryPath = await findOmegaBinary(document.uri);
  const cliResult = await runOmegaFormatStdin(binaryPath, original, token);
  if (cliResult.status === 'ok') {
    formatted = cliResult.text;
  } else if (cliResult.status === 'unavailable') {
    // Fallback when `omega` is not built or in virtual workspaces.
    formatted = formatter.formatDocument(original, options);
  } else {
    // Syntax error, timeout, or cancellation: leave the buffer untouched.
    return [];
  }

  const edits = [];
  if (document.eol !== vscode.EndOfLine.LF) {
    edits.push(vscode.TextEdit.setEndOfLine(vscode.EndOfLine.LF));
  }
  const normalizedOriginal = original.replace(/\r\n/g, '\n');
  if (formatted !== normalizedOriginal) {
    const lastLine = Math.max(0, document.lineCount - 1);
    const fullRange = new vscode.Range(
      new vscode.Position(0, 0),
      document.lineAt(lastLine).range.end,
    );
    edits.push(vscode.TextEdit.replace(fullRange, formatted));
  }
  return edits;
}

function provideDocumentRangeFormattingEdits(document, range, options) {
  const original = document.getText();
  const startLine = range.start.line;
  // When the selection ends at column 0 of a later line, keep that line out of the formatted slice.
  const endLine = range.end.character === 0 && range.end.line > startLine
    ? range.end.line - 1
    : range.end.line;
  const formattedSlice = formatter.formatLineRange(original, startLine, endLine, options);
  const lineRange = new vscode.Range(
    new vscode.Position(startLine, 0),
    document.lineAt(endLine).range.end,
  );
  if (formattedSlice === document.getText(lineRange)) return [];
  return [vscode.TextEdit.replace(lineRange, formattedSlice)];
}

module.exports = { activate, deactivate };
