// Emits conformance-style test files with TypeScript and prints the .js
// outputs in the format of `tsodin emit`. Usage:
//   node tools/ref_emit.js <libdir> <outdir> [k=v,...] < list-of-test-files
// writes <outdir>/<index>.js. The optional third argument forces compiler
// options (e.g. target=esnext,module=esnext).
//
// Test file convention (shared with `tsodin test`): lines matching
// /^\/\/\s*@(\w+)\s*:\s*(.*)$/ are directives; `@filename` starts a new file,
// every other directive is a compiler option for the whole test. Files live
// at "/<name>", the current directory is "/", lib files at "/.lib/".
const ts = require("typescript");
const fs = require("fs");
const path = require("path");
const libdir = process.argv[2];
const outdir = process.argv[3];
const forced = {};
for (const kv of (process.argv[4] || "").split(",").filter(Boolean)) { const [k, v] = kv.split("="); forced[k.toLowerCase()] = v; }

const decls = new Map(ts.optionDeclarations.map(o => [o.name.toLowerCase(), o]));

function parseTest(file, text) {
  const lines = text.split(/\r?\n/);
  const units = [];
  const options = {};
  let name = null, content = null;
  const re = /^\/\/\s*@(\w+)\s*:\s*([^\r\n]*)/;
  for (const line of lines) {
    const m = re.exec(line);
    if (m) {
      const key = m[1].toLowerCase(), value = m[2].trim();
      if (key !== "filename") { options[key] = value; continue; }
      if (name !== null) units.push({ name, content: content ?? "" });
      name = value; content = null;
      continue;
    }
    content = content === null ? line : content + "\n" + line;
  }
  if (name === null) name = path.basename(file);
  units.push({ name, content: content ?? "" });
  return { units, options };
}

function convertOptions(raw) {
  const json = {};
  for (const [key, value] of Object.entries(raw)) {
    const d = decls.get(key);
    if (!d) continue;
    let v = value;
    // multi-valued test options ("true, false") run the first variant
    const first = value.split(",")[0].trim();
    if (d.type === "boolean") v = first.toLowerCase() === "true";
    else if (d.type === "number") v = Number(first);
    else if (d.type === "list" || d.type === "listOrElement") v = value.split(",").map(s => s.trim()).filter(Boolean);
    else if (typeof d.type !== "string") v = value.split(",")[0].trim().toLowerCase();
    json[d.name] = v;
  }
  const r = ts.convertCompilerOptionsFromJson(json, "/");
  return r.options;
}

function byteOffsets(text) {
  const byteAt = new Int32Array(text.length + 1);
  for (let i = 0, b = 0; i <= text.length; i++) {
    byteAt[i] = b;
    if (i === text.length) break;
    const c = text.charCodeAt(i);
    if (c < 0x80) b += 1; else if (c < 0x800) b += 2;
    else if (c >= 0xd800 && c <= 0xdbff) { b += 4; byteAt[++i] = b - 2; } else b += 3;
  }
  return byteAt;
}

function run(file) {
  const { units, options: raw } = parseTest(file, fs.readFileSync(file, "utf8"));
  Object.assign(raw, forced);
  delete raw.nocheck; delete raw.noemit; delete raw.emitdeclarationonly; delete raw.outfile; delete raw.out; delete raw.outdir;
  if (!process.env.SOURCEMAP) { delete raw.sourcemap; delete raw.inlinesourcemap; }
  delete raw.declaration; delete raw.composite; delete raw.declarationmap;
  if (process.env.DTS) { raw.declaration = "true"; raw.emitdeclarationonly = "true"; }
  const options = convertOptions(raw);
  options.noEmitOnError = false;
  const files = new Map();
  for (const u of units) files.set(u.name.startsWith("/") ? path.posix.normalize(u.name) : "/" + path.posix.normalize(u.name), u.content);
  const dirs = new Set(["/"]);
  for (const f of files.keys()) { let d = path.posix.dirname(f); while (!dirs.has(d)) { dirs.add(d); d = path.posix.dirname(d); } }
  const readFile = f => {
    if (files.has(f)) return files.get(f);
    if (f.startsWith("/.lib/")) { try { return fs.readFileSync(path.join(libdir, f.slice(6)), "utf8"); } catch { return undefined; } }
    return undefined;
  };
  const outputs = [];
  const host = {
    getSourceFile: (f, lang) => { const t = readFile(f); return t === undefined ? undefined : ts.createSourceFile(f, t, lang); },
    getDefaultLibFileName: o => "/.lib/" + ts.getDefaultLibFileName(o),
    getDefaultLibLocation: () => "/.lib",
    writeFile: (name, text) => { if (process.env.DTS) { if (/\.d\.[cm]?ts$/.test(name)) outputs.push(`=== ${name}\n${text}`); return; } if (/\.[cm]?jsx?$/.test(name) || process.env.SOURCEMAP && /\.map$/.test(name)) outputs.push(`=== ${name}\n${text}`); },
    getCurrentDirectory: () => "/",
    getCanonicalFileName: f => f,
    useCaseSensitiveFileNames: () => true,
    getNewLine: () => "\n",
    fileExists: f => readFile(f) !== undefined,
    readFile,
    directoryExists: d => dirs.has(d.replace(/\/$/, "") || "/") || d.startsWith("/.lib"),
    getDirectories: () => [],
  };
  const rootNames = [...files.keys()].filter(f => /\.([cm]?tsx?|[cm]?jsx?)$/.test(f));
  const program = ts.createProgram(rootNames, options, host);
  program.emit();
  return outputs.join("");
}

const list = fs.readFileSync(0, "utf8").split("\n").filter(Boolean);
list.forEach((file, idx) => {
  let r;
  try { r = run(file); } catch (e) { r = "crash " + e.message + "\n"; }
  fs.writeFileSync(`${outdir}/${idx}.js`, r);
});
