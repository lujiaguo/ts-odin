// Dumps pragma-derived SourceFile fields in the format of `tsodin pragmas`.
// Reads paths on stdin, writes <outdir>/<index>.pragmas.
const ts = require("typescript");
const fs = require("fs");
const outdir = process.argv[2];
function dump(path) {
  const text = fs.readFileSync(path, "utf8");
  const byteAt = new Int32Array(text.length + 1);
  for (let i = 0, b = 0; i <= text.length; i++) {
    byteAt[i] = b;
    if (i === text.length) break;
    const c = text.charCodeAt(i);
    if (c < 0x80) b += 1; else if (c < 0x800) b += 2;
    else if (c >= 0xd800 && c <= 0xdbff) { b += 4; byteAt[++i] = b - 2; } else b += 3;
  }
  const sf = ts.createSourceFile(path, text, ts.ScriptTarget.Latest, false);
  const out = [];
  const refs = (tag, list) => list.forEach(r => {
    let l = `${tag} ${byteAt[r.pos]} ${byteAt[r.end]} ${r.fileName}`;
    if (r.resolutionMode !== undefined) l += ` mode=${r.resolutionMode === ts.ModuleKind.ESNext ? "ES_Next" : "Common_JS"}`;
    if (r.preserve) l += " preserve";
    out.push(l);
  });
  refs("path", sf.referencedFiles); refs("types", sf.typeReferenceDirectives); refs("lib", sf.libReferenceDirectives);
  if (sf.hasNoDefaultLib) out.push("nodefaultlib");
  if (sf.checkJsDirective) out.push(`checkjs ${sf.checkJsDirective.enabled} ${byteAt[sf.checkJsDirective.pos]} ${byteAt[sf.checkJsDirective.end]}`);
  if (sf.moduleName) out.push(`amdmodule ${sf.moduleName}`);
  for (const d of sf.amdDependencies) out.push(`amddep ${d.path} ${d.name || ""}`);
  for (const [k, n] of [["jsx", "Jsx"], ["jsxfrag", "Jsx_Frag"], ["jsximportsource", "Jsx_Import_Source"], ["jsxruntime", "Jsx_Runtime"]]) {
    let p = sf.pragmas.get(k);
    if (p) { p = Array.isArray(p) ? p[0] : p; out.push(`${n} ${p.arguments.factory || ""}`); }
  }
  const seen = new Set();
  for (const d of sf.commentDirectives || []) {
    if (seen.has(d.range.pos)) continue; seen.add(d.range.pos);
    out.push(`directive ${byteAt[d.range.pos]} ${byteAt[d.range.end]} ${d.type === 0 ? "Expect_Error" : "Ignore"}`);
  }
  for (const d of sf.parseDiagnostics) if ([1084, 1453, 2458].includes(d.code)) out.push(`E ${d.code} ${byteAt[d.start]} ${byteAt[d.start + d.length] - byteAt[d.start]}`);
  return out.join("\n") + (out.length ? "\n" : "");
}
const files = fs.readFileSync(0, "utf8").split("\n").filter(Boolean);
files.forEach((path, idx) => {
  let r; try { r = dump(path); } catch (e) { r = "crash\n"; }
  fs.writeFileSync(`${outdir}/${idx}.pragmas`, r);
});
