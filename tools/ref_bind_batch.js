// Binds each file with TypeScript's binder and dumps symbols, symbol tables,
// control flow graph, binder-owned node flags and bind diagnostics in the
// format printed by `tsodin bind`. Reads paths on stdin, writes
// <outdir>/<index>.bind. Usage:
//   find ... | node tools/ref_bind_batch.js <outdir> [options-json]
const ts = require("typescript");
const fs = require("fs");
const outdir = process.argv[2];
const options = JSON.parse(process.argv[3] || "{}");
const names = {};
for (const [name, v] of Object.entries(ts.SyntaxKind)) {
  if (typeof v === "number" && !/^(First|Last)/.test(name) && !(v in names)) names[v] = name;
}
const F = ts.NodeFlags;
const BIND_FLAGS = F.ExportContext | F.ContainsThis | F.HasImplicitReturn | F.HasExplicitReturn | F.HasAsyncFunctions;

function dump(path) {
  const text = fs.readFileSync(path, "utf8");
  const byteAt = new Int32Array(text.length + 1);
  for (let i = 0, b = 0; i <= text.length; i++) {
    byteAt[i] = b;
    if (i === text.length) break;
    const c = text.charCodeAt(i);
    if (c < 0x80) b += 1;
    else if (c < 0x800) b += 2;
    else if (c >= 0xd800 && c <= 0xdbff) { b += 4; byteAt[++i] = b - 2; }
    else b += 3;
  }
  const sf = ts.createSourceFile(path, text, ts.ScriptTarget.Latest, false);
  ts.bindSourceFile(sf, options);
  const out = [];
  const nd = n => n ? `${names[n.kind]}@${byteAt[n.pos]}` : "-";
  const symIds = new Map(), symQueue = [];
  const sid = s => {
    if (!s) return "-";
    if (!symIds.has(s)) { symIds.set(s, symIds.size + 1); symQueue.push(s); }
    return "#" + symIds.get(s);
  };
  const flowIds = new Map(), flowQueue = [];
  const fid = f => {
    if (!f) return "-";
    if (!flowIds.has(f)) { flowIds.set(f, flowIds.size + 1); flowQueue.push(f); }
    return "f" + flowIds.get(f);
  };
  const sname = s => String(s).replace(/^__#\d+@/, "__#@");
  const tbl = t => {
    if (!t) return "-";
    const parts = [];
    t.forEach((s, k) => parts.push(`${sname(k)}=${sid(s)}`));
    return "{" + parts.join(",") + "}";
  };
  (function visit(n) {
    let line = nd(n);
    const f = n.flags & BIND_FLAGS;
    if (f) line += ` f=${f.toString(16)}`;
    if (n.symbol) line += ` sym=${sid(n.symbol)}`;
    if (n.localSymbol) line += ` local=${sid(n.localSymbol)}`;
    if (n.locals) line += ` locals=${tbl(n.locals)}`;
    if (n.flowNode) line += ` flow=${fid(n.flowNode)}`;
    if (n.endFlowNode) line += ` end=${fid(n.endFlowNode)}`;
    if (n.returnFlowNode) line += ` ret=${fid(n.returnFlowNode)}`;
    if (n.fallthroughFlowNode) line += ` fall=${fid(n.fallthroughFlowNode)}`;
    if (n.flowNodeWhenTrue) line += ` wt=${fid(n.flowNodeWhenTrue)}`;
    if (n.flowNodeWhenFalse) line += ` wf=${fid(n.flowNodeWhenFalse)}`;
    if (n.possiblyExhaustive) line += ` exhaustive`;
    out.push(line);
    ts.forEachChild(n, visit);
  })(sf);
  if (sf.jsGlobalAugmentations) out.push(`globals ${tbl(sf.jsGlobalAugmentations)}`);
  for (let i = 0; i < symQueue.length; i++) {
    const s = symQueue[i];
    let line = `#${i + 1} ${sname(s.escapedName)} ${(s.flags >>> 0).toString(16)}`;
    line += ` decls=[${(s.declarations || []).map(nd).join(",")}] value=${nd(s.valueDeclaration)}`;
    if (s.parent) line += ` parent=${sid(s.parent)}`;
    if (s.exportSymbol) line += ` export=${sid(s.exportSymbol)}`;
    if (s.members) line += ` members=${tbl(s.members)}`;
    if (s.exports) line += ` exports=${tbl(s.exports)}`;
    if (s.globalExports) line += ` global=${tbl(s.globalExports)}`;
    if (s.constEnumOnlyModule !== undefined) line += ` constEnumOnly=${s.constEnumOnlyModule}`;
    out.push(line);
  }
  for (let i = 0; i < flowQueue.length; i++) {
    const f = flowQueue[i];
    let line = `f${i + 1} ${f.flags.toString(16)}`;
    if (f.flags & ts.FlowFlags.SwitchClause) {
      line += ` switch=${nd(f.node.switchStatement)} ${f.node.clauseStart}-${f.node.clauseEnd}`;
    } else if (f.flags & ts.FlowFlags.ReduceLabel) {
      line += ` target=${fid(f.node.target)} reduced=[${f.node.antecedents.map(fid).join(",")}]`;
    } else if (f.node) {
      line += ` node=${nd(f.node)}`;
    }
    if (Array.isArray(f.antecedent)) line += ` ante=[${f.antecedent.map(fid).join(",")}]`;
    else if (f.antecedent) line += ` ante=${fid(f.antecedent)}`;
    out.push(line);
  }
  const diag = (d, tag) => `${tag} ${d.code} ${byteAt[d.start]} ${byteAt[d.start + d.length] - byteAt[d.start]} ${ts.flattenDiagnosticMessageText(d.messageText, " ")}`;
  for (const d of sf.bindDiagnostics) out.push(diag(d, "E"));
  for (const d of sf.bindSuggestionDiagnostics || []) out.push(diag(d, "S"));
  return out.join("\n") + "\n";
}

const files = fs.readFileSync(0, "utf8").split("\n").filter(Boolean);
files.forEach((path, idx) => {
  let r;
  try { r = dump(path); } catch (e) { r = "crash\n"; }
  fs.writeFileSync(`${outdir}/${idx}.bind`, r);
});
