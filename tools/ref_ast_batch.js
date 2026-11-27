// Batch version of ref_ast.js: reads file paths (one per line) on stdin and
// writes <outdir>/<index>.ref for each. Usage:
//   find ... | node tools/ref_ast_batch.js <outdir>
const ts = require("typescript");
const fs = require("fs");
const outdir = process.argv[2];
const names = {};
for (const [name, v] of Object.entries(ts.SyntaxKind)) {
  if (typeof v === "number" && !/^(First|Last)/.test(name) && !(v in names)) names[v] = name;
}
// NodeFlags set by the parser (binder/checker-owned bits excluded)
const F = ts.NodeFlags;
const FLAG_MASK = F.Let | F.Const | F.Using | F.NestedNamespace | F.Namespace | F.OptionalChain |
  F.GlobalAugmentation | F.DisallowInContext | F.YieldContext | F.DecoratorContext | F.AwaitContext |
  F.DisallowConditionalTypesContext | F.ThisNodeHasError | F.JavaScriptFile | F.Ambient | F.InWithStatement;
const files = fs.readFileSync(0, "utf8").split("\n").filter(Boolean);
files.forEach((path, idx) => {
  try {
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
  const out = [];
  (function visit(n) {
    let line = `${names[n.kind]} ${byteAt[n.pos]} ${byteAt[n.end]}`;
    if (n.kind === ts.SyntaxKind.NumericLiteral || n.kind === ts.SyntaxKind.BigIntLiteral) line += ` ${n.text}`;
    const f = n.flags & FLAG_MASK;
    if (f) line += ` f=${f.toString(16)}`;
    out.push(line);
    ts.forEachChild(n, visit);
  })(sf);
  fs.writeFileSync(`${outdir}/${idx}.ref`, out.join("\n") + "\n");
  fs.writeFileSync(`${outdir}/${idx}.referr`, String(sf.parseDiagnostics.length));
  fs.writeFileSync(`${outdir}/${idx}.diag`, sf.parseDiagnostics.map(d =>
    `${d.code} ${byteAt[d.start]} ${byteAt[d.start + d.length] - byteAt[d.start]} ${ts.flattenDiagnosticMessageText(d.messageText, " ")}`).join("\n") + "\n");
  } catch (e) {
    fs.writeFileSync(`${outdir}/${idx}.ref`, "");
    fs.writeFileSync(`${outdir}/${idx}.referr`, "crash");
    fs.writeFileSync(`${outdir}/${idx}.diag`, "crash\n");
  }
});
