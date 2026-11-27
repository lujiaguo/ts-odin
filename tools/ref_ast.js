// Prints the syntax tree from the official TypeScript parser in the same
// format as `tsodin ast`: one node per line in forEachChild pre-order,
// "Kind pos end" with UTF-8 byte offsets. Usage: node tools/ref_ast.js <file>
const ts = require("typescript");
const fs = require("fs");
const path = process.argv[2];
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

const names = {};
for (const [name, v] of Object.entries(ts.SyntaxKind)) {
  if (typeof v === "number" && !/^(First|Last)/.test(name) && !(v in names)) names[v] = name;
}

const sf = ts.createSourceFile(path, text, ts.ScriptTarget.Latest, /*setParentNodes*/ false);
const out = [];
(function visit(n) {
  out.push(`${names[n.kind]} ${byteAt[n.pos]} ${byteAt[n.end]}`);
  ts.forEachChild(n, visit);
})(sf);
process.stdout.write(out.join("\n") + "\n");
if (sf.parseDiagnostics.length) process.stderr.write(`${sf.parseDiagnostics.length} parse diagnostics\n`);
