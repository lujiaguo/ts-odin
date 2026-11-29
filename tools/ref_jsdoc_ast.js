// Like ref_ast.js, but parses as a JS file and also prints each node's
// JSDoc comments (node.jsDoc) right after the node, with their comment text.
// Matches `tsodin ast` on .js files. Usage: node tools/ref_jsdoc_ast.js <file>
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
names[ts.SyntaxKind.JSDoc] = "JSDoc";
names[ts.SyntaxKind.JSDocTag] = "JSDocUnknownTag";

const sf = ts.createSourceFile(path, text, ts.ScriptTarget.Latest, false, ts.ScriptKind.JS);
const out = [];
const skip = new Set([ts.SyntaxKind.JSDocText, ts.SyntaxKind.JSDocLink, ts.SyntaxKind.JSDocLinkCode, ts.SyntaxKind.JSDocLinkPlain]);
(function visit(n) {
  if (skip.has(n.kind)) return;
  let line = `${names[n.kind]} ${byteAt[n.pos]} ${byteAt[n.end]}`;
  if (n.kind === ts.SyntaxKind.NumericLiteral || n.kind === ts.SyntaxKind.BigIntLiteral) line += ` ${n.text}`;
  const f = n.flags & 0x60fe86f;
  if (f) line += ` f=${f.toString(16)}`;
  if (n.kind >= ts.SyntaxKind.FirstJSDocNode && n.kind <= ts.SyntaxKind.LastJSDocNode && typeof n.comment === "string" && n.comment) {
    line += ` c=${JSON.stringify(n.comment)}`;
  }
  out.push(line);
  if (n.jsDoc) for (const j of n.jsDoc) visit(j);
  ts.forEachChild(n, visit);
})(sf);
process.stdout.write(out.join("\n") + "\n");
