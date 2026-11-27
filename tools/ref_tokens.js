// Prints tokens from the official TypeScript scanner in the same format as
// `tsodin tokens`, with byte (UTF-8) offsets. Usage:
//   node tools/ref_tokens.js <file>   (needs `typescript` resolvable)
const ts = require("typescript");
const fs = require("fs");
const text = fs.readFileSync(process.argv[2], "utf8");

// UTF-16 index -> UTF-8 byte offset.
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

// Canonical names (SyntaxKind's reverse map returns marker aliases like FirstKeyword).
const names = {};
for (const [name, v] of Object.entries(ts.SyntaxKind)) {
  if (typeof v === "number" && !/^(First|Last)/.test(name) && !(v in names)) names[v] = name;
}

const scanner = ts.createScanner(ts.ScriptTarget.Latest, /*skipTrivia*/ true, ts.LanguageVariant.Standard, text);
const out = [];
for (;;) {
  const k = scanner.scan();
  out.push(`${names[k]} ${byteAt[scanner.getTokenStart()]} ${byteAt[scanner.getTokenEnd()]}`);
  if (k === ts.SyntaxKind.EndOfFileToken) break;
}
process.stdout.write(out.join("\n") + "\n");
