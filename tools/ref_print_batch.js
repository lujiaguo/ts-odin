// Reference printer output: reads file paths on stdin, writes <outdir>/<i>.js
// with ts.createPrinter().printFile(sourceFile) (identity printing).
const ts = require("typescript");
const fs = require("fs");
const outdir = process.argv[2];
const files = fs.readFileSync(0, "utf8").split("\n").filter(Boolean);
const printer = ts.createPrinter({ newLine: ts.NewLineKind.LineFeed });
files.forEach((path, idx) => {
  try {
    const text = fs.readFileSync(path, "utf8");
    const kind = /\.tsx$/.test(path) ? ts.ScriptKind.TSX : /\.jsx?$/.test(path) ? ts.ScriptKind.JS : ts.ScriptKind.TS;
    const sf = ts.createSourceFile(path, text, ts.ScriptTarget.Latest, true, kind);
    fs.writeFileSync(`${outdir}/${idx}.js`, printer.printFile(sf));
  } catch (e) { fs.writeFileSync(`${outdir}/${idx}.js`, "CRASH " + e.message); }
});
