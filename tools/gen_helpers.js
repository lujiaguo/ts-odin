const fs=require("fs");
const src=fs.readFileSync(process.argv[2],"utf8");
const re=/^(?:export )?const (\w+): (?:Unscoped|Scoped)?EmitHelper = \{([\s\S]*?)^\};/gm;
let m; const helpers=[];
function helperString(input,...args){ return {parts:input.raw ? Array.from(input) : input, args}; }
const defs={};
let code="";
while((m=re.exec(src))){ helpers.push(m[1]); code+=`defs.${m[1]}={${m[2]}};\n`; }
// dependencies reference other helper consts: make them strings
code=code.replace(/dependencies: \[([^\]]*)\]/g,(s,a)=>`dependencies: [${a.split(",").map(x=>JSON.stringify(x.trim())).join(",")}]`);
eval(code);
const odinName=n=>n.replace(/([A-Z])/g,"_$1").toUpperCase().replace(/^_/,"");
let out="package transformers\n\n// Emit helper definitions, generated from TS factory/emitHelpers.ts by\n// tools/gen_helpers.js. Do not edit.\n\nimport \"core:strings\"\n\nimport \"../ast\"\n\n";
const order=[];
const visit=n=>{ if(order.includes(n))return; for(const d of (defs[n].dependencies||[])) visit(d); order.push(n); };
helpers.forEach(visit);
for(const n of order){
  const h=defs[n];
  if(typeof h.text!=="string"){
    // helperString: parts + unique names
    const parts=h.text.parts;
    out+=`@(private = "file")\n${n}_text :: proc(make_unique_name: proc(user: rawptr, name: string) -> string, user: rawptr) -> string {\n\tallocator := context.allocator\n\treturn strings.concatenate([]string{`;
    const items=[];
    for(let i=0;i<parts.length;i++){ items.push("`"+parts[i]+"`"); if(i<h.text.args.length) items.push(`make_unique_name(user, ${JSON.stringify(h.text.args[i])})`); }
    out+=items.join(", ")+"}, allocator)\n}\n\n";
  }
  out+=`${odinName(n)} := ast.Emit_Helper{\n\tname = ${JSON.stringify(h.name)},\n\tscoped = ${!!h.scoped},\n`;
  if(h.importName) out+=`\timport_name = ${JSON.stringify(h.importName)},\n`;
  if(h.priority!==undefined) out+=`\tpriority = ${h.priority},\n\thas_priority = true,\n`;
  if(typeof h.text==="string"){ if(h.text.includes("`")) throw new Error("backtick in "+n); out+="\ttext = `"+h.text+"`,\n"; }
  else out+=`\ttext_callback = ${n}_text,\n`;
  out+="}\n\n";
}
out+="@(init)\ninit_helper_dependencies :: proc \"contextless\" () {\n";
for(const n of order){ const h=defs[n]; if(h.dependencies&&h.dependencies.length){ out+=`\t@(static) ${n}_deps: [${h.dependencies.length}]^ast.Emit_Helper\n`; h.dependencies.forEach((d,i)=>{ out+=`\t${n}_deps[${i}] = &${odinName(d)}\n`; }); out+=`\t${odinName(n)}.dependencies = ${n}_deps[:]\n`; } }
out+="}\n";
fs.writeFileSync(process.argv[3],out);
console.log(order.length, "helpers");
