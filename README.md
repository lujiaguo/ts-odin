# ts-odin

用 [Odin](https://odin-lang.org) 重写的 TypeScript 编译器，对标 **TypeScript 5.9.3**。
结构参照官方 Go 移植版 [typescript-go](https://github.com/microsoft/typescript-go)，
逐模块对照 `src/compiler/*.ts` 移植：扫描器、解析器、绑定器、类型检查器、转换器、
发射器（JS / `.d.ts` / source map）、模块解析和 `tsc` 命令行都已实现。

产物是单个自包含的可执行文件 `tsodin`（`lib.*.d.ts` 已内嵌），用法与 `tsc` 相同。

## 当前状态

所有结果都与官方 `tsc 5.9.3` 对同一批 TypeScript 仓库测试用例（`tests/cases`）的输出逐字节对比。

| 测试集 | 内容 | 一致 / 总数 |
| --- | --- | --- |
| chklist / chklist2 / chklist3 / chklist4 | 类型检查诊断（错误码、位置、完整消息链） | 395/397 · 796/796 · 4560/4562 · 5283/5290 |
| jsdoclist | JS 文件 + JSDoc 类型检查 | 249/249 |
| JS 发射（8 组） | ES5/ES2015 降级、CommonJS/ESM/System 模块、装饰器、JSX、`using` 等 | 2479/2482 |
| DTS | `.d.ts` 声明发射 | 855/861 |
| AST | 解析树与官方逐节点对比 | 1185/1191 |
| CLI | `tsc` 命令行输出（tsconfig、常用参数、诊断格式） | 17/17 |

剩余差异主要是超长类型在错误消息里被截断成 `...` 的位置，以及少量循环推断的边角情况。

## 目录结构

| 路径 | 说明 |
| --- | --- |
| `compiler/scanner` | 词法扫描（含 JSX、JSDoc、正则字面量语法检查） |
| `compiler/parser`、`compiler/ast` | 解析器、AST 定义与工具函数 |
| `compiler/binder` | 符号、作用域、控制流图、JS 特殊赋值（`module.exports`、原型赋值等） |
| `compiler/checker` | 类型检查器、类型打印、声明发射所需的解析器接口 |
| `compiler/transformers` | TS 擦除、ESNext→ES5 降级、模块转换、装饰器、JSX、声明转换 |
| `compiler/emitter` | 打印器、source map |
| `compiler/program` | 程序构建、模块与类型引用解析（node10/node16/nodenext/bundler/classic）、选项校验 |
| `compiler/config` | `tsconfig.json` 解析（`extends`、`files`/`include`/`exclude`） |
| `cmd/tsodin` | 命令行入口 |
| `lib` | TypeScript 5.9.3 的 `lib.*.d.ts`（编译时内嵌） |
| `tools` | 与官方 TypeScript 对比的脚本 |

## 构建

需要 Odin（在 `dev-2025-11` 上测试）。

```sh
odin build cmd/tsodin -o:speed -out:tsodin     # 发布版
odin build cmd/tsodin -debug -out:tsodin_dbg   # 调试版（配合 gdb）
```

## 使用

```sh
./tsodin                      # 读取当前目录的 tsconfig.json 并编译
./tsodin -p path/to/tsconfig.json
./tsodin --noEmit src/a.ts    # 与 tsc 相同的命令行参数
./tsodin --version
```

调试子命令（输入为带 `// @option:` 指令的测试文件格式）：

```sh
./tsodin test <libdir> file.ts    # 打印诊断：文件 错误码 位置 长度 消息
./tsodin emit <libdir> file.ts    # 打印 JS 输出
./tsodin dts  <libdir> file.ts    # 打印 .d.ts 输出
./tsodin ast file.ts | tokens file.ts | bind file.ts | bench file.ts
```

## 与官方 TypeScript 对比

```sh
npm i typescript@5.9.3
LIB=node_modules/typescript/lib

# 类型检查诊断：用 tools/ref_check.js 生成参考输出，再逐个对比
node tools/ref_check.js $LIB refdir < list.txt
tools/diff_check.sh $LIB list.txt refdir outdir

# JS / .d.ts 发射
tools/diff_emit.sh $LIB list.txt refdir outdir [target=es5,module=commonjs]
CMD=dts tools/diff_emit.sh $LIB list.txt refdir outdir

# 其他：tools/diff_ast.sh、diff_bind.sh、diff_print.sh、diff_scanner.sh、diff_cli.sh
```

`list.txt` 每行一个 TypeScript 仓库 `tests/cases/**` 下的测试文件路径。

## 实现说明

- 源码位置统一用 UTF-8 字节偏移（与 typescript-go 一致）；对比脚本把官方的 UTF-16 偏移换算成字节。
- 单独的 UTF-16 代理项用 WTF-8 存储，发射时再转回 `\uXXXX`。
- 诊断消息、编译选项、目标特性表、发射辅助函数由 `tools/gen_*.{py,js}` 从官方源码生成。

## 许可

`lib/` 下的声明文件来自 TypeScript，遵循其 Apache-2.0 许可（见 `lib/LICENSE.txt`）。
