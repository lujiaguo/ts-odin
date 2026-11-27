# ts-odin

用 [Odin](https://odin-lang.org) 重写 TypeScript 编译器。结构上参照官方 Go 移植版
（[typescript-go](https://github.com/microsoft/typescript-go)），逐模块对照 `src/compiler/*.ts` 移植。
源码位置统一用 UTF-8 字节偏移（与 typescript-go 一致）。

## 路线图

| 阶段 | 模块 | 状态 |
| --- | --- | --- |
| 1 | 扫描器 `compiler/scanner` | ✅ 与 tsc 5.9 逐 token 对比一致 |
| 2 | AST + 解析器 `compiler/ast`、`compiler/parser` | 下一步 |
| 3 | 绑定器（符号、作用域、控制流） | |
| 4 | 类型检查器 | |
| 5 | 发射器（JS 输出、`.d.ts`） | |
| 6 | CLI、`tsconfig.json`、多文件程序 | |

## 构建与测试

需要 Odin（在 `dev-2025-11` 上测试）。

```sh
odin test compiler/scanner -vet -strict-style   # 单元测试
odin build cmd/tsodin -o:speed                  # 构建 CLI
./tsodin tokens file.ts                         # 打印 token
./tsodin bench file.ts                          # 扫描速度
```

### 与官方 TypeScript 对比

`tools/diff_scanner.sh` 用官方扫描器（`ts.createScanner`）和 `tsodin tokens` 扫描同一批文件，
逐行对比 token 类型和位置：

```sh
npm i typescript@5.9.3
NODE_PATH=$PWD/node_modules tools/diff_scanner.sh node_modules/typescript
```

## 扫描器现状

已实现：全部标点与关键字（含 `satisfies`、`accessor`、`using`、`defer`）、Unicode 标识符和
`\u` 转义、私有标识符 `#x`、数字（十/十六/八/二进制、分隔符、BigInt、旧式八进制）、字符串转义
（含代理对）、模板字面量及 `re_scan_template_token`、正则 `re_scan_slash_token`、
`re_scan_greater_token`、注释/JSDoc 标记、shebang、合并冲突标记、`look_ahead`/`try_scan`。

待办：JSX 扫描（`re_scan_jsx_token` 等）、JSDoc 扫描、注释指令（`@ts-ignore`）、
非整数数字的 `Number#toString` 规范化、超过 2^64 的十六进制数值。
