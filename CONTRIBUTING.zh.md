# 参与 Lean4QIntegrability

[English](CONTRIBUTING.md) | 中文

每类贡献有一页独立的指南，放在对应的目录里。在下表中找到你要做的事，从链接的那一页读起，它会链接到这项贡献要用到的表述、术语对照和其他页面。表中的指南和状态页都有中英文两版，各复核指南目前只有中文。

| 我要提交 | 交付物 | 指南 |
| --- | --- | --- |
| 模型的自然语言表述 | `catalog/models/` 下的一份 Markdown | [提交模型的自然语言表述](catalog/models/README.zh.md) |
| 判据的自然语言表述 | `catalog/criteria/` 下的一份 Markdown | [提交判据的自然语言表述](catalog/criteria/README.zh.md) |
| 模型的 Lean 表述 | Lean 源码和模型文档旁的 TOML 映射 | [提交模型的 Lean 表述](Lean4QIntegrability/Models/README.zh.md) |
| 判据的 Lean 表述 | Lean 源码和判据文档旁的 TOML 映射 | [提交判据的 Lean 表述](Lean4QIntegrability/Criteria/README.zh.md) |
| 预期结果 | 任务注册表中的一条 `[[task]]` | [提交预期结果](tasks/registry/README.zh.md) |
| 模型之间的精确特化 | 任务注册表中的一条 `[[specialization]]` | [提交模型之间的特化](tasks/registry/specializations.zh.md) |
| 判据之间的关系（`implies`、`excludes`、`covers`） | 知识库中的一份文档，和文档旁 TOML 中的 `[relation]` 表 | [判据之间的关系](catalog/knowledge/README.zh.md#判据之间的关系) |
| 证明 | 可编译的 Lean 源码和验收目标中的入口 | [提交证明](Lean4QIntegrability/Results/README.zh.md) |

预期结果背后的见证或论证写在该条目的 `summary` 里。[知识库](catalog/knowledge/README.zh.md)收录独立成立的定理：引理、可复用的见证和不属于以上四种关系的定理。它只在维护者决定收录时增加条目，想提议收录时在 Issue 或 PR 中说明。

这些贡献前后相接，每一步都可以由不同的人完成。

1. **写表述。** 每个模型和每条判据先有自然语言表述，即用数学符号和文字写成的严谨表述。
2. **形式化。** 贡献者把自然语言表述写成 Lean 表述。
3. **登记预期结果。** 预期结果断言某个模型在给定边界和给定参数子域上满足或不满足某条判据。它可以先以草稿登记，引用的模型和判据都有完整的自然语言表述后才能定稿。
4. **证明。** 定稿后，待模型、子域和判据都有 Lean 表述，[生成器](tasks/generate.py)自动生成 Lean 命题。贡献者证明该命题，并提交验收。

## 当前状态和下一步

[当前状态](STATUS.zh.md)由脚本从各登记文件汇总，列出每个模型、判据和预期结果走到了哪一步，以及每一步有哪些待办。每个清单开头说明其中的条目还缺什么，并链接到对应的指南。每个待办后面标出有几条预期结果在等它。认领时从这些清单中选一项即可。

状态页提交在仓库里，方便在 GitHub 上直接浏览，但贡献不改动它们。每次合并到 `main` 后，由 CI 重新生成并提交。预期结果的注册表文字包含两种语言，见[双语文档规则](docs/i18n/README.zh.md#预期结果字段)。

```sh
python3 tasks/status.py
python3 tasks/status.py --check
python3 tasks/status.py --json
```

不带参数或带 `--check` 时，脚本生成 `STATUS.md`、`STATUS.zh.md`，以及 `catalog/models/` 和 `catalog/criteria/` 下的一览页 `INDEX.md`、`INDEX.zh.md`，但不写入。无法生成时报错，并列出合并后会更新的页面。`--diff` 显示它们会怎样变化。`--json` 输出英文状态数据，`--json --lang zh` 输出中文版。

改动中不要包含这些页面，这样两个同时打开的 PR 不会在它们上冲突。改动了它们的提交会被 CI 拒绝，并给出恢复的命令。只有合并后的 CI 运行使用 `--write`。

## 通用约定

- 资料来自文献时，注明原作者及可定位的公式、定理或章节。原创构造、猜想和文献已证结果分别说明。文献作者列在模型文档或判据文档的「来源与依据」中。被引用的每篇文献在[文献库](catalog/references/README.zh.md)中有一个条目，引用时写它的键名，例如 `Chiba2024`。新文献在首次引用它的 PR 中加入文献库。引用文献是建议，不是要求。
- 贡献可以用任一语言撰写。对于双语范围内的 Markdown 页面，同一个 PR 提供另一版。CI 只检查配对，不做翻译。模型和判据的自然语言表述、它们的模板和指南，知识库的定理文档，以及本贡献指南，须在合并前有中英文两版，并按[双语文档规则](docs/i18n/README.zh.md)记录核对过的文档对。在本仓库工作的 agent 遵循 [AGENTS.md](AGENTS.md)。
- 通过表单投稿时，维护者或认领者可以代为整理成 PR，并在 PR 上链接原 Issue、注明提出者。
- 完整模型表述的新增和修改经过格式检查、两次独立盲重建和来源核对。盲重建指一个只看到表述的独立会话把模型重写成程序。复核运行者在 PR 中附签名回执，记录复核的输入和结论。需要人工裁决的条件见[模型复核流程](tasks/model_review/README.md)。审核者把领域意见留在同一个 PR。
- 完整判据表述的新增和修改经过格式检查、两次独立的谓词盲重建和揭题审核。复核运行者在 PR 中附签名回执。证据齐全且一致即可自动通过。需要人工裁决的条件见[判据复核流程](tasks/criterion_review/README.md)。
- CI 的 `lean-review` 检查对照已审核的英文表述，重放每个已登记 Lean 表述的签名复核记录：每个模型和判据的每种登记边界，以及有回执的每个参数子域。PR 只重放其改动涉及的复核记录，合并后再重放全部。新增 Lean 登记须在同一个 PR 中补齐复核，即每种登记边界的对象目录和签名回执。[Lean 表述复核流程](tasks/lean_review/README.md)
- 提交模型或判据的 Lean 表述的 PR 不修改共用的复核工具，包括同族复核对象共用的文件。提交暴露出它们的缺陷时，修复单独提交一个 PR，带回归测试，并先于该提交合并。这样签发回执的工具不是提交者改过的。

## 需要签名的检查

一部分检查只有在 PR 中有签名回执或签批后才通过。签名用的私钥由复核运行者和领域审核者保管，目前都是维护者。贡献者不运行签发和签批的命令。

| 贡献 | 等待签名的检查 | 谁签名 |
| --- | --- | --- |
| 预期结果，模型或判据表述的草稿，证明 | 无 | 无 |
| 特化，不带额外前提的判据关系 | 通常没有。关系的定义 `Model.Specializes`、`Criterion.Implies`、`Criterion.Excludes` 或 `Criterion.Covers`（连同 `Model.range`）第一次被命题用到时，`relations` 等待 | 维护者签批该定义 |
| 带额外前提的判据关系 | `relations` | 维护者签批前提谓词 |
| 完整的模型表述 | `model-review` | 复核运行者签发回执。复核要求人工裁决时，另加领域审核者的签批 |
| 完整的判据表述 | `criterion-review` | 同上 |
| 模型或判据的 Lean 表述，含每种边界和每个参数子域 | `lean-review` | 同上 |
| `Lean4QIntegrability/Knowledge/` 中新增的声明 | `knowledge` | 维护者签批 |

提交需要签名的贡献时，照常开 PR，并在描述中写明哪些检查在等签名。等待期间这些检查和 `merge-gate` 显示失败，检查的输出说明还缺什么。这不是提交的错误。维护者运行复核，把签名回执和签批推送到 PR 的分支，所以请保留 PR 页面上的「Allow edits by maintainers」选项。组织名下的 fork 没有这个选项，这时维护者在主仓库的分支上接着做，在新的 PR 中链接原 PR 并注明贡献者。

首次向本仓库提交 PR 时，CI 在维护者批准后才开始运行。

任何人都可以在本地核对已有的签名。CI 信任的公钥记在 [tasks/trusted_keys.toml](tasks/trusted_keys.toml)，`eval "$(python3 tasks/trusted_keys.py)"` 把它们载入当前 shell，之后各复核指南中校验和重放回执的命令即可运行。

## PR 与合并

- 分支按改动命名，例如 `register-xxz-zerofield-reshetikhin`。PR 的标题和描述用中文或英文均可，按 [PR 模板](.github/pull_request_template.md)的三个标题填写：贡献内容、请审核者核对、验证依据（实际运行的命令及结果）。模板目前只有中文。
- 每个 PR 都运行 CI。其余检查全部通过后，`merge-gate` 检查通过。改动没有触及的检查会被跳过，`merge-gate` 把它算作通过。
- `merge-gate` 通过后由维护者合并，使用合并提交（merge commit）。合并后 GitHub 删除该分支，CI 重新生成状态页。

## Lean 代码检查

Lean 源码须在 `lake build --wfail` 下零警告通过，CI 执行同一条命令。规则写在 [lakefile.toml](lakefile.toml)：启用 mathlib 标准 linter 集，暂不检查文件头和 100 字符行宽。人工与 Agent 提交的代码适用同一套规则。

- 修复警告时保留定理的陈述和假设。linter 指出陈述中有多余的假设时，在 PR 中提出，由审核者决定是否修改。
- 不为消除警告而关闭规则。确需例外时，用 `set_option linter.<rule> false in` 限定到单条声明，并在上一行注明原因。
- `Lean4QIntegrability/Tasks/` 下的文件由生成器产生，其中的警告通过修改[生成器](tasks/generate.py)解决。
- 修改已验收的证明，即使不改动命题，也会改变回执中的 `proof_sha256`，须重新运行验证器并更新 `catalog/results/` 中对应的记录。

## 审核和报错

| 审核或报告的对象 | 请说明什么 |
| --- | --- |
| 自然语言表述 | 指出需要修改的公式、参数、边界或量词，列出原文位置或反例。 |
| Lean 忠实性 | 链接自然语言表述与对应的 Lean 声明，指出 Lean 表述增加、遗漏或改变了哪一项条件。 |
| 实现与验收 | 给出提交版本、目标名、最短复现命令和实际输出。修复 PR 链接该报告，并说明重新验收了哪些目标。 |
| 与文献或登记不符的结果 | 链接登记条目并列出原文位置。给出已证明的 Lean 命题，或最小的反例及其尺寸、边界和参数。能判断时，说明分歧出在哪一层：文献、自然语言表述、Lean 表述，还是登记的范围。 |

最后一类本身就是一项发现：它说明文献、自然语言表述、Lean 表述或登记的范围中至少有一处有问题。请先报告，再修改登记，修正才能落在出问题的那一层。修复 PR 链接该报告。

如果想和大家交流，或对项目的核心流程有意见或建议，欢迎加入我们的 [Discord 群组](https://discord.gg/MjvGh2Tsw)讨论，也可以直接给 Yupeng Wang 发邮件（`yupeng.wang [at] ista [dot] ac [dot] at`）。
