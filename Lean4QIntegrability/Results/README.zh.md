# 提交证明

[English](README.md) | 中文

交付物是一条已生成命题或其中一个引理的 Lean 证明，放在 `Lean4QIntegrability/Results/<Model>/<Criterion>/`，人工或 Agent 均可。从[当前状态](../../STATUS.zh.md)的「待证明的命题」中选一个目标。

## 认领

命题可以先于证明合并。要认领它，在任务 Issue 中写明目标名、对应的 Git 提交和准备负责的整条定理或引理。尚无 Issue 时可用 **认领形式化或证明** 表单。已登记的证明见[验证目标目录](../../verifier/targets/)，验收记录是 `catalog/results/` 下以目标名命名的 JSON 文件。

## 要证明什么

生成器为 `holds` 写出 `Claim`，为 `fails` 写出 `FailsClaim`。两者共用三项义务。[公共接口](../Core/Catalog/Basic.lean)

| 义务 | 含义 |
| --- | --- |
| `nonempty` | 参数域非空 |
| `applicable` | 参数域内的每个模型都落在判据的适用范围内 |
| `satisfies` | 对每组参数，`holds` 证明判别条件，`fails` 证明该条件的否定 |

`not_applicable` 生成 `NotApplicableClaim`，只有两项义务：`nonempty`，以及 `outside`，即对每组参数证明模型不在判据的适用范围内。[定义](../Core/Catalog/NotApplicable.lean)

证明 `holds` 或 `fails` 时先完成 `applicable`。如果它证不出来，而且能证明其否定，说明登记、模型表述、判据的适用范围和所引文献中至少有一处有误，不要继续证明 `satisfies`。先按[贡献指南](../../CONTRIBUTING.zh.md#审核和报错)「审核和报错」中「与文献或登记不符的结果」一行报告，查明出错的一处并修正。确认判据确实不适用后，再把登记改为 `not_applicable`，写法见[预期结果指南](../../tasks/registry/README.zh.md#判据不适用)。

可以直接证明判别条件，也可以引用知识库中已有的定理和 `Knowledge/` 中已有的证明工具。证明自己用到的引理和工具放在本目录，随证明一起提交，不放进 `Core/`，也不放进 `Knowledge/`。

`Knowledge/` 和知识库只在有人决定收录时才增加条目，脚本和 Agent 不自动往里添加。认为某条引理值得收录时，在 PR 中说明，由维护者决定。CI 的 `knowledge` 任务会拦下 `Knowledge/` 中没有维护者签批的新增声明。[收录流程](../Knowledge/README.md) · [知识库](../../catalog/knowledge/README.zh.md)

## 关系的证明

登记的关系也有生成的命题，列在[当前状态](../../STATUS.zh.md#关系)的「关系」一节，证明的登记和验收与预期结果相同。

| 关系 | 命题的内容 | 证明放在 |
| --- | --- | --- |
| 模型之间的特化 | `Model.Specializes`，三项义务是特例子域非空、参数映射把特例子域送进一般子域、两端的链族在特例子域上相等 | `Lean4QIntegrability/Results/<Model>/Specializations.lean`，模型取特例一端 |
| 判据之间的蕴含或互斥 | `Criterion.Implies` 或 `Criterion.Excludes`，每种边界一条 | `Lean4QIntegrability/Results/Relations/<id>/` |
| 一组判据对模型子域的覆盖 | `Criterion.Covers`，所列的每种边界一条，两项义务是子域非空、子域取到的每个链族都在至少一条判据的适用范围内并满足它 | `Lean4QIntegrability/Results/Relations/<id>/` |

两端是同一模型的特化用 `Model.Specializes.of_subset` 从子域非空和子域包含证明。

关系从定稿的预期结果推出、又不需要其他条件的结论，命题和证明都由生成器写出，不用手写证明。两个前提都登记了证明之后，它和登记的证明一样须有验收记录：状态页的「待验收的证明」给出命令，补齐最后一个前提的 PR 附上这份记录，缺少时 CI 的 `core` 任务失败。要改用自己的证明时，在 `verifier/targets/` 中为这个目标登记 `proof`，它优先于生成的证明。[关系怎样传递结论](../../tasks/registry/relations/README.zh.md)

## 怎么提交

- 提交可审阅的 Lean 源码。一个可独立表述的引理也可以单独提 PR，它同样放在本目录。
- 搜索脚本或证书生成程序放在 `solving/`，并说明如何复现。
- PR 写明任务、入口定理、证明思路及参与者分工。使用 Agent 时可注明其负责的部分。
- `lake build` 编译本目录下的每个 Lean 文件，新文件不必在根模块 `Lean4QIntegrability.lean` 中导入。
- 对完整的注册任务和关系，新建 `verifier/targets/<target>.toml`，文件名是目标名，内容是下面这样的 `proof_module` 和 `proof` 两行。每个目标一个文件，两份提交不会改到同一个文件。目标命题由生成器提供，不在这里重写。文件只含这两行：出现其他字段时，`python3 tasks/generate.py --check` 和验证器都会拒绝。同一个 PR 须附上验证器写出的 `catalog/results/<target>.json`。登记了 `proof` 却没有验收记录时，CI 的 `core` 任务失败。验收记录背后没有登记的证明时，它同样失败。PR 新增或修改的每份验收记录都由它重放。

```toml
proof_module = "Lean4QIntegrability.Results.XXZ.ReshetikhinCondition.XXX"
proof = "Lean4QIntegrability.Results.XXZ.ReshetikhinCondition.periodicXXX"
```

## 提交前检查

将 `TARGET` 换成实际的验收目标名。首次安装环境见[本地复现](../../docs/local_setup.zh.md)。

```sh
python3 tasks/generate.py --check
lake build --wfail
python3 verifier/check.py TARGET --self-test --receipt catalog/results/TARGET.json
python3 tasks/status.py
```

验证器对照独立生成的目标命题、检查公理并在独立进程中重放证明。它先确认对照目标陈述的就是生成的声明本身，被导入的模块无法改变这个名字的所指。`--self-test` 另外确认它会拒绝占位证明、未授权的公理和被替换的命题，并把这三项记入验收记录。CI 重放时带同一个选项，缺少这三项的验收记录须重新生成。[验证器](../../verifier/check.py)

贡献者也可以不经过仓库源码，只提交 Lean 环境的导出。设 `Submission.lean` 中有一个名为 `submission`、类型为生成声明的定理。下面的命令编译它，用 `leanexport` 把定理和它引用的定义导出为 NDJSON，再把这份导出交给同一个目标。

```sh
work_dir=$(mktemp -d)
lake env lean -o "$work_dir/Submission.olean" Submission.lean
lake env lean --run verifier/Compare.lean targets > "$work_dir/constants"
LEAN_PATH="$work_dir" lake env xargs leanexport Submission -- \
  < "$work_dir/constants" > "$work_dir/submission.ndjson"
python3 verifier/check.py TARGET --submission-export "$work_dir/submission.ndjson" \
  --receipt "$work_dir/external.json"
```

## 合并之后

维护者核对 PR 中的目标与发布版本，并在本地重放证明。若要调整命题的假设或内容，先让相关的表述和命题接受审核，再对新目标验收。通过验收的 JSON 放入 `catalog/results/`，重新生成状态页后该条预期结果显示为已验收。
