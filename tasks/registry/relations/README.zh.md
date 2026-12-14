# 关系怎样传递结论

[English](README.md) | 中文

本页写给审核者：登记的关系怎样把一条预期结果传到另一个子域或另一条判据，以及推得的结论与已有登记不同时怎么判断。状态页按本页的规则列出推得的结论，并标出与已有登记不同的行。[Lean 定义](../../../Lean4QIntegrability/Core/Catalog/Relation.lean)

两类关系分开登记，各自的填写方法见所在的指南。

| 关系 | 登记在哪里 | 指南 |
| --- | --- | --- |
| 模型的精确特化 | 特例一端模型的注册表文件 `tasks/registry/<model>.toml` 中的一条 `[[specialization]]` | [提交模型之间的特化](../specializations.zh.md) |
| 判据的蕴含（`implies`）、互斥（`excludes`）和覆盖（`covers`） | 一份知识库文档，加上文档旁 TOML 中的 `[relation]` 表 | [判据之间的关系](../../../catalog/knowledge/README.zh.md#判据之间的关系) |

其他关系只写成[知识库](../../../catalog/knowledge/README.zh.md)的定理，例如幺正等价、对偶、$H\to aH+b$、跨边界的比较，以及两端各带一组条件的一般命题。判据在这些变换下是否不变要逐条证明，不能当作无条件的传递规则。

## 登记之后

登记只说明有人断言这条关系。两端所需的 Lean 声明齐备后，生成器为它写出自己的命题：特化是一条 `Model.Specializes`，蕴含和互斥在每种边界上是一条 `Criterion.Implies` 或 `Criterion.Excludes`，覆盖在它列出的每种边界上是一条 `Criterion.Covers`。称一条关系「已验收」，须有这条命题的证明和对应的验收记录，登记证明、运行验证器和 CI 重放的要求都与预期结果相同。[提交证明](../../../Lean4QIntegrability/Results/README.zh.md)

| 关系 | 命题 | 验收目标 | 证明放在 |
| --- | --- | --- | --- |
| 特化 | `Tasks.Specializations.<Model>.<boundary>.<condition>_to_<GeneralModel>_<generalCondition>` | `<Model>_<boundary>_<condition>_specializes_<GeneralModel>_<generalCondition>` | `Lean4QIntegrability/Results/<Model>/Specializations.lean` |
| 判据关系 | `Tasks.Relations.<id>.<boundary>` | `<id>_<boundary>` | `Lean4QIntegrability/Results/Relations/<id>/` |

关系可以先于证明合并，状态页把它列在「待证明的命题」。

由关系推出的结论是推论，不必再登记一条 `[[task]]`。例如一般子域上已登记 `holds`，又登记了特化，特例子域上的 `holds` 即可按下一节的表读出。下一节的表中「还需要什么」为「无」的结论，在没有登记同一命题时由生成器生成命题。起点和关系都登记了证明之后，生成器用对应的传递定理写出它的证明，运行验证器即可验收。这时推论和登记的证明一样须有验收记录：补齐最后一个前提的 PR 附上它，缺少时 CI 的 `core` 任务失败并给出命令。验收记录同样由 CI 重放。还需要额外前提或适用范围的结论不生成命题，要证明它时先登记一条预期结果。同一组合已有人工登记时，状态页把它和推得的结论按「出现不同结论时怎么判断」比较。

## 定义和前提谓词的签批

关系的命题由生成器拼出。它引用的模型、判据和参数域各有自己的 Lean 复核，另有两样 Lean 文字没有，由维护者签批。[检查脚本](../../check_relations.py)

| 签批什么 | 核对什么 | 何时重新签批 |
| --- | --- | --- |
| 关系本身的定义：`Model.Specializes`、`Criterion.Implies`、`Criterion.Excludes` 或 `Criterion.Covers`，以及写出覆盖范围的 `Model.range` | 与[特化指南](../specializations.zh.md)「一条特化断言什么」或[知识库](../../../catalog/knowledge/README.zh.md#判据之间的关系)「含义」逐项一致。覆盖的含义在[「覆盖」](../../../catalog/knowledge/README.zh.md#覆盖)一节 | 首次有命题用到它时，以及[接口快照](../../../Lean4QIntegrability/Core/interface.json)中它的摘要改变之后 |
| 判据关系的前提谓词 | 与知识库文档「前提」一节的编号前提逐项一致 | 每条关系一次，以及谓词所在的源文件改变之后 |

CI 的 `relations` 任务运行 `python3 tasks/check_relations.py --check`。已生成的命题用到没有签批的定义或谓词时失败，并列出等待签批的项目。贡献者和 Agent 不运行签批命令。

```sh
eval "$(python3 tasks/trusted_keys.py)"
python3 tasks/check_relations.py --approve --reviewer "$reviewer" --reason "$reason" --key "$human_signing_key"
python3 tasks/check_relations.py --check
```

签批记录追加到 `catalog/relation_reviews/approvals.json`，随 PR 提交。用 CI 不信任的密钥签批会被拒绝，不留下记录。

跨模型特化的参数映射 `map_lean` 不需要签批。`Model.Specializes` 对任何映射都给出同一条传递定理，映射写错时证不出 `family` 一项，写成另一个也能证出的映射时登记里的 `map` 与它不符，只影响文字说明。

沿关系推出的结论是普通的 `Claim`、`FailsClaim` 或 `NotApplicableClaim`，它们的定义已随模型和判据的 Lean 复核审过。推论的证明经过内核检查，所以关系的定义即使写错，也不会让一条错误的结论通过验收。签批保证的是「关系已验收」这句话与文档的含义相符。

## 结论怎么传递

`holds` 和 `fails` 都要求子域非空，且模型在每组参数下都属于判据的适用范围。`holds` 断言判别条件在全域成立，`fails` 断言判别条件在全域不成立。`not_applicable` 断言模型在每组参数下都不属于适用范围，它只沿特化传递。作为已证结论传递时，关系、起点及所需前提都须有 Lean 证明和对应的验收依据。

| 已有的结论 | 关系 | 推出的结论 | 还需要什么 |
| --- | --- | --- | --- |
| 一般子域上任一取值 | 特化 | 特例子域上相同的取值，对任何判据 | 无 |
| $A$ 为 `holds` | `A implies B` | $B$ 为 `holds` | 子域上每组参数都满足额外前提 |
| $B$ 为 `fails` | `A implies B` | $A$ 为 `fails` | 同上，并且模型在 $A$ 的适用范围内 |
| $A$ 为 `holds` | `A excludes B`（可交换 $A,B$） | $B$ 为 `fails` | 子域上每组参数都满足额外前提，且都在 $B$ 的适用范围内 |

特化只从一般子域向特例子域传递。`covers` 目前不传递结论。判据的应用条件仍待核实时，可按下一节讨论预期之间的冲突。

## 出现不同结论时怎么判断

先把两条结论对齐到同一模型、边界、非空子域和判据。大子域的结论可以沿精确特化缩到小子域。然后按上表核对所需前提和适用范围，最后比较取值及证据。

| 情况 | 审核结论 |
| --- | --- |
| 子域非空性缺少依据，或所需的额外前提、适用范围能否覆盖整个子域仍未知 | **前提待核对**。列出缺少依据的具体条件。 |
| 已知某项条件只在部分参数成立，或在整个子域都不成立 | 这条规则无法给出全域结论。若在一个已知非空的小子域上条件齐全，可在该子域重新比较。 |
| 所需条件都有支持依据，推出的取值与已有结论不同，至少一项依据尚未通过 Lean 验收 | **预期冲突**。列出所用的关系、两端结论、前提依据和仍待验收的环节。预期结果的依据类型和关系文档写明的依据都保持原样。 |
| 取值相斥，且关系、起点和对立结论、所需前提及子域非空性都有覆盖当前命题的 Lean 验收依据 | **已证矛盾**。列出推导链和验收记录，优先核对各记录是否确实指向同一版本的定义、边界和子域。 |

例如，若 $A$、$B$ 都登记为 `holds`，两条登记已分别断言各自适用。若 `A excludes B` 还要求 $h(H)$，就要找 $h$ 在该子域上的依据。缺这项时记「前提待核对」。有全域依据但互斥关系只是猜想时记「预期冲突」。无额外前提时，直接核对互斥关系和两条 `holds` 登记的证据。

## Lean 对照

四种关系的命题形状和现有传递定理见下表。[定义与传递定理](../../../Lean4QIntegrability/Core/Catalog/Relation.lean)

| 关系 | 对应的 Lean 命题 | 传递定理 |
| --- | --- | --- |
| 特化 | `Model.Specializes M₁ M₂ D₁ D₂ φ` | `Claim.specialize` |
| `implies` | `Criterion.Implies A B hyp` | `Claim.imply` 正向传递成立，`FailsClaim.of_implies` 反向传递不成立 |
| `excludes` | `Criterion.Excludes A B hyp` | `Claim.excludeOn` 给出目标子域的 `FailsClaim` |
| `covers` | `Criterion.Covers [C₁, …, Cₙ] (Model.range M D)` | 暂无 |

人只需要写两样 Lean 对象，写好后在登记中补上声明名：

| 字段 | 何时需要 | 内容 |
| --- | --- | --- |
| `map_lean` | 两端是不同模型的特化 | 参数映射的声明，类型为 `M₁.Param → M₂.Param`，写成 `{ module = "...", declaration = "..." }` |
| `[relation.hypotheses]` | 带额外前提的判据关系 | 全部额外前提合成的一个谓词，类型为 `System → Prop`，每种边界一行 |

形式化时按每一端的模型和边界查 Lean 映射。某端在这个边界上还没有声明时，该端仍待形式化。两端对应同一个 Lean 模型声明时，可用恒等映射和 `Model.Specializes.of_subset` 从子域非空与子域包含得到特化。无额外前提的判据关系用恒真谓词。

`holds` 生成 `Claim`，`fails` 生成 `FailsClaim`。后者保留适用范围，对每组参数证明判别条件的否定。两者都可用 `Claim.specialize` 限制到特例，并用同一流程验收推得的命题。`not_applicable` 生成 `NotApplicableClaim`，用 `NotApplicableClaim.specialize` 限制到特例。

## 脚本接入到哪一步

- **已接入。** `python3 tasks/prepare.py` 检查每条 `[[specialization]]` 的字段，以及它引用的模型、子域和边界，CI 用同一组检查。
- **已接入。** `python3 tasks/check_criteria.py` 检查知识库文档旁的 TOML：`id` 与文档一致，`[relation]` 的两个端点在判据目录中，写明了有无额外前提，没有重复的关系。对 `covers` 检查判据列表，以及它引用的模型、子域和边界。CI 运行同一条命令。
- **已接入。** 两端所需声明齐备（包括边界、参数映射或前提谓词）后，`python3 tasks/generate.py` 生成关系命题，状态页的「关系」一节列出每条关系的进度和缺少的声明。关系的证明登记在[验证目标目录](../../../verifier/targets/)，每个目标一个文件，由[验证器](../../../verifier/check.py)验收，CI 的 `core` 任务重放验收记录。
- **已接入。** 状态页的「由关系推出的结论」算出每条关系从定稿的预期结果推出的结论，并报告「前提待核对」和「预期冲突」。不需要其他条件的结论由生成器生成命题和证明，走同一验收流程。
- **已接入。** `python3 tasks/check_relations.py --check` 要求命题用到的关系定义和前提谓词有维护者的签批。
- **未接入。** 沿 `covers` 推出结论：一个子域上其余判据都不成立或不适用时，剩下的一条成立。
- **未接入。** 「前提待核对」只按登记判断，状态页不检查额外前提或适用范围是否已有 Lean 证明。「已证矛盾」由人按上表核对验收记录得出。
