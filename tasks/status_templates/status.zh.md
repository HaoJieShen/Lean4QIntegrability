# 当前状态

[English](STATUS.md) | 中文

**想看仓库里已有的结果，请打开[结果总览](https://rainshed.github.io/Lean4QIntegrability/)。** 每个模型一张表，可以查看每个子域的哈密顿量和参数取值，以及每条判据的判别条件。本页记录进度，并列出可以认领的工作。

每次合并后，CI 运行 `python3 tasks/status.py --write`，根据 `catalog/`、`tasks/registry/`、`verifier/targets/` 和 `catalog/results/` 生成本页，请勿手工修改。各环节的含义见[贡献指南](CONTRIBUTING.zh.md)。

## 概览

{overview}

预期结果的「表述完整」指已定稿：引用的模型和判据都有完整的自然语言表述，边界和子域已在模型文档中定义，依据齐全。「已形式化」指模型和判据在所登记的边界上都已有 Lean 声明，参数域已有 Lean 谓词，命题已自动生成。

模型和判据按边界逐一形式化。模型的「已形式化」指至少一种边界已有 Lean 声明。每种边界的进度见「模型」和「判据」表的「各边界的 Lean 声明」一栏，已有 Lean 表述但还缺声明的边界列在「待形式化的边界」。

## 下一步可以做什么

{nothing_open}### 待写成严谨表述的模型

这些模型目前只有名称或概要，或带「表述状态：待补全」，要先把自然语言表述补全到人可以直接核对，才能写成 Lean 表述。写法见[提交模型的自然语言表述](catalog/models/README.zh.md)。

{named_models}

### 待写成严谨表述的判据

这些判据目前只有名称或概要，或带「表述状态：待补全」，要先把自然语言表述补全到人可以直接核对，才能写成 Lean 表述。写法见[提交判据的自然语言表述](catalog/criteria/README.zh.md)。

{named_criteria}

### 待形式化的模型

这些模型的自然语言表述已完整，还没有 Lean 表述。写法见[提交模型的 Lean 表述](Lean4QIntegrability/Models/README.zh.md)。

{proposed_models}

### 待形式化的判据

这些判据的自然语言表述已完整，还没有 Lean 表述。写法见[提交判据的 Lean 表述](Lean4QIntegrability/Criteria/README.zh.md)。

{proposed_criteria}

### 待定稿的预期结果

这些预期结果以草稿登记。补齐所列各项后，删去登记中的 `draft = true` 即可定稿，写法见[提交预期结果](tasks/registry/README.zh.md)。

{drafts}

### 待形式化的参数域

模型已有 Lean 表述，但预期结果用到的参数域还没有 Lean 谓词。写出谓词并登记到模型 TOML 的 `[conditions]` 后，相应命题会自动生成。写法见[提交模型的 Lean 表述](Lean4QIntegrability/Models/README.zh.md)。

{domains}

### 待形式化的边界

模型或判据已有 Lean 表述，但只覆盖了一部分边界。为所列边界写出 Lean 声明，并登记到 TOML 的 `[boundaries]`，该边界上的命题就会自动生成。新增一种边界不改变其他边界上已有的声明、命题和验收记录。写法见[提交模型的 Lean 表述](Lean4QIntegrability/Models/README.zh.md)和[提交判据的 Lean 表述](Lean4QIntegrability/Criteria/README.zh.md)。

{boundaries}

### 待证明的命题

模型和判据在所登记的边界上都已有 Lean 表述，参数域已有 Lean 谓词，命题已自动生成，还没有证明。关系的命题和推论的命题也列在这里。写法见[提交证明](Lean4QIntegrability/Results/README.zh.md)。

{statements}

### 待验收的证明

这些证明已登记，还没有验收回执。运行所列命令生成回执，说明见[提交证明](Lean4QIntegrability/Results/README.zh.md)。

{proofs}

{problems}## 模型

{models}

## 判据

每条判据由适用范围和判别条件组成。标签记录文献惯例把满足它的模型称为可积还是不可积，只供人阅读，在 Lean 中没有对应物。「模型在判据 X 意义下可积（或不可积）」指模型落在 X 的适用范围内并满足其判别条件，且 X 带有相应标签。

### 标为可积

{integrable}

### 标为不可积

{nonintegrable}

## 预期结果

三种预期都要求参数域非空。`holds` 和 `fails` 还要求判据在全域适用：`holds` 断言每组参数都满足判别条件，`fails` 断言每组参数都不满足。`not_applicable` 断言判据对每组参数都不适用，此时判别条件既不成立也不被否定。只有已验收的行可作为已证结论复用。

「登记」一栏与证明进度无关。定稿的行已经说清要证明什么：引用的模型和判据都有完整的自然语言表述，边界和参数域取自模型文档。草稿的行在「进度」一栏列出还缺什么，其中标注「提议」的参数域尚未写进模型文档。猜想也可以定稿。

[结果总览](https://rainshed.github.io/Lean4QIntegrability/)把这些行按模型排成表格，并给出每个子域的哈密顿量和每条判据的判别条件。

{claims}

## 关系

登记的关系各有自己的 Lean 命题，证明和验收的要求与预期结果相同。模型之间的特化生成 `Model.Specializes`，判据之间的蕴含和互斥按边界各生成一条 `Criterion.Implies` 或 `Criterion.Excludes`。一组判据对一个子域的覆盖在它列出的每种边界上生成一条 `Criterion.Covers`。写法见[提交模型之间的特化](tasks/registry/specializations.zh.md)和[判据之间的关系](catalog/knowledge/README.zh.md#判据之间的关系)。

### 模型之间的特化

{specializations}

### 判据之间的关系

{criterion_relations}

### 由关系推出的结论

每一行是一条定稿的预期结果沿登记的关系得到的结论。不需要其他条件的结论是推论：没有登记同一命题时，命题自动生成，两端的证明都已登记后，它的证明也由生成器写出，和登记的证明一样须有验收回执。还需要其他条件的结论不生成命题。规则见[关系怎样传递结论](tasks/registry/relations/README.zh.md)。

{derived}

## 辅助定理

下表列出可单独验收的证明步骤。引理的适用范围、单个守恒量见证和模型应用见[知识库](catalog/knowledge/README.zh.md)。

{lemmas}
