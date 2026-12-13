# 提交模型的 Lean 表述

[English](README.md) | 中文

交付物是一个模型的 Lean 表述，即把它的自然语言表述写成 Lean 定义，加上模型文档旁的一份 TOML 映射。从[当前状态](../../STATUS.zh.md)的「待形式化的模型」「待形式化的参数域」或「待形式化的边界」中选一项认领。

## 写什么

**模型。** 在 `Lean4QIntegrability/Models/<Model>/` 下定义参数类型和整个尺寸族，并打包成 `Model`。`Model System` 有两个字段：参数类型 `Param`，以及把每组参数映射到整个系统的 `family : Param → System`。边界为 `b` 的链使用系统类型 `ChainFamily b`，它携带单点维数 `dim`、允许的正链长集合 `sizes`，以及每个允许的 $N$ 上 $N$ 格点链的复矩阵。模型与要配对的判据必须使用同一个 `System` 类型。`Core/` 存放命题引用的定义，由核心开发者维护。模型使用这些定义，不在其中添加自己的文件。[公共接口](../Core/Catalog/Basic.lean) · [链族](../Core/Lattice/Family.lean)

**文件。** 每个模型在 `Lean4QIntegrability/Models/<Model>/` 下有两个必需的文件。`Basic.lean` 存放参数类型、Hamiltonian、尺寸族和各边界的 `Model` 声明。`Conditions.lean` 导入 `Basic.lean`，存放 `[conditions]` 中登记的全部谓词以及它们之间的关系，例如一个子域包含于另一个子域。还没有任何参数域谓词时也提交这两个文件。这样补一个参数域的 PR 只改 `Conditions.lean` 和 TOML，从 diff 就能看出 Hamiltonian 没有变。目录下的其他文件可以自由命名，例如对照测试用例的检查。`python3 tasks/status.py` 检查这一布局，登记的声明放错文件时会报告。

**根模块。** `lake build` 只编译根模块 `Lean4QIntegrability.lean` 直接或间接导入的模块。没有被导入的文件不会被编译，构建照样通过。在根模块中加一行 `public import Lean4QIntegrability.Models.<Model>.Conditions`，目录下不经它导入的其他文件也各加一行。`python3 tasks/check_models.py` 检查 TOML 的 `module` 能从根模块沿 `import` 到达，目录下的其他文件它不检查。

**算符。** 单点基为 `B` 的 $N$ 格点算符的类型是 `Op B (Fin N)`，`ChainFamily` 取 `B = Fin dim`。`Op.site A j` 把单点矩阵 `A` 放在格点 `j` 上，`Op.embed` 放置多格点算符。`Chain.productSum b N w` 把写成单点矩阵乘积的局域项在边界 `b` 允许的位置上求和，在每个尺寸上都有定义。`Chain.translationSum` 对 $m$ 个不同格点上的算符求和，要求 $m\le N$。自旋 $1/2$ 的单点矩阵取自 `Pauli.matrix`。自旋 $s$ 的单点矩阵由 `Spin` 命名空间给出，定义在 `Spin.Level q` 上，其中 $q=2s$。[算符](../Core/Lattice/Operator.lean) · [链与边界](../Core/Lattice/Chain.lean) · [局域空间](../Core/Lattice/Locality.lean) · [自旋矩阵](../Core/Spin/Basic.lean)

**边界。** 模型按边界逐一形式化，每种边界对应一个 `Model` 声明。只完成一部分边界也可以提交，其余边界列在状态页的「待形式化的边界」，以后可以单独认领。模型文档新增一种边界，或给已有模型补一种边界时，新写一个声明并在 TOML 中加一行，不修改已有边界的声明和它们依赖的定义。已有的命题、证明和验收记录因此保持不变。只要模型文档按[模型指南](../../catalog/models/README.zh.md)「只属于一种边界的文字」的写法，只在属于新边界的位置增补，已有边界的 Lean 复核也保持有效。每种边界的报告只读文档为这种边界写的内容，不读只为别的边界写的内容。共用文字则每种边界的报告都读。所以模型文档从第一版起就把只对一种边界成立的文字、推导和 Lean 对照写进这种边界的小节，只有一种边界时也是如此，共用文字只写在本模型可能有的每种边界上都成立的内容。以后补边界就只增补属于新边界的内容，已有报告读到的内容不变。各边界的声明共用同一个参数类型，`[conditions]` 中的谓词对每种边界都适用。`System` 类型要与边界相符。周期链使用 `ChainFamily .periodic`，判据在它上面按可以跨越首尾的连续区间定义局域性。自由端开链的连续区间不同，使用 `ChainFamily .openFree`，这样开链的模型声明在类型上就不能与周期链的判据声明配对。

**以边界为参数。** 公式在每种边界上都相同时，从第一次提交起就把 Hamiltonian 和链族写成以边界为参数的定义，只登记一种边界时也这样写。`Chain.productSum b` 就是为此提供的，它按边界 `b` 决定局域项放在哪些位置。每种登记的边界再各有一个具名声明，类型为 `Model (ChainFamily .<boundary>)`，例如下面的 `periodic`。以后补一种边界只新增一个这样的声明，不改任何已有的定义，已有的报告都不过期。

```lean
noncomputable def hamiltonian (b : Boundary) (p : Parameters) (N : ℕ) : Op (Fin 2) (Fin N) :=
  (-(p.J : ℂ)) • Chain.productSum b N ![Pauli.matrix .Z, Pauli.matrix .Z]

noncomputable def family (b : Boundary) (p : Parameters) : ChainFamily b where
  dim := 2
  sizes := {N | 1 ≤ N}
  positive := fun _ h => h
  hamiltonian := fun N _ => hamiltonian b p N

noncomputable def periodic : Model (ChainFamily .periodic) where
  Param := Parameters
  family := family .periodic
```

已有的定义把边界写死时，例如 `hamiltonian` 中直接写了 `.periodic`，后补的边界另写自己的定义。把已有的定义改写成以边界为参数来合并两者，是对已有边界的改动，它的报告须重新签发。允许尺寸或公式因边界而异时，各边界各有自己的链族或 Hamiltonian。定义体的每一行都要缩进，Lean 的惯用写法本来如此。复核把变异限定在一个定义之内，这个定义到下一个顶格的非空行为止。

**参数域。** 预期结果用到的每个命名子域在 `Conditions.lean` 中写成 `Param → Prop` 的谓词，名字与模型文档中的子域 ID、预期结果中的 `condition` 一致。只补一个参数域也可以单独提交。

**限制链长的参数域。** 谓词的类型是 `Param → Prop`，只约束参数。子域表的一行还限制链长时，例如只取偶数 $N$，谓词表达不了这一点。谓词照常写，它所谈的尺寸作为前提写在谓词里面。再在 `Conditions.lean` 中写一个类型为 `Set ℕ` 的尺寸集合，恰好含这一行允许的链长。链长为正和模型自己的允许尺寸不必重复写进去。

```lean
def evenField (p : Parameters) : Prop :=
  ∃ a : ℝ, a ≠ 0 ∧ ∀ N, 0 < N → Even N → ∀ j : Fin N, p.h N j = (-1) ^ j.val * a

def evenFieldSizes : Set ℕ :=
  {N | Even N}
```

谓词在 `[conditions]` 下登记，尺寸集合在 `[sizes]` 下用同一个子域 ID 登记。这个参数域上的预期结果和特化于是陈述在 `Model.restrictSizes M S` 上，其中 `M` 是登记的边界声明，`S` 是这个尺寸集合：每种边界的链族只取落在集合内的尺寸，Hamiltonian 不变。不要为这样的参数域另写一个 `Model` 声明。一个尺寸集合对模型的每种边界都适用。在模型文档中，把这项限制写在子域表该行的「精确条件」一格里，尺寸集合的说明写在 `### Parameter subdomains` 之下并点名这个参数域。这段说明只写集合是什么、这个参数域上的命题涵盖哪些链长，不写命题怎样陈述。审核这个参数域的会话只看到谓词、尺寸集合和它们的依赖，关于 `Model.restrictSizes` 或受限链族的句子在那里无法确认，会转给领域审核者。尺寸集合由这个参数域的回执复核，见 [Lean 表述复核流程](../../tasks/lean_review/README.md)的「参数域用例」。

**借算符陈述的参数域。** 子域表的一行是对参数的条件。审核谓词的会话只读这一行和「Parameters and subdomains」一节，用 `Parameters` 的字段、逻辑和算术把这一行写成 Lean 项。一行若借「Hamiltonian」一节定义的对象陈述，例如要求某个投影算符与单格点势对易，就无法从这些材料写出。这样的参数域要在登记文件中加一个 `[sections]` 表，键是子域 ID。

```toml
[conditions]
commonProjector = "DemoChain.commonProjector"

[sections]
commonProjector = ["Hamiltonian"]
```

这个参数域的复核于是还读「Hamiltonian」一节中各边界共用的文字，以及这些文字引用的目录条目。边界小节和设置表的「Boundary」「Allowed sizes」两行不在其内。会话可以使用谓词背后的 `Core/` 声明和 Mathlib 的矩阵代数。它看不到模型的声明，每个算符都按文档的定义写出，所以谓词可以使用模型的任何辅助定义。回执绑定会话读过的文字。因此改动「Hamiltonian」一节的共用文字会使它过期，改动某个边界小节不会。只为需要的行登记这一节。能登记的章节只有 `"Hamiltonian"`。见 [Lean 表述复核流程](../../tasks/lean_review/README.md)的「借算符陈述的子域」。

**常用引理。** 判据的适用范围通常要求自伴性和作用范围。把它们作为模型的定理一并证明，后面每条预期结果都能直接引用。这些证明用到的引理放在模型旁边。多个模型共用的引理可以提议收录到 `Knowledge/`，在 PR 中说明。CI 的 `knowledge` 任务在维护者签批新增声明之前不会通过。[向 Knowledge 收录声明](../Knowledge/README.md)

**对照自然语言表述核对。** 用模型文档的「测试用例」检查 Lean 表述的符号、归一化和边界计数。

## 登记

在模型文档旁添加同名 TOML，例如 `catalog/models/mixed_field_ising.toml`。

```toml
id = "MixedFieldIsing"
module = "Lean4QIntegrability.Models.MixedFieldIsing.Conditions"
description = "Spin-1/2 chain with ZZ coupling J, transverse field g and longitudinal field h."

[boundaries]
periodic = "MixedFieldIsing.periodic"
openFree = "MixedFieldIsing.openFree"

[conditions]
nonzeroCouplings = "MixedFieldIsing.nonzeroCouplings"
```

`module` 固定为 `Lean4QIntegrability.Models.<Model>.Conditions`。导入它就能看到各边界的模型声明和全部参数域谓词。`[boundaries]` 把模型设定表中的边界 ID 映射到形式化这种边界的 Lean 声明，每种已形式化的边界占一行，没有写出的边界视为待形式化。登记在某种边界上的预期结果，要等模型和判据都登记了这种边界的声明才会生成命题。`[conditions]` 把参数域名映射到 Lean 谓词。`[sizes]` 只为限制链长的参数域而设，把参数域名映射到它的尺寸集合，其中的每个键都须在 `[conditions]` 中出现。

然后在模型文档末尾补写「Lean 对照」：链接 Lean 文件，解释关键记号。这一节的开头写对每种边界都成立的内容，例如参数类型和以边界为参数的 `hamiltonian b p N`。只对一种边界成立的内容写进这一节里该边界的小节，例如 `` ### Boundary `periodic` ``。指出一种边界的登记声明的那句话也写在它的小节里，例如「边界 `periodic` 由声明 `MixedFieldIsing.periodic` 形式化」。Lean 复核在启动审核会话之前检查共用文字，其中用代码格式写出边界 ID 或登记的声明时报错，规则和例外见[模型指南](../../catalog/models/README.zh.md)「只属于一种边界的文字」。签发之前可以运行 `python3 tasks/review_lean.py sections --base origin/main`，它做同样的检查，并列出新登记的边界。登记的 `sizes` 就是模型的允许尺寸，须与文档设置表的「允许尺寸」相同。辅助定义可以对所有自然数有定义，例如 `hamiltonian p N` 在空链上取零算符。这样的取值不属于登记的模型，不必在这里注明。

这一节关于参数域谓词的内容都放在节末，写在三级标题 `### Parameter subdomains` 之下，中文版对应写作 `### 参数子域`。每个参数域单独占一段或表格的一行，并用代码格式写出它的 ID。涉及两个参数域的陈述，例如包含关系，要写出两者的 ID。参数域的复核读取子域表中这个参数域的一行和点名它的陈述，边界的复核读取文档的其余部分。因此只新增或修改一个参数域的 PR 只需复核这个参数域，各边界的复核继续有效。

## 提交前检查

```sh
lake build --wfail
python3 tasks/check_models.py
python3 tasks/generate.py
python3 tasks/status.py
python3 tasks/review_lean.py check --base origin/main
```

把 Lean 源码、TOML、生成器更新的 `Lean4QIntegrability/Tasks/` 文件一起提交。状态页不要提交，合并后由 CI 重新生成。首次安装环境见[本地复现](../../docs/local_setup.zh.md)。

## 合并前的复核

最后一条命令重放 Lean 表述的复核。CI 把它作为 `lean-review` 检查运行，通过后 PR 才能合并。它需要的公钥按 [Lean 表述复核流程](../../tasks/lean_review/README.md)设置。`[boundaries]` 中的每种边界都要在 PR 中有以下内容，命令才会通过。

- `tasks/lean_review/targets/` 下这个模型的对象目录。顶层的 `target.py` 存放各边界共用的表格。每种边界在 `boundaries/<boundary>/` 中有自己的检查文件 `Checks.lean`、`proof_plan.json` 和 `target.py`，第一种边界也是如此。各边界共用一个 Hamiltonian 定义时，它的变异只在共用的 `target.py` 中写一次。每份报告绑定共用的 `target.py` 和自己边界的目录，不绑定别的边界的目录。因此补一种边界，或重新签发一种边界，都不影响其余边界的报告。改动共用的 `target.py` 会使每种边界的报告过期，所以补边界时不改它，新边界自己的变异写进它目录里的 `target.py`。各个表格的写法见 Lean 表述复核流程的「对象目录」一节。
- `catalog/lean_reviews/<target>/<boundary>/` 下可以重放的签名回执，由复核运行者用 `python3 tasks/review_lean.py run` 签发。`<target>` 是对象目录的名称。
- 报告的裁决要求时，领域审核者的签批。
- 每个登记的参数域谓词各有一份回执，用 `--condition` 签发。

对象目录只放数据和证明，不含写给审核会话的文字，也不能裁决复核中的意见。提交不修改共用的复核工具，包括同族对象共用的文件。新模型的复核暴露出工具的缺陷时，修复单独提交一个 PR，带回归测试，并先于提交合并。

已有回执的模型若修改登记的声明、它依赖的定义或文档中触发 Lean 复核的章节，须重新签发。

## 合并之后

一条定稿的预期结果所需的模型、参数域和判据都有 Lean 表述后，生成器会为它写出命题，状态页把它列入「待证明的命题」。[提交证明](../Results/README.zh.md)
