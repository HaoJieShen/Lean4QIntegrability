# Lean 表述复核

CI 的 `lean-review` 任务按登记对象与边界重放签名报告。推送到默认分支时重放全部报告，PR 只重放改动涉及的报告，见「CI 重放哪些报告」。每份报告都绑定实际 Lean 声明。签名材料位于 `catalog/lean_reviews/<对象>/<边界>/`，其中 `report.json` 给出裁决，`human.json` 在领域审核者签批后生成。模型的每个参数子域另有一份回执，位于 `catalog/lean_reviews/<对象>/conditions/<子域>/`。领域审核者签批过的 `Core/` 源文件和公共目录单元记在 `catalog/lean_reviews/approved_units/`。

相关页面：[提交模型的 Lean 表述](../../Lean4QIntegrability/Models/README.zh.md) · [提交判据的 Lean 表述](../../Lean4QIntegrability/Criteria/README.zh.md) · [模型表述复核](../model_review/README.md) · [判据自然语言表述复核](../criterion_review/README.md)

复核只回答一个问题：登记的 Lean 声明与已复核的自然语言表述是否同义，即没有增加、遗漏或改变任何条件。自然语言表述本身是否正确由模型复核和判据复核负责，证明是否正确由[验证器](../../verifier/check.py)负责。

有确定答案的事项都由自动检查裁决。大语言模型读出 Lean 的含义并提出疑点，它的每个结论都要落回机器能验证的证据：一份可运行的重建、一棵可比较的逻辑树，或一条 Lean 引理。

## 运行和重放试点

[复核命令](../review_lean.py)使用仓库锁定的 Lean、Python 3.11+、OpenSSH 和 Docker。新盲读与揭题还需要可用的 Codex CLI。每个新会话在空目录中启动，运行者核对事件记录，只接受未调用工具的回答。判据的情形题在原盲读会话中继续，输入只给情形列。模型程序在项目已固定的无网络 Docker 镜像中运行。

自旋 1/2 链的每个签发目标各用四个独立的 Codex CLI 会话编写一格点参照式、盲读原版、揭题复核及盲读变异版。程序在固定的 Docker 镜像中逐元比较一至三格点的重建矩阵。每条变异的补丁，以及揭题会话所提的每条变异对应到哪条补丁，记在各目标的[对象目录](targets/spin_half/)中。

在仓库根目录可运行与 CI 相同的检查。PR 的基线取目标分支提交，以下命令使用本地的 `origin/main`。需要 Git 历史来验证上游旧格式回执和变更前的判据声明。CI 只使用 [`tasks/trusted_keys.toml`](../trusted_keys.toml) 中的可信公钥，PR 读目标分支上的这份文件，重放过程中不调用模型。下面第一条命令把这些公钥载入当前 shell，不需要仓库的任何权限。

```sh
eval "$(python3 tasks/trusted_keys.py)"
python3 tasks/review_lean.py check --base origin/main
```

下列命令以判据 `reshetikhin_condition` 为例签发和重放一个条目，其余条目替换对象和边界即可。报告何时须由领域审核者签批见「裁决」。签批命令与下文的 `approve` 相同，指定对应的对象和边界。

```sh
python3 tasks/review_lean.py run --target reshetikhin_condition --boundary periodic --base origin/main --key "$review_signing_key"
python3 tasks/review_lean.py replay --target reshetikhin_condition --boundary periodic --base origin/main
```

新报告签发到 `catalog/lean_reviews/<对象>/<边界>/`，只绑定共用工具和自己的对象目录，见「对象目录」。修改复核规则不影响已签发的报告，新规则只用于此后签发的报告：[存档表](../lean_review_versions.py)为改动前的每份工具清单记下一个 Git 提交，重放时从该提交恢复清单上的复核工具，输入仍取当前仓库。目标目录的 `report.json` 若在存档表中，`replay` 和 `check` 就按它重放。`run` 不重新签发这样的报告，它在开始时报错并说明选择：用 `replay` 验证，或者从存档表删去这一行后按当前工具签发。例如 `reshetikhin_condition` 周期边界的报告签发于模型的每种边界各用一个目录之前，存档表为它记下了那时的提交。

`replay` 验证上游签名和各阶段的签名，重新导出 Lean 声明、运行重建程序、编译用例和变异补丁，最后逐项核对签名报告。报告中保存原始裁决，人工审批另存，并绑定报告摘要。`run`、`replay` 和 `check` 的返回值如下。

| 返回值 | 含义 |
| --- | --- |
| 0 | 所选条目均已了结：自动通过（`pass`），这一份报告已获签批（`human_approved`），或报告只等待的单元都已在别处获批（`units_approved`）。见「裁决」中的「重放时的状态」 |
| 2 | 流程已执行，尚有待人工裁决或待补证明的项目 |
| 3 | 等待证明作者，只有 `run` 返回：参照式已冻结，检查文件还没有写明它。此时没有启动其他审核会话，已冻结的阶段在下次 `run` 时验证后沿用 |
| 1 | 已确认的表述差异，须修正后再复核。执行或验签出错也返回 1 |

**先冻结参照式，再写检查文件。** 检查文件要逐字节写明签名的参照式，所以只能在参照会话之后写。一种边界或一个子域的第一次 `run` 冻结参照式后立即核对检查文件的文字。检查文件不存在或没有写明这个参照式时，`run` 在启动其他会话之前停下，返回 3，提示中给出签名阶段的文件、检查文件和下一条命令。用 `reference --write` 写入参照定义、补全证明后再次 `run`。`run` 还在启动任何会话之前读取对象目录：`proof_plan.json` 的形式、盲读对照在 `CASES` 中的一行，以及每条待核验变异的补丁能否作用于当前源码，有问题时立即报错。`replay` 和 `check` 不等待作者，检查文件与冻结的参照式不符时报错，返回 1。

**报告由冻结的阶段和对象目录导出。** 各阶段文件一经签名就不再改写。`report.json` 不是这样的阶段：各阶段通过验证后，`run` 按当前的对象目录重新导出报告，结果与已有报告不同时签发新报告并替换旧的，相同时保留原文件和原签名。例如裁决为 `needs_proof` 的报告，补全证明对应表后再次 `run` 即可，不必移走旧报告，也不启动任何会话。有两种报告 `run` 不替换。目标目录里有 `human.json` 时，报告已获签批，签批只对这一份报告有效：`run` 在开始时比较报告绑定的文件，有变化就报错并说明选择，即用 `replay` 验证原报告，或者撤销签批之后的改动，或者删除 `human.json` 后重新签发。列在存档表中的报告见上文。`replay` 不签名，报告与当前导出的结果不同时报错。

**冻结的回答形式不合格时。** 会话的回答一返回就签名冻结为阶段文件，运行者随后才核对它的形式。含会话回答的阶段文件是 `reference.json`、`<对象>-original-blind.json`、`<对象>-audit.json` 和 `<对象>-<变异>-blind.json`，判据另有 `criterion-probes.json` 和 `<对象>-crosswalk.json`，子域回执是 `reference.json` 和 `reveal.json`。其余阶段文件由运行者生成。回答不是合法的 JSON、会话调用了工具或没有正常结束时，什么都不冻结，再次 `run` 重问。回答是合法的 JSON 而形式不合要求时，阶段文件已经写下：本次运行报错，再次 `run` 读到同一份回答，报同样的错，不启动会话。例如审计回答的 `mutations` 中有一项不是「模型边界的 `proof_plan.json`」所述的对象，报 `Invalid proposed mutation`。

这时运行者删除目标目录里这一个阶段文件，上例中是 `<对象>-audit.json`，再 `run`。被删的阶段重问：独立会话的阶段另开新会话，判据的情形题和子域的揭题按设计接在原会话之后。其余已冻结的阶段逐个验证后沿用，不重问，报告由 `run` 重新导出。以被删阶段的回答为输入的后续阶段不能沿用，它的提示词摘要对不上，验证时报 `Stale or unrelated response`，须一并删除后重问：参照式和盲读回答都写在揭题提示词里。形式检查排在后续阶段启动之前，所以首次签发时，出错的阶段之后还没有这样的阶段。

只有形式不合格的回答可以删除。形式合格的回答，无论结论是 `mismatch` 还是 `unclear`，无论所提的变异多难对应，都不得删除重问，一律按「裁决」处理，否则可以一直重问到满意为止。工具不记录被删除的阶段，这条规则由持有签名密钥的运行者遵守。[回归测试](../test_lean_review_author.py)验证删除形式不合格的审计阶段后只重问这一个阶段。

新一轮复核用单独的工作目录和运行者密钥。每步独占写入，重试时先验证已有冻结记录。独立会话重新表述参照命题后，证明作者用 `reference --write` 把签名的参照式写进这种边界的检查文件，再更新证明，见「检查文件的声明」。揭题会话所提的每条变异对应到对象目录的哪条变异，登记在这种边界的证明对应表 `proof_plan.json` 中，`plan` 列出这些提议和它们的指纹，见「模型边界的 `proof_plan.json`」。直接执行的 Lean 源码来自仓库里可审查的证明文件。

```sh
python3 tasks/review_lean.py run --target mixed_field_ising --boundary openFree --base origin/main --work "$work" --key "$review_signing_key"
python3 tasks/review_lean.py replay --target mixed_field_ising --boundary openFree --work "$work"
```

`--work` 为所有条目的父目录，默认是 `catalog/lean_reviews/`。省略 `run` 或 `replay` 的对象与边界选项会处理全部登记。`check` 总是重放全部登记，并检查会话独立性。开链的线性区间没有单独的审核步骤，它随定义它的单元一起签批，见「复用 `Core/`」一节中的「开链的线性区间」。需要人工裁决时，领域审核者阅读目标目录的报告，核对输出的 SHA-256，填写姓名与自己的理由，用独立的人工密钥签名。

```sh
python3 tasks/review_lean.py approve --target mixed_field_ising --boundary openFree --work "$work" \
  --report-sha256 "$report_sha256" --reviewer "$reviewer" --reason "$reason" --key "$human_signing_key"
```
之后重放时通过 `LEAN_HUMAN_PUBLIC_KEY` 提供可信人工公钥。将通过重放的阶段文件、报告及所需人工签批一起提交到 `catalog/lean_reviews/`。签批同时在 `approved_units/` 中写入一个以报告摘要命名的文件，它与 `human.json` 一起提交，缺少时重放报错。

只为 `unreviewed_core` 一项转人工的报告不必逐份签批。签批其中一份后，只等同一批单元的其余报告在重放时了结，状态为 `units_approved`，见「复用 `Core/`」。这样的报告仍可以 `approve`：命令照常签名并写入账本，同时说明这份报告原本不需要签批，列出已覆盖其单元的签批，此后它重放为 `human_approved`。

参数子域用 `--condition` 指定，与 `--boundary` 二选一，取值是 TOML 的 `[conditions]` 中的键。第一次 `run` 冻结参照式后停下，返回 3，提示检查文件尚未写明这个参照式。用 `reference --write` 把签名的参照式写进该子域的检查文件，证出等价后再次 `run`，见「参数域用例」。回执目录 `catalog/lean_reviews/<对象>/conditions/<子域>/` 中缺少某个阶段文件或回执时，`replay` 和 `check` 在读第一个缺少的文件时报错，写明这个目录和签发它的 `run --condition` 命令，与边界报告的提示相同。

```sh
python3 tasks/review_lean.py run --target mixed_field_ising --condition nonzeroCouplings --key "$review_signing_key"
python3 tasks/review_lean.py reference --target mixed_field_ising --condition nonzeroCouplings --write
python3 tasks/review_lean.py run --target mixed_field_ising --condition nonzeroCouplings --key "$review_signing_key"
python3 tasks/review_lean.py replay --target mixed_field_ising --condition nonzeroCouplings
```

## 对象目录

每个登记的模型或判据在 [`targets/`](targets/) 下有一个以对象名命名的目录。`check` 扫描这些目录得到复核对象，并要求它们与 `catalog/` 中的登记一一对应。

| 文件 | 内容 |
| --- | --- |
| `target.py` | 对象的数据，写成若干表格。它不引用复核工具，也不含写给审核会话的文字。判据的全部表格都在这里。模型在这里只放各边界共用的表格 |
| `hooks.py` | 因对象而异的步骤：变异补丁、检查文件、对照的运行方式和收尾检查。同一族的对象可以共用上一级目录的 `hooks.py`，例如 [`targets/spin_half/`](targets/spin_half/) |
| 检查文件 | 参照声明和用例引理所在的 Lean 文件。模型每种边界各有一个，是边界目录里的 `Checks.lean`。判据的放在对象目录顶层 |
| `proof_plan.json` | 证明对应表。模型每种边界各有一个，放在边界目录里，把揭题会话提出的每条变异对应到 `VARIANTS` 中的一条变异。判据的放在对象目录顶层，记录所提变异和分歧候选各由哪条 Lean 引理裁决 |
| `conditions/<子域>.lean` | 一个参数子域的检查文件：签名的参照式，以及登记谓词与它等价的证明 |
| `boundaries/<边界>/` | 一种边界的文件。模型的每种边界都有这个目录，第一种边界也是如此，里面是这种边界的 `Checks.lean`、`proof_plan.json` 和 `target.py` |

本目录顶层的程序、`Inspect.lean` 和各份提示词是全部对象共用的工具。一份报告绑定共用工具、自己的对象目录，以及所在族目录里的共用文件。别的对象的目录不在其中，所以新增一个对象或修改另一个对象的目录，不影响已签发的报告。对象目录下的 `conditions/` 也不在边界报告的绑定之内，每个文件只由它那个子域的回执绑定。`boundaries/<边界>/` 只由这种边界的报告绑定，同一对象其他边界的报告不绑定它。对象目录里的其余文件由每种边界的报告绑定，改动它们会使这些报告全部过期。子域回执绑定自己的检查文件、两份子域提示词和它运行的共用程序，不绑定对象目录的其余文件。本页不在绑定范围内。

### 模型的对象目录

模型的各种边界在对象目录里地位相同。顶层只有共用的 `target.py` 和 `conditions/`，每种边界的文件都在自己的目录里。

```text
targets/spin_half/<模型>/
├── target.py                各边界共用的表格
├── conditions/<子域>.lean
└── boundaries/
    ├── periodic/
    │   ├── target.py        这种边界的表格
    │   ├── Checks.lean
    │   └── proof_plan.json
    └── openFree/
        └── 同样的三个文件
```

- **复核哪些边界。** 模型要复核的边界是 TOML 的 `[boundaries]` 登记的边界，每种边界在 `boundaries/` 下有一个目录，`target.py` 不列 `BOUNDARIES`。`check` 要求两者一一对应。TOML 登记了一种边界而对象目录里没有它的目录时，`run`、`replay` 和 `check` 都报错，写明缺少的目录和签发这份报告的命令。目录齐全而 `catalog/lean_reviews/<对象>/<边界>/` 中还没有报告时，`replay` 和 `check` 在读第一个缺少的阶段时报错，写明这个目录和同一条命令。有目录而 TOML 没有登记的边界同样报错。
- **绑定。** 一种边界的报告绑定共用工具、族目录的文件、顶层的 `target.py` 和自己的 `boundaries/<边界>/`，不绑定别的边界的任何文件。所以补一种边界只新增一个目录，重新签发一种边界只改它自己的目录，其余边界的报告都照常重放。改动顶层的 `target.py` 仍使每种边界的报告过期，补边界时不要改它。
- **没有旧布局的退路。** 模型的对象目录顶层若有 `Checks.lean` 或 `proof_plan.json`，或者顶层的 `target.py` 含 `BOUNDARIES`、`BLIND_CONTROL` 或 `CASES`，程序报错并指出它应放的位置。边界目录缺少 `target.py`、`Checks.lean` 或 `proof_plan.json` 时，在读取这个文件的那一步报错。
- **表格的读法。** 程序读一种边界的表格时，先取顶层 `target.py` 的全部表格，再加上边界目录 `target.py` 的表格，同名的以边界目录的为准。边界目录的 `target.py` 可以用 `from ...target import BONDS` 引用顶层 `target.py` 里的名字。

自旋 1/2 链的表格如下。「位置」一栏的「共用」指顶层的 `target.py`，「边界」指 `boundaries/<边界>/target.py`。

| 表格 | 位置 | 内容 |
| --- | --- | --- |
| `CATEGORY` | 共用 | `"models"` |
| `FIELDS` | 共用 | 上游回执的参数名到 Lean 参数字段的对应，按构造子中字段的顺序 |
| `FIELD_TYPES` | 共用 | 各字段的类型，写进参照会话的提示词 |
| `parameters(req)` | 共用 | 把一组输入写成类型为 `Parameters` 的 Lean 项 |
| `DEFINITION` | 共用或边界 | 变异所修改的那个定义的名字，按 `<Model>/Basic.lean` 中 `def` 之后的写法，例如 `"hamiltonian"` |
| `VARIANTS` | 共用或边界 | Hamiltonian 的变异：变异名对应一对文字，即定义中被替换的原文和替换后的文字 |
| `BLIND_CONTROL` | 边界 | 盲读对照所用的变异名 |
| `CASES` | 边界 | 没有提议可依的变异各一行：输入、行、列、登记声明在该矩阵元上的取值和变异后的取值。盲读对照的变异必须有一行。输入的 `boundary` 须是这种边界 |

各边界共用一个 Hamiltonian 定义时，`DEFINITION` 和 `VARIANTS` 写在顶层的 `target.py`，变异只写一次。各边界各有自己的 Hamiltonian 定义时，它们写在各自边界目录的 `target.py`。每条变异的补丁先在这种边界自己的 `VARIANTS` 中按名字查找，找不到再查共用的 `VARIANTS`。所以一种边界可以在自己的 `VARIANTS` 里增补变异而不改动顶层的 `target.py`，例如只在环上才有区别的「去掉一格点自键」，或揭题会话新提出的变异。

**`CASES` 的用途。** 一条变异要由内核证出它改变了某个矩阵元。揭题会话的每条提议自带这样一个矩阵元，证明对应表把提议对应到一条变异后，内核就在提议自己的矩阵元上核验，这条变异不需要 `CASES` 的行。`CASES` 只为没有提议可依的变异给出矩阵元。盲读对照的变异在揭题之前就要用到，必须有一行：盲读变异版的重建程序在这一行的输入上核对，没有一行给出整个一格点矩阵的边界还以它为参照矩阵元。作者想另外核验的变异也可以各设一行，例如揭题会话没有提出的一种边界写法。`CASES` 的每一行和 `DOMAIN_VARIANTS` 的每条变异都记入报告的 `controls`。

**变异只作用于一个定义。** `VARIANTS` 中每条变异的原文须在 `DEFINITION` 所指定义的源码中恰好出现一次。这个定义的源码从顶格写着 `def <名字>` 的那一行算起，`def` 之前可以有属性和 `noncomputable` 等修饰词，到下一个顶格的非空行之前为止。它前面的文档注释不算在内。文件其余部分出现相同的文字不计数，也不会被替换，所以在同一个文件里再写一个各项相同的定义，不影响已有变异的补丁。定义体的每一行都要缩进，Lean 的惯用写法本来如此。顶格的行会结束这个定义，例如顶格的注释。找不到这个定义，或它在文件中出现不止一次，程序报错。

**不再读取的表。** `EXTRA_ROOTS`、`EXTRA_CHECKS`、`BLIND_NOTE`、`DOMAIN_VARIANTS` 和 `domain_sources` 曾用来复核为限制链长的子域手写的受限链族。这样的子域现在登记一个尺寸集合，由子域回执复核，见「参数域用例」。`target.py` 里还写着这些表时，签发在任何会话开始前报错。

**模型边界的 `proof_plan.json`。** 它只有 `mutations` 一个键，没有以对象名和边界名命名的键。`mutations` 把揭题会话提出的每条变异对应到这种边界 `VARIANTS` 中的一条变异。键是提议的指纹，即审计回答 `mutations` 中这一项按签名所用的规范 JSON 计算的 SHA-256。几条提议可以对应同一条变异。值有三种写法。

| 值 | 含义 |
| --- | --- |
| `""` | 尚未对应。提议列入报告的 `unassigned_mutations`，裁决为 `needs_proof` |
| `"<变异名>"` | 对应到这条变异，并接受提议自己的数值。内核在提议的矩阵元上核验 |
| `{"variant": "<变异名>", "mutated": <值>}` | 对应到这条变异，并由作者重述变异后的取值。还可以加上 `input`、`row`、`column` 三项，把矩阵元也换成作者给出的，三项须同时给出，输入须在这种边界上 |

```json
{
  "mutations": {
    "<一条提议的指纹>": "xxSign",
    "<另一条提议的指纹>": {"variant": "zzDouble", "mutated": -7},
    "<又一条提议的指纹>": ""
  }
}
```

`plan` 读取已冻结并通过验签的审计阶段，列出每条提议的指纹、`change`、矩阵元、两个取值和它在对应表中的对应。`plan --write` 把对应表中还没有的提议以空值 `""` 加进去，已有的各项原样保留，一项也不删。对应表中与本次审计的任何提议都对不上的项，`plan` 和 `run` 都会列出，报告记在 `unmatched_plan_entries` 中。重新签发后提议的措辞会变，指纹随之全部改变，旧项就成为这样的项，由作者删去。

```sh
python3 tasks/review_lean.py plan --target mixed_field_ising --boundary openFree
python3 tasks/review_lean.py plan --target mixed_field_ising --boundary openFree --write
```

**提议怎样裁决。** 提议是一个对象，含 `change`（一句话说明对 Hamiltonian 的一处改动）、`input`（探测约定下的一组输入 `n`、`boundary`、`parameters`，在本边界上，参数为整数，至多三个格点）、`row` 和 `column`（长度为 `n` 的基矢字符串）、`original` 和 `mutated`（这个矩阵元在改动前后的取值，整数或 `[实部, 虚部]`）以及 `reason`。审计回答被接受时逐条核对这个形式，不合格的回答使本次运行报错。对应到变异 `V` 的提议按下列步骤裁决，结果逐条记入报告的 `mutations`。

1. 两份已签名的上游重建程序在提议的输入上运行，给出规格在这个矩阵元上的取值。
2. 内核证明登记声明在这里取规格的值。证不出时，这是登记声明与规格之间的差异，与揭题会话的 `mismatch` 走同一条路：内核证出登记声明取的是提议的 `original` 这另一个值时退回修改，其余情形转领域审核者。作者在对应表中改换矩阵元不能绕过这一步。
3. 规格的值等于提议的 `original`，且内核证明经 `V` 补丁后的声明在这里取提议的 `mutated`，并且它不等于规格的值：提议记为 `caught`，报告保存输入、矩阵元、两个取值、补丁和两条证明的公理依赖。
4. 提议的数值有误时，直接对应不能裁决它：规格的值不等于 `original`，或补丁后的取值不是 `mutated`。提议记为 `unsettled`，裁决为 `needs_proof`，并写明原因。作者不替审核者改数值，只能在对应表中重述：内核证明补丁后的声明取重述的值且不等于规格的值，提议记为 `restated`，报告同时保存审核者的数值和作者的数值，并转领域审核者，由其确认这条变异就是所提的改动。提议的矩阵元区分不了这条变异时，作者连同矩阵元一起重述，处理相同。重述的数值与提议本来就一致时仍记为 `caught`。

对应表写了 `VARIANTS` 中没有的名字时，提议记为 `unsettled`。

审计提出的变异在 `VARIANTS` 中还没有对应的补丁时，作者把它加进这种边界自己的 `VARIANTS`，写在 `boundaries/<边界>/target.py` 中，不改顶层的 `target.py`，再在对应表中写上它的名字，然后重新 `run`。这次运行不启动任何会话，只重做内核检查并重新签发报告。

**检查文件的声明。** 模型每种边界的 `Checks.lean` 含下列声明，名称和陈述的形式是固定的。参照定义的首行占一行，签名的参照式在下一行，缩进两格，与签名原文逐字节相同。定理都写在 `namespace ReviewChecks` 之内，文件至少有一条定理，每条定理的公理依赖都受检查。

| 声明 | 形式 | 由谁写，工具怎样核对 |
| --- | --- | --- |
| `expand_entry` | 策略宏，写在 `namespace ReviewChecks` 之前，证出登记声明在给定输入上的一个矩阵元 | 作者写。运行者生成的用例引理、探测和变异检查都以 `by expand_entry` 为证明，并把文件中 `namespace ReviewChecks` 之前的部分用作这些引理的开头 |
| `allowed_size` | 可选的策略宏，位置同上，见「模型用例」 | 作者写。只有允许尺寸不是全体正整数的模型需要 |
| `refOneSite` | `noncomputable def refOneSite : Parameters → (Fin 1 → Fin d) → (Fin 1 → Fin d) → ℂ :=` | `reference --write` 写入，工具逐字节核对。测试用例表在这种边界上有一行以符号形式给出整个一格点矩阵时使用，判定规则见「模型用例」 |
| `refOneSiteHypothesis` | `def refOneSiteHypothesis : Parameters → Prop :=` | 同上，与 `refOneSite` 同时使用。它是那一行对参数的前提，没有前提时是 `fun (p : Parameters) => True` |
| `refEntry` | `noncomputable def refEntry : Parameters → ℂ :=` | 同上。没有那样一行时使用，与 `refOneSite` 二者取一 |
| `refSizes` | `def refSizes : ℕ → Prop :=` | 同上，每种边界都有 |
| `sizes` | `theorem sizes (p : Parameters) (N : ℕ) : N ∈ (<边界>.family p).sizes ↔ refSizes N` | 作者证明。工具按文字核对陈述，内核检查证明 |
| `oneSite` | `theorem oneSite (p : Parameters) (h : refOneSiteHypothesis p) (s t : Fin 1 → Fin d) : (<边界>.family p).hamiltonian 1 <尺寸证明> s t = refOneSite p s t` | 作者证明，使用 `refOneSite` 时需要。名称和参数顺序固定。运行者在文件末尾追加一条陈述在登记声明全名上的 `example`，以 `ReviewChecks.oneSite p h s t` 证出 |
| `referenceEntry` | `theorem referenceEntry (p : Parameters) : <矩阵元> = refEntry p`，见「模型用例」 | 作者证明，使用 `refEntry` 时需要。运行者同样追加一条 `example`，以 `ReviewChecks.referenceEntry p` 证出 |

子域的检查文件 `conditions/<子域>.lean` 含 `def reference : Parameters → Prop :=` 和 `theorem equivalent (p : Parameters) : <谓词> p ↔ reference p`。子域登记了尺寸集合而参照会话也写出了链长条件时，另含 `def referenceSizes : ℕ → Prop :=` 和 `theorem sizesEquivalent (N : ℕ) : 0 < N → (N ∈ <尺寸集合> ↔ referenceSizes N)`。见「参数域用例」。判据的检查文件用自己取的名字陈述两个参照命题，工具只要求每个签名的参照式各占一行、缩进两格。

`reference` 按冻结的参照阶段给出这些参照定义，先验证该阶段的签名。不带 `--write` 时打印参照定义和陈述已固定的定理，即 `sizes` 以及 `oneSite` 或 `referenceEntry`。带 `--write` 时写入检查文件：文件中已有的同名参照定义在原位替换，缺少的插在 `namespace ReviewChecks` 一行之后，其余内容不动。检查文件不存在时新建一个，只有导入、`open`、命名空间和参照定义，宏和证明由作者补全。对判据只打印两个参照式，不写文件。

```sh
python3 tasks/review_lean.py reference --target mixed_field_ising --boundary openFree
python3 tasks/review_lean.py reference --target mixed_field_ising --boundary openFree --write
python3 tasks/review_lean.py reference --target mixed_field_ising --condition nonzeroCouplings --write
```

参照式可能用不到自己的参数，例如一个与参数无关的矩阵元。复核把警告当作错误，未使用变量的警告会使这样的定义编译失败。`reference --write` 在模型检查文件的这类定义之上多写一行 `set_option linter.unusedVariables false in`。子域的检查文件不得设置选项，这一行由运行者在编译时加在 `reference` 定义之上，文件本身不变。

### 判据的对象目录

判据的布局与此不同。它的检查文件和 `proof_plan.json` 放在对象目录顶层，`target.py` 中的 `BOUNDARIES` 列出复核的边界，`BLIND_CONTROL` 给出盲读对照所用的变异。`proof_plan.json` 以「对象名/边界名」为键分别记录每种边界。给已有报告的判据补一种边界时，可以把新边界的文件放进 `boundaries/<边界>/`：这个目录一出现，该边界就算作待复核的边界，目录里的 `target.py` 在顶层表格之上增补或覆盖，目录里没有的文件取顶层的。

**提示词不由提交者写。** 审核会话读到的每一句指令都来自共用工具或族目录。判据的参照提示词是共用的 [`reference-criterion.md`](reference-criterion.md)，材料由工具从文档的两节、引用的目录单元和 `Core/` 声明的类型生成。自旋 1/2 链的参照提示词、探测约定和变异类别写在族目录的 `hooks.py` 里，各条链只提供表格，不另设自己的 `hooks.py`。族目录里的文件由同族每个对象的报告绑定，和顶层的共用工具一样对待。提交者若能改写提示词，就能告诉参照会话该写什么、告诉揭题会话该提哪些变异，独立性随之失效。

**对象目录不能裁决审核意见。** 审核会话的某一项不是 `match` 时，对象目录可以用 `rebuttal` 钩子附上答复，例如指出一条已证出的引理。有答复的意见转领域审核者，报告同时保留审核意见和答复。答复不能把意见改成通过，内核已证出反例的意见不接受答复。

新增对象时添加它的目录，不修改共用工具。自旋 1/2 链放在 `targets/spin_half/` 下，只需要顶层的 `target.py` 和每种边界目录里的三个文件。新对象暴露出共用工具的缺陷时，修复单独提交一个 PR，带回归测试，先于该对象的提交合并。对象的回执在合并后的工具上签发，这样签发回执的工具不是提交者为了通过而改的。共用工具确实需要修改时，已签发的每份报告都要在[存档表](../lean_review_versions.py)中登记：一行写明报告的工具清单摘要、仍保存这些工具的 Git 提交和对象。此后这些报告按该提交的工具重放，不必重新签发。存档表自身不在绑定范围内。

## 何时复核

英文规格按二级标题决定是否触发 Lean 复核。新增、删除或修改下表的触发章节，都使对应条目的 Lean 回执过期。两个章节互相改名按删除和新增处理。模型的参数子域是例外，见下文「参数子域」。

| 文档 | 触发 Lean 复核 | 免于触发 Lean 复核 |
| --- | --- | --- |
| 模型 | `Hamiltonian`、`Special boundaries`、`Physical constraint`、`Parameters and subdomains`、`Test cases`、`Lean correspondence` | `Known symmetries and conserved quantities`、`Equivalences and related models`、`Sources and rationale` |
| 判据 | `Criterion condition`、`Scope`、`Test cases`、`Lean correspondence` | `Sources and rationale` |

影响 Lean 实现的约定应写进触发章节。导言、一级标题、翻译链接和其他二级章节免于触发 Lean 复核。各章按名称分别计算内容摘要，忽略章节位置、分隔章节的空行和换行符格式，保留章内段落、表格、代码和三级标题。空章节的新增或删除也会被识别。自然语言审核和翻译检查各自按原规则执行。

在仓库根目录运行以下命令，可查看各登记对象从指定 Git 版本到工作区有哪些触发章节发生了变化。该命令只读文档和 TOML，签名有效性、源码和工具链由重放校验。

```sh
python3 tasks/review_lean.py sections --base HEAD
```

对象和它的边界取自 TOML 的登记，基线和工作区各读一次，不取自对象目录，所以提交刚写好文档和 TOML、还没有建对象目录时，结果已经是对的。每个对象先占一行，列出发生变化的部分，或写「无触发章节改动」。模型的一个部分属于一种边界或一个子域，例如 `openFree: Hamiltonian` 和 `subdomain <子域>`，这里只比较基线和工作区都登记了的边界。其余的边界各占一行，缩进写在对象之下。

| 边界的情况 | 输出 | 含义 |
| --- | --- | --- |
| 工作区的 TOML 登记了，基线没有 | 新登记的边界，须走完整流程 | 新边界的报告从头签发。对象目录里还没有它的目录时一并指出 |
| 两边都登记，声明改了指向 | 登记的声明由旧名改为新名，须走完整流程 | 同上 |
| 基线登记了，工作区没有 | 登记已撤下 | |
| 模型文档的设定表列出了，TOML 没有登记 | 尚未形式化 | 只是提示，不是错误。这种边界没有报告，也不需要 |

还没有 TOML 的模型也列出，注明「尚无 Lean 登记」，设定表中的每种边界都是尚未形式化。

已登记的模型若在共用文字中点名边界，命令在列完各对象之后报错，返回 1，见下文「共用文字不点名边界」。对还没有 TOML 的模型，同样的地方只作为建议列出，不算错误。各边界的报告都按存档表重放的模型也是如此，与 `run`、`replay` 和 `check` 一致：这些地方缩进列在对象之下，注明「提示」，不算错误。只要有一种登记的边界不按存档表重放，例如新登记的边界，命令照常报错。判定报告是否按存档表重放要验证报告的签名，所以只有这时 `sections` 才需要 `LEAN_REVIEW_PUBLIC_KEY`。

[回归测试](../test_lean_review_sections.py)在临时仓库里用自带的一个链模型和一个判据的文档逐章验证新增、修改和删除，并验证补充出处后，旧上游回执会被拒绝，有效重签后可以沿用已冻结的 Lean 证据。所需的上游回执由测试自己签发，所以它不依赖已登记的条目。

**边界。** 模型的每份边界报告只读文档为这种边界写的内容，绑定的章节摘要和目录单元也按这份内容计算。只为别的边界写的内容有四处，都不在其中：设定表「Boundary」一行里别的边界 ID，「Test cases」表中别的边界的行，「Special boundaries」表中别的边界的行，以及标题只点名别的边界的边界小节。边界小节是触发章节里标题以 `### Boundary` 或 `### Boundaries` 开头、并用代码格式点名边界 ID 的三级小节，例如 `` ### Boundary `openFree` ``，到下一个三级标题为止。标题点名的边界须都在设定表中，否则签发报错。公用边界的报告不读「Special boundaries」一节。特殊边界的报告读自己的一行，并经这一行依赖基底的目录单元。其余文字对每种边界都算数，例如公式、记号说明和「Allowed sizes」一行，改动它们会使每种边界的报告过期。所以给模型补一种边界时，把新内容写在上述四处，已有边界的报告照常重放。判据的报告仍读整节。[回归测试](../test_lean_review_boundaries.py)用一个自带的模型验证这一点，不依赖已登记的条目。

**共用文字不点名边界。** 上述四处之外的文字是共用文字，每种边界的报告都读。只对一种边界成立的陈述若写在这里，补边界时就得改写或移走，已有的报告随之过期，所以这样的陈述从文档的第一版起就写进边界小节，只有一种边界的模型也不例外，写法见[模型指南](../../catalog/models/README.zh.md)「只属于一种边界的文字」。工具检查其中能机械判定的部分：模型的共用文字不得用代码格式点名边界。

- **什么算点名。** 行内代码中的一个标识符，按 `.` 分成各段后有一段是设定表「Boundary」一行中的边界 ID，例如 `periodic`、`.periodic`、`periodic.family` 和 `Chain.productSum .periodic N` 中的 `periodic`。或者它含有 TOML 的 `[boundaries]` 为一种边界登记的声明，例如登记为 `<Model>.periodic` 时的 `<Model>.periodic` 和 `Lean4QIntegrability.<Model>.periodic`。登记声明的名字不必与边界 ID 相同。还没有 TOML 的模型只按边界 ID 判定。
- **哪些文字不查。** 设定表的「Boundary」一行。设定表的「Allowed sizes」一行，模型指南要求各边界尺寸不同时在这一行分别写出。「Test cases」和「Special boundaries」两张表的各行。边界小节，其中可以提到别的边界。「Parameters and subdomains」子域表的各行和 `### Parameter subdomains` 之下的说明，它们由子域的回执读取，而子域的精确条件可以限定边界。围栏代码块和 HTML 注释。
- **何时检查。** `run`、`replay` 和 `check` 处理模型的一种边界时，在启动任何审核会话之前检查这个模型的文档，`sections` 检查每个已登记的模型。报错逐处列出章节、点名边界的标识符、应移入的小节 `### Boundary `<边界>`` 和这个标识符前后的文字。按存档表重放的报告用它签发时的工具，不受此限：`replay` 和 `check` 不对这样的报告做这项检查，`sections` 对各边界报告都按存档表重放的模型只把这些地方列为提示。判据不查。`check_models.py` 不查，所以没有 Lean 登记的模型文档不必为此修改。
- **查不到的。** 检查只认名字。不点名边界而只对一种边界成立的话它发现不了，例如「首尾相接的键与其余的键系数相同」，或测试用例表某一行的推导。这些仍按模型指南写进边界小节，由写文档和审文档的人把关。

陈述移入小节后，这种边界的报告照常读到它，别的边界的报告不再读它。[回归测试](../test_lean_review_boundaries.py)验证按这一规则写成的文档在只于新边界的位置增补之后仍然通过，已有边界读到的内容不变。

**参数子域。** 模型文档中属于某个子域的文字只由该子域的回执读取，边界报告不读。属于子域的文字有两处：「Parameters and subdomains」子域表中该子域的一行，以及「Lean correspondence」中三级标题 `### Parameter subdomains` 之下提到该子域的段落。这个标题之下的每一段都要点名至少一个子域表中的子域，否则签发报错，应把该段移到标题之前。新增或修改一个子域，只改变它自己的那一部分，各边界的报告照常重放。子域表的一行限制链长时，这项限制也只由子域的回执复核：模型为这个子域登记一个尺寸集合，边界报告不读它。子域的回执默认不读「Hamiltonian」一节。一行借那一节定义的对象陈述时，模型在 TOML 的 `[sections]` 表中为这个子域登记那一节，回执于是另读其中各边界共用的文字，见「借算符陈述的子域」。

触发范围按登记声明实际依赖的本库定义计算，精确到声明。报告对入口依赖闭包中 `Core/` 之外的每个本库声明记录类型、定义体和结构字段的摘要，模型目录里的辅助定义也在其中。例如只改混合场 Ising 的 `hamiltonian`，即使登记的 `periodic` 声明和 `Core/` 都没有变，也触发复核。同一个文件里入口不依赖的声明不在其中，所以在 `Conditions.lean` 里新增一个谓词，或在模型目录里增删引理，不触发边界报告。`Core/` 仍按源文件绑定，因为领域审核者签批的单位是文件。

**Lean 自动生成的辅助常量按内容命名。** Lean 把嵌在项里的证明提成定理 `<声明>._proof_N`，把 `match` 的分支提成定义 `<声明>.match_N`，名字取自最先用到它的声明，之后写法相同的声明直接复用。按这个名字绑定时，一种边界的报告会记下另一种边界的声明名，例如模型目录里两个辅助定义写了同样的项，后一个复用前一个名下的 `_proof_1`，只依赖后一个的报告就会随前一个的改动或删除而过期。所以读取依赖图时，`Core/` 之外的这类常量改用内容命名：提出的证明按它的命题，匹配器按它的类型和定义体，名字形如 `Lean4QIntegrability.Auxiliary.proof_<摘要前 16 位>`。命题相同的几条证明算作同一个常量，排在依赖图末尾。报告的 `constants`、盲读材料和审核材料里出现的都是这个名字。变异改变了某条证明的命题时，它得到一个新的名字，盲读对照沿用原表述的匿名对应并为它补一个新的代号。`Core/` 里的辅助常量保留原名，它们随源文件绑定。

| 改动 | 流程 |
| --- | --- |
| 新增登记，或登记声明实际依赖的任一本库定义发生变化 | 完整流程 |
| TOML 的 `module` 或某种边界在 `[boundaries]` 中改指向 | 完整流程 |
| 给模型补一种边界：新增一个声明，不改已有边界依赖的定义，`[boundaries]` 加一行，文档只在属于新边界的位置增补，对象目录只新增 `boundaries/<边界>/`，不改顶层的 `target.py` | 新边界走完整流程。已有边界的报告不过期 |
| 重新签发模型的一种边界，只改它自己的 `boundaries/<边界>/` | 这种边界走完整流程。其他边界的报告不过期 |
| 改动模型对象目录顶层的 `target.py` | 每种边界都重新签发 |
| 只新增或修改参数域谓词，包括子域表中它的一行、`### Parameter subdomains` 下它的说明和 `[conditions]` 中它的一项 | 只签发这个谓词的回执：一个会话先冻结参照式，内核证出等价后在同一会话揭题。边界报告不过期，谓词用到的 `Core/` 和目录单元已签批时不转人工 |
| 多个登记共同依赖的 `Core/` 定义发生变化 | 依赖它的每个模型和判据都走完整流程 |
| 工具链或 `lake-manifest.json` 变化 | 重跑全部自动检查并重新签发，回执记录新版本。大语言模型环节不重跑，否则每次升级 Mathlib 都要重审全部登记 |
| 只改证明、引理或 `Results/` | 不触发，由验证器处理 |

**前置条件。** 签发和重放均须通过当前自然语言回执的签名、内容及必要的人工审核校验。例如，只补文献可能需要重新签发自然语言回执。有效重签后，只要触发章节、公共目录和其他 Lean 输入相同，已有的新版 Lean 回执仍可重放。

### 给已有模型补一种边界

按下面的顺序做，已有边界的报告不过期。每一步的细节在所链接的指南里。

1. **模型文档。** 按[模型指南](../../catalog/models/README.zh.md)「只属于一种边界的文字」，只在属于新边界的位置增补：设定表「Boundary」一行加上它的 ID，「Test cases」表加它的行，特殊边界在「Special boundaries」表加一行，文字、公式和推导写进各章节里它自己的小节 `### Boundary `<边界>``。共用文字、已有边界的行和小节都不动。设定表「Allowed sizes」一行每种边界的报告都读：新边界的允许尺寸不同而须改这一行时，已有边界的报告过期，须重新签发。中英文两版一起改并记录。然后运行下面两条命令。`sections` 应在模型名之后写「无触发章节改动」，并把新边界列为尚未形式化。它若列出已有边界的部分，例如 `periodic: Hamiltonian`，说明改动碰到了这种边界的报告所读的文字，先改回去。

   ```sh
   python3 tasks/check_models.py
   python3 tasks/review_lean.py sections --base origin/main
   ```

2. **模型回执。** 文档的定义章节变了，按[模型表述复核](../model_review/README.md)重新签发模型回执。Lean 复核以现行的模型回执为前置条件，重签之后已有边界冻结的 Lean 证据照常沿用，见上文「前置条件」。
3. **Lean 声明。** 按[提交模型的 Lean 表述](../../Lean4QIntegrability/Models/README.zh.md)「以边界为参数」。Hamiltonian 和链族已经以边界为参数时，新增一个具名声明，类型为 `Model (ChainFamily .<边界>)`。已有的定义把边界写死时，为新边界另写定义。两种情况都不改已有边界的声明和它依赖的定义。在 TOML 的 `[boundaries]` 加一行，在模型文档「Lean correspondence」里新边界的小节写明登记的声明。运行 `lake build --wfail`、`python3 tasks/check_models.py` 和 `python3 tasks/generate.py`。此时 `sections` 把新边界列为新登记。
4. **对象目录。** 新增 `boundaries/<边界>/`，放这种边界的 `target.py` 和内容为 `{"mutations": {}}` 的 `proof_plan.json`，见「模型的对象目录」。`target.py` 给出 `BLIND_CONTROL` 和 `CASES`，盲读对照的变异在 `CASES` 中须有一行。顶层的 `target.py` 不改，新边界自己的变异写进它目录里的 `target.py`。`Checks.lean` 在下一步写。
5. **签发新边界的报告。** 第一次 `run` 冻结参照式后返回 3，用 `reference --write` 生成 `Checks.lean` 并补全证明，再 `run`。裁决为 `needs_proof` 时用 `plan --write` 列出提议，在 `proof_plan.json` 中逐条对应后再 `run`。需要时由领域审核者 `approve`。新边界是 `openFree` 而 `catalog/boundaries.md#openFree` 或 `Chain.lean` 的现行摘要还没有人签批过时，报告为此转人工，签批即核对线性区间，见「复用 `Core/`」。

   ```sh
   python3 tasks/review_lean.py run --target <对象> --boundary <边界> --base origin/main --key "$review_signing_key"
   python3 tasks/review_lean.py reference --target <对象> --boundary <边界> --write
   python3 tasks/review_lean.py plan --target <对象> --boundary <边界> --write
   ```

6. **确认已有边界的报告。** `sections` 对已有边界不列出任何部分。对每种已有边界运行 `replay`，裁决和报告的 SHA-256 应与补边界之前相同。最后 `check` 重放全部登记，包括新边界的报告和各子域的回执。

   ```sh
   python3 tasks/review_lean.py sections --base origin/main
   python3 tasks/review_lean.py replay --target <对象> --boundary <已有边界>
   python3 tasks/review_lean.py check --base origin/main
   ```

## 自动检查

| 检查 | 验证什么 | 现状 |
| --- | --- | --- |
| 构建 | `lake build --wfail` 零警告通过 | 已有 |
| 登记 | TOML 中的声明可解析，ID、`[boundaries]` 中的边界和子域名与文档一致，任务和状态页可重新生成。`module` 能从根模块 `Lean4QIntegrability.lean` 沿 `import` 到达，否则 `lake build` 不编译它，构建会空过 | 已有。`module` 的检查在 `check_models.py` 和 `check_criteria.py` 中 |
| 声明类型 | 模型声明的类型为 `Model S`，判据声明为 `Criterion S`，参数域谓词为 `Param → Prop` | 模型和判据的报告按 TOML 的声明和类型编译。谓词的类型在它自己的回执中对每个登记边界的 `Param` 核对，覆盖没有任务引用的子域 |
| 可信基 | 登记声明和用例引理的依赖中只有 `propext`、`Quot.sound`、`Classical.choice`，没有 `sorryAx` 和自定义公理 | 对登记入口和具名用例引理逐个检查，子域回执检查等价引理 |
| 模型用例 | 见「模型用例」 | 试点核验一格点符号矩阵和两格点公开整列 |
| 允许尺寸 | 见「允许尺寸」 | 每个模型的检查文件证明登记的尺寸集合等于参照会话写出的集合 |
| 参数域用例 | 见「参数域用例」 | 每个子域的检查文件证明登记谓词与参照会话写出的谓词在全部参数上等价 |
| 判据用例 | 见「判据用例」 | 试点已实现参照等价、情形题及变异检查 |
| 定义文件卫生 | 定义所在的文件不引入 `notation`、`macro`、局部 `instance`，不遮蔽 Mathlib 的同名定义，`set_option` 只限单条声明并注明原因 | 试点扫描定义模块中的命令，标识符按 Lean 解析结果核验 |
| 影响面 | 列出依赖被改动定义的模型、判据、命题和验收记录，受影响的证明重新验收 | 每次签发和重放时按当前登记列出任务和模块依赖涉及的验收目标。清单随新登记变化，不写入签名报告。后续自动触发重新验收待接入 |

### 机器确认的范围

用例引理确认的是登记声明在给定输入上的取值。有限个用例不能确认整个尺寸族，族的忠实性仍靠「揭题逐项对照」核对一般公式。等价引理确认两段 Lean 命题等价，它覆盖不到两者共用的 `Core/` 原子定义，这些定义与术语目录的对应同样靠逐项对照。

每条用例引理在回执中记录四项：所依据的自然语言回执的摘要和用例编号；输入的尺寸、边界和参数；比对的是全矩阵、一列还是一个矩阵元；期望值的来源。来源取下列之一。

| 期望值的来源 | 生成什么 |
| --- | --- |
| 文档给出对任意参数成立的符号结果 | 对全部参数量化的 Lean 命题。审核会话只看登记声明的类型签名和参数结构，把文档的结果写成命题并冻结，然后才看定义 |
| 回执中标为 `exact`，且输入与期望值中的数值均以 JSON 整数给出 | 按该行指定的全矩阵、列或矩阵元生成 Lean 等式。复数的实部和虚部须分别为整数 |
| 标为 `exact` 的用例含小数或指数形式的 JSON 数值，如 `2.0` 或 `1e0` | 只用于重建程序比对。首版按原始 JSON 数值的写法判断，浮点比较相等也不能据此签发 Lean 等式 |
| 回执中标为 `sampled` 或 `hidden` 的用例 | 不生成 Lean 等式。这些值按浮点容差比较，只用于盲读程序的比对 |

整数要求也适用于逐格点参数数组和期望矩阵中的每个数值。以后若支持非整数有理数，在回执中分别记录整数分子和非零整数分母。文档给出的符号公式仍可在精确参数点代入，回执将这类等式的来源记为该公式。

### 模型用例

命题陈述在登记的声明上，不陈述在辅助定义上，这样从参数到 Hamiltonian 的整个过程，连同允许尺寸集合和单点维数，都在检查范围内。运行者从英文模型表述 Hamiltonian 设置中选择格点目录条目，读取条目给出的固定单点维数 $d$。基矢是函数 `Fin N → Fin d`，字符串从左至右逐格记录十进制标签，保留前导零；每个标签须小于 $d$。例如 `spinHalf` 的标签为 0、1；`spinOne` 的标签为 0、1、2，对应磁量子数 $+1,0,-1$。矩阵的行、列分别对应输出与输入基矢。

下例对应混合场 Ising 文档测试用例表中周期边界 $N=1$ 的一行，该行对任意 $(J,g,h)$ 给出 $H_1=-JI-gX-hZ$。两条命题分别断言 $\langle1\rvert H_1\lvert0\rangle=-g$ 和 $\langle0\rvert H_1\lvert0\rangle=-J-h$，均已编译通过。

```lean
example (p : Parameters) :
    (periodic.family p).hamiltonian 1 Nat.zero_lt_one (![1] : Fin 1 → Fin 2) (![0] : Fin 1 → Fin 2)
      = -(p.g : ℂ) := by
  simp [periodic, model, family, hamiltonian, Chain.productSum, Chain.productAt,
    Boundary.starts, Op.site, Op.tensor_mul, Chain.offset, Pauli.matrix]

example (p : Parameters) :
    (periodic.family p).hamiltonian 1 Nat.zero_lt_one (![0] : Fin 1 → Fin 2) (![0] : Fin 1 → Fin 2)
      = -(p.J : ℂ) - p.h := by
  simp [periodic, model, family, hamiltonian, Chain.productSum, Chain.productAt,
    Boundary.starts, Op.site, Op.tensor_mul, Chain.offset, Pauli.matrix]
  ring
```

**参照式走哪条路。** 模型在一种边界上的参照式有两种写法，由测试用例表决定，规则在 `pipeline.one_site_rows` 中。表中这种边界上恰有一行同时满足下列三条时，参照会话写出一格点矩阵；一行也没有时写出一个矩阵元；多于一行时运行报错，由文档作者合并。

1. 「$N$」一格是 `1`。
2. 「Parameters」一格以 `Any` 开头，所以结果对一个范围内的参数成立，不是一个参数点上的数值。
3. 「Input」一格只有 `$H_1$`，所以结果是整个矩阵。只给出一列的行，例如 `$H_1\lvert1\rangle$`，不算。

不满足这三条的一格点行仍是普通的测试用例，由重建程序和用例引理核对。参照会话若拿到这样一行，只有借助行外的知识才能补全矩阵，所以不让它写一格点矩阵。

**一格点矩阵。** 参照会话只读到那一行和参数字段的类型，写出两个单行的 Lean 项并冻结：`model_one_site` 是结果一格给出的矩阵元 $\langle s\rvert H_1\lvert t\rangle$，`model_one_site_hypothesis` 是参数一格对参数的全部前提，类型为 `Parameters → Prop`，没有前提时是 `fun (p : Parameters) => True`。检查文件把它们原样记为 `refOneSite` 和 `refOneSiteHypothesis`，再证明名称和参数顺序都固定的定理 `oneSite`。运行者在文件末尾追加下面这条陈述，写在登记声明和参照定义的全名上，由 `ReviewChecks.oneSite p h s t` 证出。所以内核核对的陈述由工具给出：对满足前提的全部参数和全部基矢，登记族在一格点上的 Hamiltonian 等于冻结的参照矩阵。检查文件不能换一个前提、换一个定义或只证其中几个矩阵元。`oneSite` 必须是 `theorem`，它的公理依赖受检查。

```lean
example (p : Parameters) (h : ReviewChecks.refOneSiteHypothesis p) (s t : Fin 1 → Fin 2) :
    (MixedFieldIsing.periodic.family p).hamiltonian 1 (by change 0 < 1; decide) s t =
      ReviewChecks.refOneSite p s t :=
  ReviewChecks.oneSite p h s t
```

证明用不到前提时，例如前提是 `True`，`oneSite` 把它绑定为 `_`，写成 `(_ : refOneSiteHypothesis p)`。复核把警告当作错误，具名而未使用的前提编译不过。运行者按位置传入参数，绑定名可以任取。

前提只由参照会话写出，内核不核对它是否写全、是否可满足：前提比那一行更强时，定理对被排除的参数不作断言，前提自相矛盾时定理空真。所以揭题材料把这条陈述、两个参照定义和「内核已核对其证明」一并交给揭题会话，要求它像核对参照式一样把前提与规格对照。陈述、参照定义和证明的公理依赖记入报告的 `kernel.reference`，两条路都有这一项。

**一个矩阵元。** 没有那样一行的边界由参照会话写出一个矩阵元：它只读「Hamiltonian」一节和参数字段的类型，对全部参数推出指定行、列上的矩阵元，写成类型为 `Parameters → ℂ` 的 Lean 项并冻结。指定的矩阵元取盲读对照的区分用例，内核已证出登记声明和盲读对照的变异在这里取值不同，所以参照式约束的正是盲读必须分辨的那一项。检查文件把这一项原样记为 `refEntry`，再证明 `referenceEntry`。运行者在文件末尾追加一条陈述在登记声明全名上的 `example`，由 `referenceEntry` 证出，所以检查文件不能把参照式陈述在别的定义上。这条定理的名称同样固定，检查文件缺少它时运行在启动会话之前停下。

```lean
noncomputable def refEntry : Parameters → ℂ :=
  fun (p : Parameters) => 2 * ((p.Jx : ℂ) - (p.Jy : ℂ))

theorem referenceEntry (p : Parameters) :
    (periodic.family p).hamiltonian 2 (by allowed_size)
      (![1, 1] : Fin 2 → Fin 2) (![0, 0] : Fin 2 → Fin 2) = refEntry p := by
  unfold refEntry
  expand_entry
```

尺寸属于允许集合的证明默认是 `0 < N`。允许尺寸不是全体正整数的模型，在检查文件 `namespace ReviewChecks` 之前声明一条名为 `allowed_size` 的策略，用例引理、探测和变异检查都用它证明尺寸合法，例如 `macro "allowed_size" : tactic => `(tactic| (change 2 ≤ _; decide))`。探测的尺寸不在允许集合内时，这条策略证不出，探测作废。矩阵元不是实数时写成实部和虚部两个整数，例如 `[0, -2]`，分歧候选和变异的取值同样如此。

基矢字面量要写出类型 `Fin N → Fin d`（生成时把 `d` 替换为维数），因为单点维数是链族的一个字段，不标注时数字字面量无法确定类型。取定参数的矩阵元在混合场 Ising 的两种边界上对 $N\le3$ 试过，一条 `simp` 再加 `norm_num` 即可证出。$N=2,3$ 时需要 `Mathlib.Algebra.BigOperators.Fin` 中的 `Fin.sum_univ_two`、`Fin.prod_univ_three` 等引理展开求和与乘积。

### 允许尺寸

参照会话只读设置表的「允许尺寸」一行，把尺寸集合写成类型为 `ℕ → Prop` 的 Lean 项并冻结。检查文件把这一项原样记为 `refSizes`，再证明 `N ∈ (periodic.family p).sizes ↔ refSizes N`。引理证出后，登记的尺寸集合与文档的允许尺寸恰好相等，`sizes` 项由它裁决。证不出说明两者不同，修正 Lean 定义或文档后再复核。

`ChainFamily` 的 `positive` 字段要求登记的尺寸全为正。辅助定义 `hamiltonian p N` 可以对所有自然数有定义，它在登记尺寸之外的取值不属于登记的模型，不逐模型核对。短链上局域项怎样求和由边界目录和 `Chain.productSum` 决定，每个模型用一格点和两格点的用例引理核对。自旋 1/2 链另有「去掉一格点自键」和「两格点只计一次」两类变异。

### 参数域用例

每个登记的参数域谓词有自己的回执，由一个会话分两步完成。

1. **参照式。** 会话只拿到子域表中这一行、参数说明和 `Parameters` 的字段类型，看不到登记的谓词和文档对它的说明。它把这一行写成类型为 `Parameters → Prop` 的单行 Lean 项，只用字段、逻辑联结词、等号、序和算术。这一项签名冻结。为子域登记了「Hamiltonian」一节时，会话拿到的材料和可用的词汇更多，见下文「借算符陈述的子域」。
2. **等价。** 检查文件 `conditions/<子域>.lean` 把参照式原样记为 `reference`，再证明 `theorem equivalent (p : Parameters) : <谓词> p ↔ reference p`。运行者在文件末尾对每个登记边界追加一条陈述在全名上的 `example`，所以检查文件里的同名定义不能顶替登记的谓词或参数类型。检查文件不得声明记号、宏、实例或选项。
3. **揭题。** 同一个会话随后看到登记的谓词、登记的尺寸集合、它们依赖的定义和文档对它们的说明，回答三项：`condition`，登记的谓词是否恰好接受这一行的参数；`sizes`，登记的尺寸集合是否恰好接受这一行允许的链长，这一行不限制链长且没有登记尺寸集合时为 `match`；`lean_crosswalk`，文档的说明是否属实。等价既已证出，只有它发现自己的参照式不忠于这一行，或类型、类型类、结构字段另带条件时才报告差异。

三项都是 `match` 且用到的 `Core/` 和目录单元都已签批时，回执自动通过。任何一项不是 `match` 都转领域审核者，这一步不会自动退回。三项都是 `match`、只因单元尚未签批而转人工的回执，在这些单元于别处获批后重放即了结，规则与边界报告相同，见「复用 `Core/`」。等价证不出说明谓词与文档不同，修正其中一方后再签发。

**限制链长的子域。** 子域表的一行可以只允许一部分链长，例如「只取偶数链长」。谓词的类型是 `Parameters → Prop`，只约束参数，表达不了这样的限制。这时模型在 `Conditions.lean` 里另写一个类型为 `Set ℕ` 的尺寸集合，在 TOML 的 `[sizes]` 表中登记，键是子域 ID：

```toml
[conditions]
evenField = "DemoChain.evenField"

[sizes]
evenField = "DemoChain.evenFieldSizes"
```

这个子域上的命题于是陈述在 `Model.restrictSizes <边界声明> <尺寸集合>` 上，即每种边界的链族只取落在集合内的那些尺寸，Hamiltonian 不变。`Model.restrictSizes` 和 `ChainFamily.restrict` 是 [`Core/Catalog/SizeRestriction.lean`](../../Lean4QIntegrability/Core/Catalog/SizeRestriction.lean) 的定义，所以受限链族与登记声明在允许尺寸上相同不需要复核，要复核的只有尺寸集合。一个尺寸集合对模型的每种边界都适用，补一种边界时子域不用改。

尺寸集合由这个子域的回执一并复核：

- **参照式。** 参照会话的回答除 `reference` 外还有 `sizes`。这一行不限制链长时它是 `null`，否则是类型为 `ℕ → Prop`、以 `fun (N : ℕ) =>` 开头的单行 Lean 项，恰好对这一行允许的链长成立。链长为正和模型自己的允许尺寸不必重复写进去。谓词本身提到的尺寸仍写在 `reference` 里，例如「对每个正的偶数 $N$，场取某个形式」。
- **等价。** 登记了尺寸集合而 `sizes` 不是 `null` 时，检查文件把它原样记为 `referenceSizes`，再证明 `theorem sizesEquivalent (N : ℕ) : 0 < N → (N ∈ <尺寸集合> ↔ referenceSizes N)`。链族的允许尺寸都是正数，所以两者在 0 上不必一致。运行者同样在文件末尾追加一条陈述在全名上的 `example`。`reference --write` 把两个参照定义一起写进检查文件。
- **两边不一致。** 参照会话读出了链长限制而模型没有登记尺寸集合，或者模型登记了尺寸集合而这一行不限制链长，内核无从比较。回执记一项 `registered_sizes`，转领域审核者。前一种情形放过去，这个子域上的命题就会陈述在模型的全部尺寸上，这正是这项检查要拦住的。
- **绑定。** 尺寸集合与谓词一起作为依赖图的根，登记写进回执绑定的 `registration.sizes`，改动其中任何一个都使回执过期。回执的 `kernel.sizes` 记录参照会话的 `sizes`、登记的尺寸集合和内核是否比较了两者。

**借算符陈述的子域。** 子域表的一行是对参数的条件，默认只用参数本身写出，例如 $J\mathbf b=0$。参照会话只读「Parameters and subdomains」一节和这一行，就是以此为前提。有的行不是这样写的：它借「Hamiltonian」一节定义的对象陈述，例如「存在与 $S^n$ 和单点势 $V$ 都对易的非平凡正交投影」，而 $V$ 和各个单格点算符定义在「Hamiltonian」一节。参照会话读不到那一节，又不得引用库中的声明，就写不出忠实的参照式。这时模型在 TOML 的 `[sections]` 表中为这个子域登记那一节，键是子域 ID：

```toml
[conditions]
commonProjector = "DemoChain.commonProjector"

[sections]
commonProjector = ["Hamiltonian"]
```

值是章节标题的列表。能登记的只有 `Hamiltonian`，键必须是 `[conditions]` 中登记了谓词的子域，否则签发和重放在任何会话开始前报错。登记之后，这个子域的复核有四处不同：

- **所读的文字。** 回执另读「Hamiltonian」一节中各边界共用的文字，即 `shared_text` 给出的那一部分：边界小节和设置表的「Boundary」「Allowed sizes」两行不在其内。子域对每种边界都成立，只为一种边界写的文字由那种边界的报告读取。
- **参照会话的材料。** 除这一行和参数说明外，会话还拿到上述文字、这些文字引用的目录条目（`catalogs`）和谓词背后各 `Core/` 声明的名称与类型（`core_vocabulary`），做法与判据的参照命题相同。它可以使用这些 `Core/` 声明和 Mathlib 的矩阵代数，例如 `Matrix.IsHermitian` 和 `Commute`。它看不到模型的声明，也不得猜测其名称：每个算符都按文档的定义写出。登记的谓词可以使用模型的任何辅助定义，内核证出的等价把两者联系起来。
- **绑定。** 回执的 `binding.sections` 多出 `Hamiltonian` 一项，`binding.catalogs` 多出那段文字引用的目录单元。改动「Hamiltonian」一节的共用文字使回执过期，改动某个边界小节不会。这些目录单元尚未签批时，回执与边界报告一样只因 `unreviewed_core` 转人工，单元获批后重放即了结。
- **重放范围。** PR 的重放按回执所读的文字判断它是否被改动触及，登记了「Hamiltonian」一节的子域随那段共用文字一起重放。`sections` 命令仍只把子域表的一行和它的说明列为 `subdomain <子域>`：「Hamiltonian」一节的共用文字改动时，它列出各边界的 `Hamiltonian`，不单独列出这些子域。

没有登记的子域一切照旧：回执不读也不绑定「Hamiltonian」一节，参照会话的材料中没有 `core_vocabulary` 和 `catalogs`。只为需要的行登记，因为登记使回执随「Hamiltonian」一节的共用文字过期。给已签发回执的子域补上或撤下登记，回执绑定的章节随之改变，须重新签发。

登记或改动 `[sizes]` 之后，参照阶段不读 Lean，照常沿用。此前签过的 `definition.json` 和 `reveal.json` 绑定了旧的登记，`run` 报 `Stale stage: definition`，删去这两个文件后再 `run`，揭题接在原会话之后重问。

例如混合场 Ising 的 `nonzeroCouplings`，行内条件是 $J\ne0,\ g\ne0,\ h\ne0$。参照式的合取顺序由会话决定，与定义不同时等价要另证，不能用 `Iff.rfl`。

```lean
def reference : Parameters → Prop :=
  fun (p : Parameters) => p.J ≠ 0 ∧ p.g ≠ 0 ∧ p.h ≠ 0

theorem equivalent (p : Parameters) :
    nonzeroCouplings p ↔ reference p := Iff.rfl
```

参照式覆盖全部参数，所以不再另交接受点和拒绝点。每个登记的谓词都要有回执。

### 判据用例

**适用范围可满足。** 给出一个落在适用范围内的链族，或引用一条已有的 `applicable` 证明。

**参照命题与等价证明。** 审核会话依据已复核的自然语言表述，用 `Core/` 的词汇分别写出适用范围和判别条件的参照命题，量词按文档公式的顺序排列。它看不到登记定义的正文。参照命题冻结后，再证明登记的 `applicable`、`property` 分别与对应的参照命题等价。贡献者看着定义写出来的展开式不能充当参照命题，这样的等价可以用 `rfl` 证出，错误的量词顺序也会通过。等价证不出时，定位出两者的差异，或转人工。

**测试用例表。** 文档测试用例表的每一行都要说明如何覆盖，分两类处理。

| 类别 | 例子（`NoLocalCharges`） | 要求 |
| --- | --- | --- |
| 定义检查 | $S=\{2,4\}$ 不满足无界性前提，超出适用范围 | 合并前写成 `example` 并证出 |
| 需要独立证明的数学结论 | $N=k$ 时与 $H_k$ 对易的算符至少张成 $2^k$ 维 | 引用已有定理，或登记为后续证明任务 |

## 大语言模型检查

写 Lean 表述的会话不参加复核。四个环节依次进行，前一环节的交付物签名冻结后才开始下一环节。

**1. 盲读。** 新会话拿到匿名材料，其中标明登记入口的中性名字、类型和角色（模型、参数域或判据），并给出读懂该声明所需的定义和基矢编码。

匿名化使用 Lean 已解析的声明、字段投影和局部变量的绑定关系。`Core/` 与 Mathlib 的公共数学词汇保留。本库其余命名空间、声明和字段换成中性名字，局部变量按各自的作用域改名。例如 `p.h` 引用参数字段，`fun i h => …` 中的 `h` 引用局部假设，两者各有自己的对应。材料删去注释和文档字符串，文件名、导入路径中暴露模型或判据的部分也使用中性名字。运行者按对应表还原后，核对入口和依赖声明的类型与定义体，确保每个引用和变量绑定都指回原对象。

交给盲读者之前，运行者签名冻结匿名材料的摘要和标识符对应表。对模型，表中逐项记录文档参数名、Lean 参数字段及其匿名名。盲读者只收到匿名材料，原名、对应表、自然语言文档和回执留给运行者。同一模型的原版和变异版共用冻结的参数对应表，各版材料分别记录摘要。若须纠正对应表，保留原记录，重新冻结并重跑受影响的比对。

- 模型：交付 `reconstruction.py` 和 `findings.json`，接口与[模型盲重建提示](../model_review/blind.md)相同，参数按中性名字读取。运行者在同一固定镜像中运行这份程序，输入取模型回执中边界相符的全部公开和隐藏用例，参数名按对应表换成中性名字后传入，输出与回执中的有序基和全矩阵比对，容差沿用模型复核。
- 判据分三步，每步冻结后再进行下一步。第一步交付 `applicable` 和 `property` 两棵逻辑树以及否定判别条件所需的证据，格式与[判据盲审交付格式](../criterion_review/blind.md)相同，并与判据回执中两份冻结的逻辑树做同样的结构比较。第二步只给测试用例表的情形列，交付对每种情形的回答。第三步揭示预期。分步冻结使分歧能定位到读定义还是推导用例。
- 两者都列出 Lean 中必须靠猜才能读出含义的地方，例如取值依赖越界默认值的表达式。

**2. 揭题逐项对照。** 另一个会话拿到自然语言文档、Lean 源码、冻结的盲读和上一步的比对结果。每项填 `match`、`mismatch`、`extension` 或 `unclear`，并给出文档位置、Lean 声明和依据。`extension` 表示登记声明本身在文档范围之外另有取值，例如登记的尺寸集合比文档的允许尺寸多出一个链长。辅助定义对所有自然数有定义、登记的链族另行限制尺寸时，不算 `extension`，也不单列一项，只在 `sizes` 项的依据中提及。

| 对象 | 逐项核对 |
| --- | --- |
| 模型 | 基与格点顺序。每一项的算符、系数、符号和归一化。边界项计数和短链。允许的尺寸集合及其延拓。参数的类型和取值域。约束与扇区。参数域谓词不在其中，见「参数域用例」 |
| 判据 | 适用范围的每条编号前提。判别条件的每个原子关系。量词的顺序、作用域和依赖。术语与 `Core/` 定义按[术语目录](../../catalog/terms.md)的对应。退化情形，例如范围为 0、链长小于范围、允许尺寸集合有界 |
| 两者 | 文档中没有对应的显式 Lean 假设、而由类型承担的条款。藏在类型类、子类型或结构字段里的额外假设。自然数减法截断、除零、`Fin` 回绕和隐式类型转换。「Lean 对照」一节是否如实 |

- 每份报告只复核一个登记入口，即一种边界，模型和判据都是如此。规格为别的边界写的条款由那种边界自己的报告复核，在本报告中既不是 `mismatch` 也不是 `extension`。模型的材料只含文档为本边界写的内容，不列出该模型的其他登记，所以再登记一种边界不改变已签发报告的材料。判据的材料中 `registered_boundaries` 列出该判据登记的全部边界和各自的声明。模型的 `boundaries` 项只问本入口是否实现了规格为这种边界写的条款。
- 判据的适用范围、判别条件和自然语言回执中的每棵逻辑树，都先取到本报告的边界上再比较。文档写「周期或开边界的链族」而本入口的类型是 `ChainFamily .periodic` 时，`typed_scope` 填 `match`，逻辑树中只因文档覆盖多种边界而多出的析取支不算结构差异。「Lean 对照」审核同样按边界进行，每种边界读自己登记的声明，PR 基线没有登记这种边界时不审 `prior-lean`。
- 模型的 `mismatch` 是对矩阵元的断言，须附 `discrepancy`：本边界的一组输入、行和列的基矢，以及按规格和按登记声明分别应取的值。指不出这样的输入时填 `unclear`。裁决见下节。
- 判据的 `applicable` 和 `property` 分开核对，每条前提还要核对它放在哪一个里。`FailsClaim` 只否定 `property`，同一条前提作为合取条件换一个位置，`holds` 的含义不变，`fails` 的含义会变。
- 不是逐字对应的 `match` 要另填 `left_to_right` 和 `right_to_left`，分别写出两个方向的推导。只写「等价」不算依据。盲读逻辑树与冻结逻辑树的每处结构差异按同一规则处理。
- 对结构差异的裁决沿用判据复核的规定，由指定的独立模型给出。

**3. 找分歧。** 揭题会话提出可能使文档和 Lean 结论不同的具体情形，运行者核验每个候选。

- 模型的候选是一组合法输入。用原始参数运行自然语言回执中冻结的两份程序，用冻结的对应表转换同一组输入后运行 Lean 盲读程序。三份输出有差异时记为「重建分歧」，保存原始输入、匿名输入、有序基和三份输出中首个不同的矩阵元（标明行、列基矢及各自的值）。若有序基已经不同，改记首个不同的基矢或维数。
- 对上述分歧，用原始输入和原始基矢直接核验登记的 Lean 声明。期望值按「机器确认的范围」取自冻结的规格。在原声明上证出与规格不符，才把该分歧记为 `mismatch`，并保留反例。若证出与规格相符，定位并修正参数映射或相应的重建程序，重新冻结并复验。缺少精确依据或尚无法判定时记为 `unclear`，交领域审核。
- 判据的候选是一个链族连同预期结论，写成 Lean 的 `example`，证出或证否。

**4. 测试辨别力。** 揭题会话提出最可能的错误写法，每个写成对 Lean 定义的补丁。模型的提议是带矩阵元和两个取值的对象，对应和裁决见「模型边界的 `proof_plan.json`」，下表的「被抓住」对应那里的 `caught`。该提哪些类别由共用工具写明，对象目录不给提示。自旋 1/2 链的清单写在族目录的 [`hooks.py`](targets/spin_half/hooks.py) 中，末尾一项随所复核的边界而定。周期链问最短两种允许尺寸上多算或少算一条边界键。自由端开链问三种写法：保留首尾相接的键，即把开链写成了环，在至多三个格点、这条键改变矩阵元的每个允许尺寸上各提一条；去掉一条端点键；在端点格点上去掉或加倍一个单点项。首尾相接的键在两格点上只是把唯一的键多算一次，到三格点才成为一条单独的键，所以要问到三格点。其他边界按周期链的问法。错误写法至少覆盖下列各类中适用的每一类：交换两个参数；翻转一项的符号；改变归一化因子；边界键多算或少算一条；严格与非严格不等号互换；量词换序；把一条前提在 `applicable` 和 `property` 之间移动。

补丁后的定义须能独立编译。原有引理的证明脚本失效不算证据，定义换一种写法，原来的 `simp` 就可能不再适用。每个错误写法按下表裁决，依据都是一条证出的 Lean 命题。

| 结果 | 依据 | 处理 |
| --- | --- | --- |
| 被抓住 | 证出补丁后的定义使某条现有用例引理的命题为假，例如某个矩阵元不等于期望值 | 记入回执 |
| 语义不同，未被抓住 | 证出补丁后的定义与原定义在某个输入或某个链族上不同，但现有用例都区分不了 | 补一条能区分两者的用例 |
| 等价改写 | 证出补丁前后的定义双向等价 | 记入回执，不算缺陷 |
| 待定位 | 以上三种都没有证出，只有证明脚本失败 | 不计入任何一类，继续定位或转人工 |

等价改写的例子：在「存在阈值 $B$，其后所有允许尺寸都满足 $P$」中把 $B\le N$ 换成 $B<N$，两个命题等价，反方向把阈值换成 $B+1$ 即可。

## 裁决

| 证据 | 处理 |
| --- | --- |
| 自动检查全部通过，盲读与回执一致，对照各项均为 `match`，没有被确认的分歧，每个错误写法都已裁决为被抓住或等价改写，用到的 `Core/` 源文件和公共目录单元都已审过 | 自动通过 |
| `sizes` 项为 `extension` 或 `unclear`，而 `sizes` 引理已证出 | 记为 `kernel_settled`，不转人工 |
| 模型的 `mismatch`，在所指输入上两份冻结的上游重建程序给出同一个整数，内核证出登记声明取另一个值 | 退回修改（`revise`），报告保留反例，并在修正后的声明上证明覆盖该反例的用例引理 |
| 模型的 `mismatch`，内核证出登记声明在所指输入上正是规格的值 | 记为 `reading_corrected`，不退回也不转人工，报告保留审核意见和内核的结论。只有共用工具的这项内核比对能给出这个裁决 |
| 模型的 `mismatch` 没有指出输入，输入不在本边界上或不是整数，两份重建程序没有共同的整数值，或内核两个值都证不出 | 转领域审核者，报告写明未能核验的原因 |
| 判据的 `mismatch`，或「Lean 对照」审核的 `mismatch` | 退回修改 |
| 一项不是 `match` 且内核没有证出反例，对象目录用 `rebuttal` 给出了答复 | 转领域审核者，报告保留审核意见和答复。答复不能使报告自动通过，本应退回的意见也由审核者决定 |
| 模型的变异提议所指的矩阵元上，内核证不出登记声明取规格的值 | 与模型的 `mismatch` 相同：内核证出登记声明取另一个值时退回修改，否则转领域审核者 |
| 模型的变异提议由证明对应表重述了数值或矩阵元，内核证出了重述的数值 | 转领域审核者，确认这条变异就是所提的改动。报告保留审核者和作者双方的数值 |
| 模型的变异提议没有对应，或对应后内核没有证出 | `needs_proof`，补全证明对应表后再次 `run` |
| 仅重建程序的输出有分歧 | 保留输入和差异，按「找分歧」直接核验原声明，再决定修正哪一方 |
| 其余项出现 `extension` 或 `unclear`，用到尚未审过的 `Core/` 源文件或公共目录单元，盲读会话与揭题会话结论不一，等价理由有争议，错误写法待定位 | 转领域审核者，署名并写明理由 |
| 缺证据、缺签名、会话重复、材料过期 | 本次运行报错，补齐相应环节 |

发现的问题出在自然语言表述时，先按模型复核或判据复核修正文档，再重新开始本流程。

**重放时的状态。** 签名报告保存签发时的裁决，此后不改写。`run`、`replay` 和 `check` 逐项核对报告之后，按当时在案的签批给出状态，与报告的 SHA-256 打印在同一行。

| 状态 | 条件 | 返回值 |
| --- | --- | --- |
| `pass` | 报告的裁决是自动通过 | 0 |
| `human_approved` | 报告的裁决是转人工，领域审核者签批了这一份报告，目标目录里有它的 `human.json` | 0 |
| `units_approved` | 报告的裁决是转人工，没有自己的签批。它只为 `unreviewed_core` 一项转人工，该项列出的每个单元都已按报告绑定的摘要记在账本里。条件见「复用 `Core/`」 | 0 |
| `human`、`needs_proof` | 尚待领域审核者裁决，或尚待补全证明对应表 | 2 |
| `revise` | 退回修改 | 1 |

### 复用 `Core/`

报告绑定登记声明依赖的 `Core/` 源文件和所引用的公共目录单元，各有一个摘要。「已审」是关于摘要的事实：领域审核者签批一份报告时，签名中列出该报告绑定的每个文件和单元及其摘要，并存入 `catalog/lean_reviews/approved_units/<报告摘要>.json`。任何报告绑定同一摘要时，这个文件或单元都算作已审，不论那份被签批的报告后来是否过期、被替换或被退回，不论它属于哪个条目，也不论绑定它的报告签发在这次签批之前还是之后。条目自己早先获得的签批同样有效，所以只因触发章节或模型定义改变而重新签发时，没有变过的 `Core/` 和目录单元不再转人工。

账本只接受人工签名。自动通过的报告和按账本了结的报告都不产生条目，因为它们用到的每个单元已经在账本里。签批没有列出单元的 `lean-review-v4` 报告，账本以 `approved_units/<报告摘要>/` 保存报告和签批的副本，单元从报告的绑定读出。[回归测试](../test_lean_review.py)核对每份已发布的签批都在账本里。

新的系统类型、边界或目录单元，以及内容改变的 `Core/` 文件，都没有已审的摘要。报告在 `unreviewed_core` 项下列出它们并转领域审核者，由其核对单点维数、全链张量积基、边界给出的局域项位置和由此得到的局域空间。工具链、`lake-manifest.json` 和条目自己的源文件不计入。

**开链的线性区间。** 开链上局域项只放在所有格点都落在链内的位置上，格点编号不取模，末格点与首格点之间没有键。这条约定由下列单元给出，表在 [`units.py`](units.py) 的 `OPEN_CHAIN` 中。

| 单元 | 给出什么 | 哪些报告绑定它 |
| --- | --- | --- |
| `Lean4QIntegrability/Core/Lattice/Chain.lean` | `Boundary.starts` 在 `openFree` 上只保留满足 $j+m\le N$ 的起点，`Chain.productSum` 和 `Chain.translationSum` 在这些起点上求和 | 每个链模型在每种边界上的报告，因为两种边界写在同一个文件里 |
| `catalog/boundaries.md#openFree` | 公开的约定：求和范围、短链和连续区间 | 在 `openFree` 上登记的条目的报告 |
| `Lean4QIntegrability/Core/Lattice/Locality.lean` | `Chain.rangeLE` 在同样的起点上张成算符空间，判据说「支撑在 $k$ 个连续格点内」时用它 | 只有声明依赖它的判据。`ChainFamily` 所在的 `Family.lean` 导入这个文件，但模型的声明不依赖其中任何一条，模型的报告不绑定它，揭题材料也不附它的源码 |

逐条目的复核把这些单元当作已知：盲读、参照式和变异检查核对的是模型怎样使用 `Chain.productSum`，不核对 `Boundary.starts` 与目录条目是否一致。这一项只由签批这些单元的人核对。所以报告的 `unreviewed_core` 项列出的单元中有上表的单元时，这一项另有 `linear_interval` 字段，写明签批这份报告即核对了线性区间，并逐个列出涉及的单元和它给出的部分。只要其中还有单元在等待签批，`run` 和 `replay` 就在裁决之后打印这段话，`approve` 在签名之后再打印一次，都只列仍在等待的单元。单元按报告绑定的摘要进入账本之后不再打印：这项核对已随那次签批完成，不要求再做一次。没有另设签批步骤。

签批按摘要记账，一个单元获批后它的全部内容都算已审。`Chain.lean` 在周期链的报告下获批时，开链的那一支随之获批，开链的报告就只为 `catalog/boundaries.md#openFree` 等待签批，签发在前在后都一样；这个目录单元若也已获批，开链的报告不再为线性区间转人工。所以不论报告属于哪种边界，只要 `Chain.lean` 在待签批之列，`linear_interval` 字段都会出现。

`Core/` 改动后，依赖它的条目都要重新签发。签发的先后不影响结果：在一个条目获批之后签发的报告以账本为依据自动通过，在此之前签发的报告带 `unreviewed_core` 项，裁决是转人工，重放时按账本了结。复用已审的 `Core/` 不需要再次签批。

**一次签批了结所有只等同一批单元的报告。** 报告保留签发时的裁决，重放不改写它，只改变由它得出的状态。重放一份没有自己签批的转人工报告时，下列条件全部成立，状态就是 `units_approved`，返回 0。

- 报告中裁决为转人工的只有 `unreviewed_core` 一项。其余各项只能是 `kernel_settled` 或 `reading_corrected`，即不需要任何人处理的裁决，工具不认识的裁决一律不算。重述数值或具名的变异提议、带答复的审核意见、未能核验的 `mismatch`、重建输出的分歧，问的都是这一份报告，单元的签批回答不了，仍须签批这份报告本身。裁决是 `needs_proof` 或 `revise` 的报告也不在此列。
- 该项列出的每个单元都在账本里，摘要与报告绑定的相同。同一单元另一版文字的签批不算，报告没有绑定的单元也不算。`Core/` 文件或目录单元在签发之后改动的，报告照旧因绑定不符而过期，须重新签发。
- 账本的每个条目都按 `LEAN_HUMAN_PUBLIC_KEY` 验证为领域审核者的签名，与签发时读取账本的检查是同一段程序。有一个条目验签失败，或账本非空而没有配置这把公钥，重放报错，返回 1。账本为空时没有可计入的签批，报告仍是 `human`，返回 2。

这三条合起来，正是按当前账本重新签发时 `unreviewed_core` 项会消失、报告会自动通过的情形，所以没有放过重新签发时仍会转人工的内容。报告的裁决仍是签发时的转人工，目标目录里不产生 `human.json`。`replay` 在状态之后列出覆盖这些单元的签批，每行是获签批报告的摘要、审核者和它覆盖的单元。

```text
<对象>/<边界或子域>: units_approved, report SHA-256 <本报告的摘要>
  {'check': 'unreviewed_core', 'decision': 'human', 'evidence': [...]}
  Nothing else in this report awaits a person, and every unit of unreviewed_core was approved elsewhere with the digest this report binds. The approvals in approved_units/ that cover them:
    report <获签批报告的摘要>, approved by <审核者>: <单元>, <单元>
```

列出的单元只有一部分获批时，报告仍是 `human`，返回 2，「开链的线性区间」那段话只为仍在等待的单元打印。参数子域的回执按同样的规则处理。所以签批一份报告，就是为它绑定的每个单元的这一版文字签字：绑定同一摘要的报告都以此为据，签批不能只对其中一份生效。

已按账本了结的报告仍可以 `approve`，见「运行和重放试点」。没有签批的报告也可以再次 `run`：它按当前账本重新签发，不再带 `unreviewed_core` 项，已冻结的各阶段材料继续使用。一份报告被退回时，账本不变，别的条目不会因此失去依据。

## 回执

新签发的分边界 Lean 回执使用 `lean-review-v9`，它的文档摘要和对象目录都按边界计算，结果中的 `mutations` 逐条记录揭题会话所提变异的裁决，`kernel.reference` 记录参照式与登记声明之间由内核核对的陈述，`unreviewed_core` 项在待签批的单元定义开链时带有 `linear_interval` 字段。此前的格式是 `lean-review-v8`、`lean-review-v7` 和 `lean-review-v6`，参数子域的回执使用 `lean-condition-v2`，它的参照阶段多回答这一行允许的链长，结果中的 `kernel.sizes` 记录尺寸集合的核对；此前的格式是 `lean-condition-v1`。仍在使用的四份 `lean-review-v4` 回执在签名结果中另有一份影响面清单，重放时沿用签名时的清单。确认当前自然语言审核有效和重现签发当时的审核证据，是重放时分别执行的两项检查。

| 回执 | 绑定 | 效果 |
| --- | --- | --- |
| 当前自然语言回执 | 沿用模型或判据的现行规则，包括英文规格的复核章节、所依赖的目录单元和提示词 | 每次签发或重放 Lean 回执时，都先验证当前版本的自然语言审核 |
| 新版 Lean 回执 | 触发章节分别计算的摘要（模型不含各子域的行和说明）、公共目录、登记的 ID、模块和入口、入口依赖的每个本库声明、`Core/` 源文件、共用的复核工具和提示词、对象目录、工具链与 `lake-manifest.json` | 只修改免触发章节、上游回执重签或更新其人工签批，新增或修改参数子域，改动入口不依赖的声明，都可以复用已签的 Lean 回执 |
| 参数子域回执 | 子域表中这一行、参数说明和文档对该子域的说明，谓词及其依赖的每个本库声明、`Core/` 源文件和公共目录，子域的检查文件、提示词和共用工具，工具链与 `lake-manifest.json` | 只随这个子域的文字、谓词的定义或它的依赖而过期 |

签发时每个条目另存一份签名的 `*-upstream.json`，记录当时已验证的上游回执内容摘要，以及实际采用的模型重建程序、用例和输出，或判据逻辑树。Lean 报告绑定这份冻结记录。重放先校验当前上游回执，再使用签发时的证据复验同一结论。重新签名后的上游材料可以有新的会话、重建程序或行号。揭题提示词和判据情形题编号均取自固定顺序的触发章节。

Lean 回执随 PR 提交，由复核运行者签名。回执引用盲读前已签名冻结的材料摘要和对应表，保存盲读交付物、逐项对照、参照命题、分歧候选、变异补丁及各项裁决的依据。发生重建分歧时，分别记录重建输出的差异、原始 Lean 声明上的核验依据及复验结果。人工裁决另用审核者的密钥，绑定整份报告的摘要。

## CI 与历史记录

`lean-review` 检查登记覆盖、两份当前自然语言回执、签名的 Lean 材料、揭题裁决和 Lean 内核证明。新增登记需要同时添加该条目的对象目录和签名证据。缺项、签名无效、输入过期以及待裁决的报告均使检查失败。要由 GitHub 强制执行，在默认分支保护规则中将 `lean-review` 设为必过检查。PR 的改动不涉及任何报告时这个任务被跳过，GitHub 把跳过的必过检查算作通过。

### CI 重放哪些报告

重放不调用模型，结果只取决于它读取的文件。一份报告读取的文件相对于一个全部通过的提交没有变化时，重放的结果也不变。[`replay_changed_reviews.py`](../replay_changed_reviews.py) 据此从 PR 的基线量出改动，只重放改动涉及的报告。基线是目标分支的提交，那里的每份报告都已重放过。推送到默认分支时用 `--since` 从该分支上 `lean-review` 作业通过的最新提交量起，由 [`last_verified.py`](../last_verified.py) 从 GitHub 的运行记录中查出；不从推送前的那个提交量起，因为那里没有通过的报告之后就不会再被重放。`--since` 只改变量出改动的起点，判据声明仍与 `--base`（推送前的提交）比较，因为判据的对照记录是针对它签发的。查不到这样的提交时用 `--all`，即 `review_lean.py check`。每晚的定时运行和手动启动的运行也用 `--all`。

| 改动的文件 | 重放的报告 |
| --- | --- |
| `lean-toolchain`、`lake-manifest.json`、`lakefile.toml`，复核工具，`catalog/` 下的公共目录及其签批，`.github/workflows/` | 全部 |
| 条目的 TOML，它的上游回执，对象目录里各边界共用的文件 | 该条目的全部报告 |
| 条目的英文自然语言表述 | 读到改动部分的报告，见表后的说明 |
| 对象目录的 `boundaries/<边界>/` 或 `conditions/<子域>.lean`，`catalog/lean_reviews/<对象>/` 下某种边界或某个子域的目录 | 这一份报告 |
| `Lean4QIntegrability/` 下的 Lean 模块 | 登记模块导入了它的条目的全部报告 |
| 文献库 `references.bib` | 表述中引用了有变化的文献条目的条目 |
| `approved_units/` 中新增的签批 | 它所签批的那份报告。修改或删除签批时重放全部 |
| 文档、条目的中文表述和双语配对记录、`verifier/`、`tasks/registry/`、单元测试、没有 Lean 登记的条目 | 不重放 |

重放从两处读条目的英文表述：它先核对上游回执，回执绑定模型复核或判据复核所读各节的摘要；它自己绑定 Lean 复核所读的各节，按这份报告的边界或子域取其中的文字。脚本在基线和当前提交上分别算出这两样，都相同的报告不重放。所以只改两种复核都不读的小节时不重放，例如「Standard forms」「Known symmetries and conserved quantities」和「Equivalences and related models」。改「Lean correspondence」时，重放读到改动文字的边界和子域。改上游复核所读的任何一节时，该条目的报告全部重放，因为每份报告都要核对那份回执，这包括「Sources and rationale」和测试用例表之前增减的行。无法比较时同样全部重放：表述是新增或删除的，上游回执绑定的不是这些摘要，或者这些文字无法按当前工具拆分。按存档表用旧提交的工具重放的报告读什么无从得知，表述一有改动就重放它。

表中没有列出的路径按最保守的情况处理，重放全部报告。量不出改动时也是如此，例如登记覆盖检查不通过。复核工具的定义与「提交演练」相同。`verifier/` 和任务登记只影响重放时打印的受影响任务与证明，这两份清单不在签名结果中。未重放的报告的会话仍计入会话独立性检查，所以新报告不能与任何已有报告共用会话。

`scope` 任务先运行 `--plan`，逐份列出重放与否及原因。改动不涉及任何报告，也没有改动复核工具和单元测试时，`lean-review` 整个跳过，不安装 Lean。`lean`、`core` 和 `knowledge` 在改动不涉及 Lean 源码、`catalog/`、`tasks/`、`verifier/`、工具链和工作流时同样跳过。`scope` 任务自身失败时这四个任务照常运行。在本地可以用同一条命令查看一个分支会重放什么。

```sh
python3 tasks/replay_changed_reviews.py --base origin/main --plan
python3 tasks/replay_changed_reviews.py --base origin/main
```

这个脚本不属于签名报告绑定的复核工具，修改它不使已签发的报告过期。它选出报告后调用的仍是 `review_lean.py` 中重放单份报告的函数。

### 提交演练

`python3 tasks/rehearse_submission.py` 把 XXZ 链周期边界的提交从头走一遍，检查当前的复核工具仍能签发回执。重放只说明已有回执仍然有效，签发的路径平时只在新模型提交时才用到，演练让它在每次修改工具时都被执行。仓库中没有这个模型的回执时，没有可重放的审核会话，演练报错退出并列出缺少的回执，所以它不会未经执行就通过。这时把脚本中的 `TARGET`、`BOUNDARY` 和 `SUBDOMAIN` 改到仓库持有回执的一个模型和它的一个参数子域上。

演练在临时副本中进行，不改动仓库。它撤下该模型的模型回执和全部 Lean 回执，生成两把临时密钥分别充当复核运行者和人工审核者，然后依次执行真实提交所用的命令。任何一步与预期不符，演练在该步报错退出。

| 步骤 | 命令 | 预期 |
| --- | --- | --- |
| 撤下回执后重放 | `review_lean.py replay` | 失败，缺模型回执 |
| 模型复核 | `review_models.py freeze` 两次，`run` 一次 | 通过，新回执通过该模型的校验 |
| 签发前重放 | `review_lean.py replay` | 失败，没有报告 |
| Lean 复核 | `review_lean.py run` | 转人工，裁决只有 `unreviewed_core` 一项，报告各项结果齐全 |
| 不经审核者重放 | `review_lean.py replay` | 重现同一份报告，仍待人工 |
| 用运行者密钥签批 | `review_lean.py approve` | 拒绝，不留下签批文件 |
| 用审核者密钥签批后重放 | `review_lean.py approve`，`replay` | `human_approved` |
| 签发一个参数子域，检查文件尚未写 | `review_lean.py run --condition` | 返回 3，参照式已冻结 |
| 写入检查文件后签发并重放 | `review_lean.py run --condition`，`replay --condition` | 自动通过，不转人工 |
| 重放边界报告 | `review_lean.py replay` | 仍是同一份报告，`human_approved` |

审核会话是唯一不重新执行的部分。两份盲重建程序、审计结论和 Lean 复核各阶段的回答，取自仓库中这一模型的现行回执，回执重签后演练随之使用新的回答。提示词及其摘要、签名、Docker 中的重建运行和 Lean 内核检查都实际执行。现行提示词要求而录制回答中没有的字段，在脚本的 `SUPPLEMENTS` 中补上，目前没有。子域 `xx` 的参照和揭题回答同样取自它的现行回执，检查文件取自该模型的对象目录。演练先删去检查文件，参照冻结后再把它写回。

演练只覆盖一个周期边界的模型和它的一个参数子域，本地约需七分钟。判据的签发、第二个模型因复用已审的 `Core/` 而自动通过、审核者答错时的处理，都不在其中。后两项由[回归测试](../test_lean_review_scope.py)用伪造的会话覆盖。CI 的 `lean-review` 任务以 `--base` 运行演练，只在复核工具相对 PR 基线有改动时执行。复核工具指 `tasks/` 下不属于任何一个对象目录的文件，族目录里的文件也算在内。单元测试 `test_*.py`、各目录的 `README` 及其配对记录、任务登记目录 `tasks/registry/` 不是工具，因为复核命令不运行也不读取它们。提交一个条目只添加它自己的对象目录，登记一个任务只在 `tasks/registry/` 加一行，都不改动工具，所以不运行演练。`--keep` 保留临时副本，`--verbose` 显示每条命令的输出。

判据源码与 `lean:<声明>` 的对照现在由独立的 [Lean 对照审核](crosswalk.py) 完成。材料包括英文判据、登记模块、声明源码和依赖定义。相对于 PR 基线更换声明或修改模块源码时，还须审核 `prior-lean:<旧声明>`。判据自然语言审核保留数学条件、来源、测试和预期结果登记。[判据自然语言复核](../criterion_review/README.md)

英文复核保留以下三项对照。它们的检查文件在各自的对象目录里，随条目一起提交。

| 对照 | 预期 |
| --- | --- |
| 混合场 Ising 的原版和变异版共用盲读前冻结的参数对应表。固定周期边界、$N=1$、$(J,g,h)=(-2,3,5)$，核验 $\langle1\rvert H_1\lvert0\rangle$ | 原版仅匿名改名，盲读结果应为 $-3$。变异版只交换 Hamiltonian 公式中 $g,h$ 的两处字段引用，同一输入应得 $-5$。分别在两版原名声明上核验这两个值。规格给出该矩阵元为 $-g$，所以变异版在此输入上违反规格 |
| 把 `NoLocalCharges` 中允许依赖范围 $k$ 的阈值，改成所有 $k$ 共用一个阈值 | 被判据的结构比较或参照命题标出 |
| 把最终阈值的 $\le$ 改成 $<$ | 接受双向等价证明，不报缺陷 |

共用阈值的写法在适用范围内不可满足，由 `noUniformThreshold` 证出。`separatesUniformThreshold` 用 `full` 在 $(J,g,h)=(1,1,1)$ 处给出满足登记条件的周期链族，并证明该族不满足共用阈值的写法。

## 待定事项

实现时需要定下这些事项。

1. **用例引理的接入。** 生成的命题放在哪个目录，是登记为[验收目标](../../verifier/targets/)中带 `statement` 的条目，还是另写比对工具。全矩阵是逐元生成还是按列打包。
2. **受约束模型。** PXP 和受限 XXZ 的物理空间是全空间的子空间，对应的 `System` 类型和基矢编码要在第一个这类模型形式化时定下，并经人工批准。
3. **卫生规则清单。** 定义文件中允许和禁止的命令的完整列表，以及例外的记录方式。
4. **参照命题的证明责任。** 等价证明由提交者写还是由审核方写，以及证明难度过高时的处理期限。
