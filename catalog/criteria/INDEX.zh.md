# 判据一览

[English](INDEX.md) | 中文

每次合并后，CI 运行 `python3 tasks/status.py --write`，根据本目录的判据文档生成本页，请勿手工修改。它只供浏览，各条目摘自所链接的判据文档，数学内容以原文档为准。添加判据见[提交判据的自然语言表述](README.zh.md)，进度见[当前状态](../../STATUS.zh.md)。

判据按标签分组。标签记录文献惯例把满足判据的模型称为可积还是不可积。标注「待写成严谨表述」的判据，其判别条件和设定尚未定稿。

## 标为可积

### [广义 Reshetikhin 条件](generalized_reshetikhin_condition.zh.md)

`GeneralizedReshetikhinCondition` · Lean 声明：`periodic` [`GeneralizedReshetikhinCondition.criterion`](../../Lean4QIntegrability/Criteria/GeneralizedReshetikhinCondition/Basic.lean)

若同一个两格点修正能使相邻相互作用项的对易子之和在每个充分长的允许环上成为确切范围为三的守恒量，则该均匀周期最近邻链族满足此判据。

$$
h^{(2)}=h-\frac{\operatorname{Tr}_2 h}{d}\otimes I
          -I\otimes\frac{\operatorname{Tr}_1 h}{d}
          +\frac{\operatorname{Tr}h}{d^2}I\otimes I .
$$

| 输入 | 单点自由度 | 边界 | 物理约束 | 相互作用范围 |
| --- | --- | --- | --- | --- |
| `chainFamily` | 任意 | `periodic` | 无 | 至多 2 个连续格点 |

### [对易局域守恒量层级](local_conserved_quantity_hierarchy.zh.md)

`LocalConservedQuantityHierarchy` · Lean 声明：`periodic` [`LocalConservedQuantityHierarchy.periodic`](../../Lean4QIntegrability/Criteria/LocalConservedQuantityHierarchy/Basic.lean)；`openFree` [`LocalConservedQuantityHierarchy.openFree`](../../Lean4QIntegrability/Criteria/LocalConservedQuantityHierarchy/Basic.lean)

若有限程链族在充分长的链上具有一列彼此对易、确切范围严格递增的局域守恒量，则满足此判据。

$$
   r<k(1),\qquad
   \forall a\in\mathbb N_{\ge1},\quad k(a)<k(a+1) \land 2k(a)\le B(a).
   
$$

| 输入 | 单点自由度 | 边界 | 物理约束 | 相互作用范围 |
| --- | --- | --- | --- | --- |
| `chainFamily` | 任意 | 任意 | 无 | 任意 |

### [参数化 Reshetikhin 条件](parametrized_reshetikhin_condition.zh.md)

`ParametrizedReshetikhinCondition` · Lean 声明：`periodic` [`ParametrizedReshetikhinCondition.criterion`](../../Lean4QIntegrability/Criteria/ParametrizedReshetikhinCondition/Basic.lean)

若周期链族的某个键密度能延拓为一条光滑曲线，在整个实参数区间上满足局域对易子恒等式，则该链族满足此判据。

$$
\mathcal D(H)=\{a\in\operatorname{Herm}(V^{\otimes2}) :
\forall N\in S,\ N\ge2\ \Longrightarrow\ Q_N[a]=H_N\}.
$$

| 输入 | 单点自由度 | 边界 | 物理约束 | 相互作用范围 |
| --- | --- | --- | --- | --- |
| `chainFamily` | 任意 | `periodic` | 无 | 至多 2 个连续格点 |

### [双参数正则 R 矩阵](regular_two_parameter_r_matrix.zh.md)

`RegularTwoParameterRMatrix` · Lean 声明：`periodic` [`RegularTwoParameterRMatrix.criterion`](../../Lean4QIntegrability/Criteria/RegularTwoParameterRMatrix/Basic.lean)

一个正则 Yang–Baxter 解为周期链族生成共同的键密度。

$$
\mathcal D(H)=\left\{a\in E:a^\dagger=a,\quad
\forall N\in S,\ N\ge2\Rightarrow
\sum_{j=0}^{N-1}a_{j,(j+1)\bmod N}=H_N\right\}.
$$

| 输入 | 单点自由度 | 边界 | 物理约束 | 相互作用范围 |
| --- | --- | --- | --- | --- |
| `chainFamily` | 任意 | `periodic` | 无 | 至多 2 个连续格点 |

### [Reshetikhin 条件](reshetikhin_condition.zh.md)

`ReshetikhinCondition` · Lean 声明：`periodic` [`ReshetikhinCondition.criterion`](../../Lean4QIntegrability/Criteria/ReshetikhinCondition/Basic.lean)

若均匀周期最近邻链存在一种键密度，使它在三个格点上的双重对易子等于同一两格点算符的两个平移之差，则该链满足此判据。

$$
\mathcal D(H)=
\left\{ h\in\operatorname{End}(V^{\otimes2})\ \middle|\
h^\dagger=h\ \land\
\bigl(\forall N\in S\cap\{2,3,\ldots\},\ Q_N[h]=H_N\bigr)
\right\}.
$$

| 输入 | 单点自由度 | 边界 | 物理约束 | 相互作用范围 |
| --- | --- | --- | --- | --- |
| `chainFamily` | 任意 | `periodic` | 无 | 至多 2 个连续格点 |

### [确切范围为三的局域守恒量](three_local_conserved_quantity.zh.md)

`ThreeLocalConservedQuantity` · Lean 声明：`periodic` [`ThreeLocalConservedQuantity.criterion`](../../Lean4QIntegrability/Criteria/ThreeLocalConservedQuantity/Basic.lean)

若均匀周期最近邻链族在每个充分大的允许链长上都有一个确切范围为三的自伴守恒量，则满足本判据。

$$
\exists B\in\mathbb N,\ B\ge 6,\quad
\forall N\in S,\ N\ge B\ \Longrightarrow\
\exists Q\in\mathcal L_{N,3}\setminus\mathcal L_{N,2},\quad
Q^\dagger=Q\ \land\ [H_N,Q]=0 .
$$

| 输入 | 单点自由度 | 边界 | 物理约束 | 相互作用范围 |
| --- | --- | --- | --- | --- |
| `chainFamily` | 任意 | `periodic` | 无 | 至多 2 个连续格点 |

## 标为不可积

### [Hokkyo 不可积性判据](hokkyo_nonintegrability.zh.md)

`HokkyoNonintegrability` · Lean 声明：`periodic` [`HokkyoNonintegrability.criterion`](../../Lean4QIntegrability/Criteria/HokkyoNonintegrability/Basic.lean)

对于键相互作用满足单射性及二阶局域唯一性的周期最近邻链，本判据检验在每个充分长的环上，确切范围为三的每个算符与 Hamiltonian 的对易子是否都具有大于二的范围。

$$
\exists B\in\mathbb N,\quad B\ge6\quad\land\quad
\forall N\in S,\quad N\ge B\ \Longrightarrow\
\bigl(\forall Q\in\mathcal L_{N,3},\quad
[H_N,Q]\in\mathcal L_{N,2}\ \Longrightarrow\ Q\in\mathcal L_{N,2}\bigr).
$$

| 输入 | 单点自由度 | 边界 | 物理约束 | 相互作用范围 |
| --- | --- | --- | --- | --- |
| `chainFamily` | 任意 | `periodic` | 无 | 至多 2 个连续格点 |

### [无超出相互作用范围的局域守恒量](no_higher_local_charges.zh.md)

`NoHigherLocalCharges` · Lean 声明：`periodic` [`NoHigherLocalCharges.periodic`](../../Lean4QIntegrability/Criteria/NoHigherLocalCharges/Basic.lean)；`openFree` [`NoHigherLocalCharges.openFree`](../../Lean4QIntegrability/Criteria/NoHigherLocalCharges/Basic.lean)

对于有限程链族，如果固定任意局域范围后，在所有足够长的链上，该范围内的每个守恒量都可以写成若干项之和，且每一项都落在 Hamiltonian 的相互作用范围内，则称该链族满足本判据。

$$
\forall\, k\in\mathbb N,\ k>r,\quad
\exists\, B\in\mathbb N,\quad
\forall\, N\in\Lambda,\ N\ge B,\quad
\forall\, Q\in\mathcal L_{N,k},\qquad
[H_N,Q]=0\ \Longrightarrow\ Q\in\mathcal L_{N,r}.
$$

| 输入 | 单点自由度 | 边界 | 物理约束 | 相互作用范围 |
| --- | --- | --- | --- | --- |
| `chainFamily` | 任意 | 任意 | 无 | 任意 |
