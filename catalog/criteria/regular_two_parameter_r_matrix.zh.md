# 双参数正则 R 矩阵

[English](regular_two_parameter_r_matrix.md) | 中文

稳定 ID 为 `RegularTwoParameterRMatrix`，标签为可积。一个正则 Yang–Baxter 解为周期链族生成共同的键密度。

## 判别条件

给定链族 $H=(H_N)_{N\in S}$（`chainFamily`），记 $V=\mathbb C^d$，$E=\operatorname{End}(V^{\otimes2})$。置换满足 $P(x\otimes y)=y\otimes x$。算符 $A_{jk}$ 将 $A\in E$ 按顺序作用于第 $j,k$ 个因子，对其余因子作用为恒等。用周期密度和（`densitySum`）定义

$$
\mathcal D(H)=\left\{a\in E:a^\dagger=a,\quad
\forall N\in S,\ N\ge2\Rightarrow
\sum_{j=0}^{N-1}a_{j,(j+1)\bmod N}=H_N\right\}.
$$

记 $I$ 为 $V$ 上的恒等算符，$\operatorname{Tr}_j$ 为对第 $j$ 个因子的偏迹。严格两格点投影为

$$
a^{(2)}=a-\frac{\operatorname{Tr}_2 a}{d}\otimes I
-I\otimes\frac{\operatorname{Tr}_1 a}{d}
+\frac{\operatorname{Tr}a}{d^2} I\otimes I.
$$

记 $D_\rho=\{z\in\mathbb C:|z|<\rho\}$，$\mathcal O$ 表示每个矩阵元联合全纯。令 $h(t)=-iP\,\partial_1 R(t,t)$，即固定第二变量，对 $u\mapsto R(u,t)$ 在 $u=t$ 处求导。要求

$$
\exists\rho\in\mathbb R,\ \rho>0,\quad
\exists R\in\mathcal O(D_\rho\times D_\rho,E),\qquad
(1)\land(2)\land(3)\land(4).
$$

1. $\forall z\in D_\rho,\ R(z,z)=P$.
2. $\forall u,v,w\in D_\rho,\ R_{12}(u,v)R_{13}(u,w)R_{23}(v,w)=R_{23}(v,w)R_{13}(u,w)R_{12}(u,v)$.
3. $\forall t\in(-\rho,\rho)\subset\mathbb R,\ h(t)^\dagger=h(t)$.
4. $h(0)\in\mathcal D(H)\ \land\ h(0)^{(2)}\ne0$.

同一个解须在整个双圆盘上成立，包括谱参数重合的情形。密度须在整条实对角线上自伴。第 (4) 项在零点检验链族匹配与非退化性，对其他参数值不附加要求。

## 适用范围

| 设定 | 取值 |
| --- | --- |
| 输入 | `chainFamily` |
| 单点自由度 | 任意 |
| 边界 | `periodic` |
| 物理约束 | 无 |
| 相互作用范围 | 至多 2 个连续格点 |

1. 单点维数为固定整数 $d\ge2$，每个允许链长的物理空间均为完整的 $V^{\otimes N}$。
2. 允许的正链长集合 $S$ 无上界。
3. $\mathcal D(H)\ne\varnothing$。同一密度适用于所有允许的 $N\ge2$，在 $N=2$ 时计入两个有向键。允许常数项和单点项。
4. 若 $1\in S$，要求 $H_1^\dagger=H_1$。链长为一时不要求密度和等式。

## 测试用例

| 情形 | 预期 |
| --- | --- |
| $S=\{2,3,\ldots\}$，$P\in\mathcal D(H)$，$R=P+i(u-v)I^{\otimes2}$ | 见证有效。对该有理型解求偏导得 $h(t)=P$，且 $P^{(2)}=P-I^{\otimes2}/d\ne0$。 |
| 同一链族，$R=P+(i(u-v)+u^2-v^2)I^{\otimes2}$ | 该见证违反第 (3) 项。重参数化保持第 (2) 项，但 $h(t)=(1-2it)P$ 在每个非零实数 $t$ 处都不自伴。第一行的见证仍然有效。 |
| 给第一行链族补上链长一。 | 任意自伴的 $H_1$ 保持结论。取 $H_1=iI$ 则超出适用范围。 |
| 每个正链长均有 $H_N=0$，$R=P$ | 在适用范围内。因 $h(0)=0$，该见证仅违反第 (4) 项。 |

## 来源与依据

Marius de Leeuw、Chiara Paletta、Anton Pribytok、Ana L. Retore 和 Paul Ryan 在 `deLeeuw2020` 式 (1)–(3) 给出双参数方程、正则性和对数导数。可积标签依据 Jon Links、Huan-Qiang Zhou、Ross H. McKenzie 和 Mark D. Gould 在 `Links2001` 式 (3)–(7) 中构造的对易转移矩阵。

这里将第一篇文献式 (3) 的密度乘以 $-i$。普通张量积、共同双圆盘、实对角线自伴性、全链族匹配及严格投影检验均为本目录的具体约定。

## Lean 对照

[定义](../../Lean4QIntegrability/Criteria/RegularTwoParameterRMatrix/Basic.lean) · [登记](regular_two_parameter_r_matrix.toml)

| 自然语言表述 | Lean 声明 |
| --- | --- |
| 适用范围 | `Applicable` 在 `ReshetikhinCondition.Applicable` 上增加链长一的检查。 |
| 存在性与第 (1) 项 | `Satisfies` 选取正半径和 `Checked` 函数 $C=PR$。固定行置换保持联合解析性（`AnalyticOnNhd`），正则性变为 $C(z,z)=1$。双圆盘外取值任意。 |
| 第 (2) 项 | `Braid` 使用 `rightBond` 和 `leftBond`。代入 $R=PC$ 并将置换移至左端，两边消去相同的反序置换 $P_{13}$，得到下式。 |
| 第 (3)、(4) 项 | `density` 用复导数 `deriv` 对 $C$ 的第一变量求导。整个实区间上要求 `Matrix.IsHermitian`。零点用 `ReshetikhinCondition.IsBondDensity` 和 `GeneralizedReshetikhinCondition.strictPart` 检验。 |

$$
C_{23}(u,v)C_{12}(u,w)C_{23}(v,w)=C_{12}(v,w)C_{23}(u,w)C_{12}(u,v).
$$
