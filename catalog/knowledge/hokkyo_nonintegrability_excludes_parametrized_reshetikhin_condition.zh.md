# Hokkyo 不可积性判据与参数化 Reshetikhin 条件互斥

[English](hokkyo_nonintegrability_excludes_parametrized_reshetikhin_condition.md) | 中文

稳定 ID 为 `HokkyoNonintegrabilityExcludesParametrizedReshetikhinCondition`。这是一条判据关系：在周期链上，[Hokkyo 不可积性判据](../criteria/hokkyo_nonintegrability.zh.md)（`HokkyoNonintegrability`）与[参数化 Reshetikhin 条件](../criteria/parametrized_reshetikhin_condition.zh.md)（`ParametrizedReshetikhinCondition`）彼此互斥（`excludes`）。

## 适用范围

考虑周期链族 $H=(H_N)_{N\in S}$（`periodic`），单点空间为 $V=\mathbb C^d$。`ParametrizedReshetikhinCondition` 的适用范围要求 $d\ge2$、允许的正链长集合 $S$ 无上界，以及存在一个自伴键密度在每个允许的 $N\ge2$ 上生成 $H_N$。`HokkyoNonintegrability` 的适用范围包含这些要求。它另外要求每个 $H_N$ 自伴且平移不变，某个生成密度 $g$ 的严格两格点投影 $g^{(2)}$ 在键的两端都满足单射性，并要求二阶局域唯一性。因此两条判据的共同适用范围就是 `HokkyoNonintegrability` 的适用范围。

## 额外前提

无额外前提。证明从共同适用范围中用到 $d\ge2$、$S$ 的无界性，以及一个严格分量满足单射性的生成密度。它不用二阶局域唯一性，也不用 $H_N$ 的自伴性和平移不变性。从参数化 Reshetikhin 条件中只用到 $h(0)$ 生成该链族和 $t=0$ 处的局域恒等式。它不用曲线的光滑性和自伴性，也不用其他参数处的恒等式。

## 结论

对每条周期链族 $H$：若 $H$ 同时处于两条判据的适用范围内且满足 `HokkyoNonintegrability`，则 $H$ 不满足 `ParametrizedReshetikhinCondition`。由互斥的对称性，等价地，若 $H$ 处于 `HokkyoNonintegrability` 的适用范围内且满足 `ParametrizedReshetikhinCondition`，则 $H$ 不满足 `HokkyoNonintegrability`。

## 证明

记 $\mathcal L_{N,k}$ 为由恒等算符和支撑落在至多 $k$ 个连续格点的环上区间内的算符张成的空间。对两格点算符 $A$ 和 $N$ 个格点的环，记 $A_j$ 为放在有向键 $(j,j+1)$ 上的 $A$，指标按模 $N$ 计。对单格点算符 $X$，记 $X_j$ 为放在格点 $j$ 上的 $X$。设 $H$ 同时处于两条判据的适用范围内并同时满足两者的判别条件。

`HokkyoNonintegrability` 的适用范围给出密度 $g\in\mathcal D(H)$，其严格分量 $u=g^{(2)}$ 满足单射性，它的判别条件给出阈值 $B\ge6$。参数化 Reshetikhin 条件给出零点附近区间上的曲线 $h$。记 $a=h(0)\in\mathcal D(H)$、$\dot a=\dot h(0)$，并取两格点算符 $K$ 满足

$$
[a_{12}+a_{23},[a_{12},a_{23}]]
+i\bigl([a_{12},\dot a_{12}]+[a_{12},\dot a_{23}]+[a_{23},\dot a_{12}]\bigr)
=K_{23}-K_{12}.
$$

**第 1 步：两个密度的严格分量相同。** 取允许链长 $N\ge3$。$a$ 和 $g$ 都生成 $H_N$，所以 $c=a-g$ 满足 $\sum_j c_j=0$。固定 $V$ 的一个基向量 $e$，在其余 $N-2$ 个格点上取 $e\otimes\cdots\otimes e$ 之间的矩阵元，把环上的每个算符压缩到键 $(0,1)$ 上。压缩是线性的，并保持 $c_0$ 不变。因为 $N\ge3$，其他有向键都不同时包含格点 $0$ 和 $1$，所以其余每个 $c_j$ 的压缩至多作用在这两个格点之一上，属于 $\mathcal L_{2,1}$。于是压缩 $\sum_j c_j=0$ 得到 $c\in\mathcal L_{2,1}$。严格投影把 $\mathcal L_{2,1}$ 映为零，所以 $a^{(2)}=g^{(2)}=u$。因为 $a-a^{(2)}\in\mathcal L_{2,1}$，存在单格点算符 $X$ 和 $Y$ 使得

$$
a=u+X\otimes I_V+I_V\otimes Y .
$$

**第 2 步：一个范围至多为三的守恒算符。** 因为 $S$ 无界，取允许链长 $N\ge B$，于是 $N\ge6$。定义

$$
C=\sum_{j}[a_j,a_{j+1}],\qquad
Q=C+i\sum_{j}\dot a_j\in\mathcal L_{N,3}.
$$

用判据文档的记号，$Q=i\sum_j q_j$，其中 $q_j=-i[a_j,a_{j+1}]+\dot a_j$。没有公共格点的键彼此对易。在 $[H_N,C]=\sum_{l,j}[a_l,[a_j,a_{j+1}]]$ 中，$l=j-1$ 和 $l=j+2$ 的项在重排指标后相消，因为 Jacobi 恒等式和 $[a_j,a_{j+2}]=0$ 给出 $[a_j,[a_{j+1},a_{j+2}]]=-[a_{j+2},[a_j,a_{j+1}]]$。剩下 $l\in\{j,j+1\}$ 的项。同样，$[a_l,\dot a_j]$ 只在 $l\in\{j-1,j,j+1\}$ 时可能非零。因此

$$
[H_N,Q]=\sum_j\Bigl([a_j+a_{j+1},[a_j,a_{j+1}]]
+i\bigl([a_j,\dot a_j]+[a_j,\dot a_{j+1}]+[a_{j+1},\dot a_j]\bigr)\Bigr)
=\sum_j\bigl(K_{j+1}-K_j\bigr)=0 .
$$

**第 3 步：三格点检验降低范围。** 现在 $Q\in\mathcal L_{N,3}$ 且 $[H_N,Q]=0\in\mathcal L_{N,2}$，所以 `HokkyoNonintegrability` 的判别条件在这个 $N$ 上给出 $Q\in\mathcal L_{N,2}$。修正项 $i\sum_j\dot a_j$ 属于 $\mathcal L_{N,2}$，故 $C\in\mathcal L_{N,2}$。

**第 4 步：单射性使范围保持为三。** 由第 1 步，$[a_j,a_{j+1}]=[u_j,u_{j+1}]+R_j$，其中

$$
R_j=[u_j,X_{j+1}]+[Y_{j+1},u_{j+1}]+[Y_{j+1},X_{j+1}]
$$

是相邻两个格点上的算符之和。于是 $T=\sum_j[u_j,u_{j+1}]\in\mathcal L_{N,2}$。取 $\operatorname{End}(V)$ 的一组基，由 $I_V$ 和无迹算符 $e_\alpha$ 组成。各格点上基元的乘积构成环上算符的一组基。若一个乘积的非恒等字母都落在 $\{j,j+1,j+2\}$ 内，且在 $j$ 和 $j+2$ 处的字母无迹，就称它在 $j$ 处被标记。设 $N\ge6$。格点 $j$ 和 $j+2$ 确定 $j$，所以一个乘积至多在一个 $j$ 处被标记。相邻的两个格点不会同时包含 $j$ 和 $j+2$，所以 $\mathcal L_{N,2}$ 由未被标记的乘积张成，$\mathcal L_{N,2}$ 中的每个算符在每个被标记的乘积上系数为零。因为 $u$ 属于 $\operatorname{End}_0(V)\otimes\operatorname{End}_0(V)$，可写 $u=\sum_\alpha e_\alpha\otimes w_\alpha$，其中 $w_\alpha$ 无迹。于是

$$
[u_{12},u_{23}]=\sum_\alpha e_\alpha\otimes[w_\alpha\otimes I_V,u],
$$

并且每一项的最后一个字母无迹，因为 $u$ 的第二个因子无迹。所以 $[u_j,u_{j+1}]$ 是在 $j$ 处被标记的乘积的组合。在不同的 $j$ 处被标记的乘积是不同的基元，所以 $T\in\mathcal L_{N,2}$ 迫使对每个 $j$ 都有 $[u_j,u_{j+1}]=0$，又因为把三格点算符放到环上是单射，故 $[u_{12},u_{23}]=0$。由 $e_\alpha$ 的线性无关性，对每个 $\alpha$ 有 $[w_\alpha\otimes I_V,u]=0$，再由键的第一个格点处的单射性得 $w_\alpha=0$。因此 $u=0$。但 $d\ge2$ 时存在非零的无迹单格点算符，它与 $u=0$ 对易，与单射性矛盾。这一矛盾证明了互斥。

**Lean 对照。** 证明是 [`Periodic.lean`](../../Lean4QIntegrability/Results/Relations/HokkyoNonintegrabilityExcludesParametrizedReshetikhinCondition/Periodic.lean) 中的 `periodic`。第 1 步是 `strict_of_density`，它把 `periodic_bond_sum_not_range_one` 用于两个密度之差。第 2 步是 `lie_charge`，它把计算 $[H_N,C]$ 的 `lie_translationSum_lie_bonds` 与处理修正项的 `lie_bondSum` 合在一起。第 3 步使用 `HokkyoNonintegrability.Satisfies`。第 4 步是 `top_one_nonzero`：`Highest.assemble_lower` 从被标记的系数读出是否属于 $\mathcal L_{N,2}$，`density_not_range_one` 和 `periodic_bond_sum_not_range_one` 说明键求和的标记系数非零，`top_iterated` 和 `physical_left_injective` 把它们传到 $C$ 的标记系数。引理 `lie_translationSum_lie_bonds` 来自 [`BoostCharge.lean`](../../Lean4QIntegrability/Results/XXZ/NoHigherLocalCharges/ZeroField/BoostCharge.lean)。其余复用的引理来自关系 [Hokkyo 不可积性判据蕴含无超出相互作用范围的局域守恒量](hokkyo_nonintegrability_implies_no_higher_local_charges.zh.md)的证明。

## 来源与依据

依据类型：本库的证明。完整推导见「证明」一节，由 [Hokkyo 不可积性判据](../criteria/hokkyo_nonintegrability.zh.md)与[参数化 Reshetikhin 条件](../criteria/parametrized_reshetikhin_condition.zh.md)的定义得出。

在 `Hokkyo2025` 和 `Hokkyo2026` 中没有找到这条互斥关系的陈述。检索只覆盖这两篇文献，并且没有通读全文。找到的最接近的陈述是 `Hokkyo2025` 第 II.2 节定理 2 之后的一段评注：它把该文式 (10) 的作用与 boost 算符相比较，并指出仍可证明不存在由这类 boost 生成的守恒量。证明的两个成分都见于所引文献。第 2 步的算符 $Q$ 是密度 $q_j$ 沿环的求和，判据文档由 `Links2001` 式 (10)–(12) 和 `Hokkyo2026` 第 VI.2 节的参数化 boost 构造导出这个密度。`Hokkyo2026` 第 II 节在式 (3) 之后指出，当该文的单射性条件成立时，boost 生成的守恒量的最高阶部分非零。
