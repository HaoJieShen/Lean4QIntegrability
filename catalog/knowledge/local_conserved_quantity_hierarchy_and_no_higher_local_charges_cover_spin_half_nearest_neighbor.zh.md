# 对易局域守恒量层级与无超出相互作用范围的局域守恒量覆盖均匀最近邻自旋 1/2 链

[English](local_conserved_quantity_hierarchy_and_no_higher_local_charges_cover_spin_half_nearest_neighbor.md) | 中文

稳定 ID 为 `LocalConservedQuantityHierarchyAndNoHigherLocalChargesCoverSpinHalfNearestNeighbor`。这是一条判据关系：[对易局域守恒量层级](../criteria/local_conserved_quantity_hierarchy.zh.md)（`LocalConservedQuantityHierarchy`）与[无超出相互作用范围的局域守恒量](../criteria/no_higher_local_charges.zh.md)（`NoHigherLocalCharges`）在周期边界上覆盖（`covers`）[均匀最近邻自旋 1/2 链](../models/spin_half_nearest_neighbor.zh.md)（`SpinHalfNearestNeighbor`）的完整参数空间。

## 适用范围

模型为 `SpinHalfNearestNeighbor`，子域为 `all`，边界为 `periodic`。命题所谈的是模型对实交换矩阵 $J\in\mathbb R^{3\times3}$ 和实均匀磁场 $\mathbf b\in\mathbb R^3$ 给出的链族 $H(J,\mathbf b)=(H_N)_{N\ge2}$，Hamiltonian 取模型表述中的周期形式。

命题不涉及边界 `openFree`，也不涉及这个模型之外的链，例如复系数、随格点变化的耦合，或超出最近邻的相互作用。

## 前提

无额外前提。

## 结论

子域 `all` 非空。对每组 $(J,\mathbf b)\in\mathbb R^{3\times3}\times\mathbb R^3$，周期链族 $H(J,\mathbf b)$ 至少在 `LocalConservedQuantityHierarchy` 与 `NoHigherLocalCharges` 之一的适用范围内，并满足这条判据的判别条件。

## 证明

模型表述中有十七个子域下面不再有子域：划分 `symmetricExchange` 的十一个，以及 `nonsymmetricExchange` 下缩进的六个。下面称它们为叶子。证明分两步：每组参数都落在某个叶子里，每个叶子上两条判据之一适用并成立。

**第一步：每组 $(J,\mathbf b)$ 都落在某个叶子里。** 记 $r=\operatorname{rank}J$，其余记号同模型表述。

设 $J=J^{\mathsf T}$。

- $r=0$。此时 $J=0$，属于 `freeSpins`。
- $r=1$。记 $L=\operatorname{im}J$。若 $\mathbf b\in L$，参数属于 `isingLongitudinal`。若 $\mathbf b\notin L$ 且 $\mathbf b\in L^\perp$，由 $0\in L$ 知 $\mathbf b\ne0$，属于 `isingTransverse`。否则 $\mathbf b\notin L\cup L^\perp$，属于 `isingMixed`。
- $r=2$。$J\mathbf b=0$ 时属于 `xyNormalField`，$J\mathbf b\ne0$ 时属于 `xyInPlaneComponent`。
- $r=3$。实对称 $3\times3$ 矩阵按重数计有三个实本征值，所以不同本征值的个数 $d$ 是 1、2 或 3。$d=1$ 时属于 `xxx`。$d=2$ 时，磁场在或不在单重本征值的轴 $L$ 上，分别属于 `xxzAxialField` 和 `xxzOffAxisField`。$d=3$ 时，$\mathbf b=0$ 或 $\mathbf b\ne0$，分别属于 `xyzZeroField` 和 `xyzNonzeroField`。

设 $J\ne J^{\mathsf T}$。此时 $J\ne0$，所以 $r\ge1$。

- $r=3$。若 $JJ^{\mathsf T}=J^{\mathsf T}J$ 且 $(J-J^{\mathsf T})\mathbf b=0$，参数属于 `chiralFullRankAxial`，否则属于 `chiralFullRankNonaxial`。
- $r=2$ 且 $\ker J\ne\ker J^{\mathsf T}$。属于 `rankTwoDifferentKernels`。
- $r=2$ 且 $\ker J=\ker J^{\mathsf T}$。公共核是一条直线 $\mathbb R n$，$n\ne0$。若 $J\mathbf b\ne0$，参数属于 `chiralRankTwoInPlaneField`。若 $J\mathbf b=0$，则 $\mathbf b\in\ker J=\mathbb R n$ 且 $Jn=J^{\mathsf T}n=0$，属于 `chiralPlanarNormalField`。
- $r=1$。写 $J=uv^{\mathsf T}$，其中 $u,v\in\mathbb R^3$ 非零。由 $J\ne J^{\mathsf T}$ 知 $u$ 与 $v$ 不平行，所以 $\ker J\cap\ker J^{\mathsf T}=v^\perp\cap u^\perp$ 是一条直线 $\mathbb R n$，$n\ne0$。若 $J\mathbf b\ne0$ 或 $J^{\mathsf T}\mathbf b\ne0$，参数属于 `chiralRankOneInPlaneField`。否则 $\mathbf b\in\mathbb R n$ 且 $Jn=J^{\mathsf T}n=0$，属于 `chiralPlanarNormalField`。

**第二步：每个叶子上两条判据之一适用并成立。** 下表每一行是注册表中一条已在周期边界上通过验收的预期结果。这样一条结果说的是：对子域中的每组参数，链族在该判据的适用范围内，并满足它的判别条件。

| 叶子 | 适用并成立的判据 | 验收记录 |
| --- | --- | --- |
| `freeSpins` | `LocalConservedQuantityHierarchy` | [`SpinHalfNearestNeighbor_LocalConservedQuantityHierarchy_periodic_freeSpins`](../results/SpinHalfNearestNeighbor_LocalConservedQuantityHierarchy_periodic_freeSpins.json) |
| `isingLongitudinal` | `LocalConservedQuantityHierarchy` | [`SpinHalfNearestNeighbor_LocalConservedQuantityHierarchy_periodic_isingLongitudinal`](../results/SpinHalfNearestNeighbor_LocalConservedQuantityHierarchy_periodic_isingLongitudinal.json) |
| `isingTransverse` | `LocalConservedQuantityHierarchy` | [`SpinHalfNearestNeighbor_LocalConservedQuantityHierarchy_periodic_isingTransverse`](../results/SpinHalfNearestNeighbor_LocalConservedQuantityHierarchy_periodic_isingTransverse.json) |
| `isingMixed` | `NoHigherLocalCharges` | [`SpinHalfNearestNeighbor_NoHigherLocalCharges_periodic_isingMixed`](../results/SpinHalfNearestNeighbor_NoHigherLocalCharges_periodic_isingMixed.json) |
| `xyNormalField` | `LocalConservedQuantityHierarchy` | [`SpinHalfNearestNeighbor_LocalConservedQuantityHierarchy_periodic_xyNormalField`](../results/SpinHalfNearestNeighbor_LocalConservedQuantityHierarchy_periodic_xyNormalField.json) |
| `xyInPlaneComponent` | `NoHigherLocalCharges` | [`SpinHalfNearestNeighbor_NoHigherLocalCharges_periodic_xyInPlaneComponent`](../results/SpinHalfNearestNeighbor_NoHigherLocalCharges_periodic_xyInPlaneComponent.json) |
| `xxx` | `LocalConservedQuantityHierarchy` | [`SpinHalfNearestNeighbor_LocalConservedQuantityHierarchy_periodic_xxx`](../results/SpinHalfNearestNeighbor_LocalConservedQuantityHierarchy_periodic_xxx.json) |
| `xxzAxialField` | `LocalConservedQuantityHierarchy` | [`SpinHalfNearestNeighbor_LocalConservedQuantityHierarchy_periodic_xxzAxialField`](../results/SpinHalfNearestNeighbor_LocalConservedQuantityHierarchy_periodic_xxzAxialField.json) |
| `xxzOffAxisField` | `NoHigherLocalCharges` | [`SpinHalfNearestNeighbor_NoHigherLocalCharges_periodic_xxzOffAxisField`](../results/SpinHalfNearestNeighbor_NoHigherLocalCharges_periodic_xxzOffAxisField.json) |
| `xyzZeroField` | `LocalConservedQuantityHierarchy` | [`SpinHalfNearestNeighbor_LocalConservedQuantityHierarchy_periodic_xyzZeroField`](../results/SpinHalfNearestNeighbor_LocalConservedQuantityHierarchy_periodic_xyzZeroField.json) |
| `xyzNonzeroField` | `NoHigherLocalCharges` | [`SpinHalfNearestNeighbor_NoHigherLocalCharges_periodic_xyzNonzeroField`](../results/SpinHalfNearestNeighbor_NoHigherLocalCharges_periodic_xyzNonzeroField.json) |
| `chiralFullRankAxial` | `LocalConservedQuantityHierarchy` | [`SpinHalfNearestNeighbor_LocalConservedQuantityHierarchy_periodic_chiralFullRankAxial`](../results/SpinHalfNearestNeighbor_LocalConservedQuantityHierarchy_periodic_chiralFullRankAxial.json) |
| `chiralFullRankNonaxial` | `NoHigherLocalCharges` | [`SpinHalfNearestNeighbor_NoHigherLocalCharges_periodic_chiralFullRankNonaxial`](../results/SpinHalfNearestNeighbor_NoHigherLocalCharges_periodic_chiralFullRankNonaxial.json) |
| `chiralPlanarNormalField` | `LocalConservedQuantityHierarchy` | [`SpinHalfNearestNeighbor_LocalConservedQuantityHierarchy_periodic_chiralPlanarNormalField`](../results/SpinHalfNearestNeighbor_LocalConservedQuantityHierarchy_periodic_chiralPlanarNormalField.json) |
| `rankTwoDifferentKernels` | `NoHigherLocalCharges` | [`SpinHalfNearestNeighbor_NoHigherLocalCharges_periodic_rankTwoDifferentKernels`](../results/SpinHalfNearestNeighbor_NoHigherLocalCharges_periodic_rankTwoDifferentKernels.json) |
| `chiralRankOneInPlaneField` | `NoHigherLocalCharges` | [`SpinHalfNearestNeighbor_NoHigherLocalCharges_periodic_chiralRankOneInPlaneField`](../results/SpinHalfNearestNeighbor_NoHigherLocalCharges_periodic_chiralRankOneInPlaneField.json) |
| `chiralRankTwoInPlaneField` | `NoHigherLocalCharges` | [`SpinHalfNearestNeighbor_NoHigherLocalCharges_periodic_chiralRankTwoInPlaneField`](../results/SpinHalfNearestNeighbor_NoHigherLocalCharges_periodic_chiralRankTwoInPlaneField.json) |

**第三步：结论。** 子域 `all` 含有 $J=0$、$\mathbf b=0$，所以非空。任给 $(J,\mathbf b)$，第一步给出包含它的一个叶子，第二步中这个叶子的一行给出两条判据之一，它对 $H(J,\mathbf b)$ 适用并成立。$\blacksquare$

**恰好一条。** 两条判据的适用范围逐项相同，并且[互斥](local_conserved_quantity_hierarchy_excludes_no_higher_local_charges.zh.md)，无额外前提。所以对每组 $(J,\mathbf b)$，两条判据都适用于周期链族，两个判别条件恰好有一个成立。

**Lean 对照。** 第一步是 [Classification/Domains.lean](../../Lean4QIntegrability/Results/SpinHalfNearestNeighbor/Classification/Domains.lean) 中的 `classify_contains`，第二步是 [Classification/Periodic.lean](../../Lean4QIntegrability/Results/SpinHalfNearestNeighbor/Classification/Periodic.lean) 中的 `domain_claim`。生成的命题是两条周期判据在 `Model.range SpinHalfNearestNeighbor.periodic SpinHalfNearestNeighbor.all` 上的 `Criterion.Covers`，证明见 [Basic.lean](../../Lean4QIntegrability/Results/Relations/LocalConservedQuantityHierarchyAndNoHigherLocalChargesCoverSpinHalfNearestNeighbor/Basic.lean)。

## 来源与依据

依据类型：本库的证明，完整推导见「证明」一节。

分类中交换矩阵对称的一半依据 `Sanatani2026a` 表 1 和 `Sanatani2026b` 定理 1，见[模型表述](../models/spin_half_nearest_neighbor.zh.md)。交换矩阵非对称的六个子域是本项目定义的子域，它们的结果在本库中证明。
