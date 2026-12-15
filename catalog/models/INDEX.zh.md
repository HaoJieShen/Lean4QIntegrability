# 模型一览

[English](INDEX.md) | 中文

每次合并后，CI 运行 `python3 tasks/status.py --write`，根据本目录的模型文档生成本页，请勿手工修改。它只供浏览，各条目摘自所链接的模型文档，数学内容以原文档为准。添加模型见[提交模型的自然语言表述](README.zh.md)，进度见[当前状态](../../STATUS.zh.md)。

## [均匀最近邻自旋 1/2 链](spin_half_nearest_neighbor.zh.md)

`SpinHalfNearestNeighbor` · Lean 声明：`periodic` [`SpinHalfNearestNeighbor.periodic`](../../Lean4QIntegrability/Models/SpinHalfNearestNeighbor/Basic.lean)；`openFree` [`SpinHalfNearestNeighbor.openFree`](../../Lean4QIntegrability/Models/SpinHalfNearestNeighbor/Basic.lean)

自旋 1/2 链，每条有向最近邻键采用同一个任意实交换矩阵，所有格点受同一个均匀磁场作用。

$$
H_N=\sum_j\left(
  \sum_{\alpha,\beta\in\{x,y,z\}} J_{\alpha\beta}\,\sigma_j^\alpha\sigma_{j+1}^\beta
  +\sum_{\alpha\in\{x,y,z\}} b_\alpha\,\sigma_j^\alpha
\right).
$$

| 单点自由度 | 边界 | 物理约束 | 相互作用范围 | 允许尺寸 |
| --- | --- | --- | --- | --- |
| `spinHalf` | `periodic`, `openFree` | 无 | 2 个连续格点 | `periodic` $N\ge2$，`openFree` $N\ge1$ |

子域：`symmetricExchange`、`nonsymmetricExchange`、`chiralFullRankAxial`、`chiralFullRankNonaxial`、`chiralPlanarNormalField`、`rankTwoDifferentKernels`、`chiralRankOneInPlaneField`、`chiralRankTwoInPlaneField`、`freeSpins`、`isingLongitudinal`、`isingTransverse`、`isingMixed`、`xyNormalField`、`xyInPlaneComponent`、`xxx`、`xxzAxialField`、`xxzOffAxisField`、`xyzZeroField`、`xyzNonzeroField`、`all`

## [均匀最近邻自旋 1 链](spin_one_nearest_neighbor.zh.md)

`SpinOneNearestNeighbor` · Lean 声明：`openFree` [`SpinOneNearestNeighbor.openFree`](../../Lean4QIntegrability/Models/SpinOneNearestNeighbor/Basic.lean)；`periodic` [`SpinOneNearestNeighbor.periodic`](../../Lean4QIntegrability/Models/SpinOneNearestNeighbor/Basic.lean)

自旋 1 链，相邻格点的八个无迹厄米算符之间具有一般实耦合，各格点具有相同的单点势。

$$
H_N=\sum_j\left(\sum_{a,b=1}^{8}K_{ab}\,T_{a,j}T_{b,j+1}+\sum_{a=1}^{8}v_aT_{a,j}\right).
$$

| 单点自由度 | 边界 | 物理约束 | 相互作用范围 | 允许尺寸 |
| --- | --- | --- | --- | --- |
| `spinOne` | `periodic`, `openFree` | 无 | 2 个连续格点 | `periodic` $N\ge2$，`openFree` $N\ge1$ |

子域：`nonsymmetricExchange`、`symmetricMultipolar`、`symmetricBilinear`、`freeSpins`、`rankOneCommonProjector`、`rankOneNoCommonProjector`、`rankTwoEqualMagnitude`、`rankTwoUnequalMagnitude`、`rankThree`

## [XXZ 链](xxz.zh.md)

`XXZ` · Lean 声明：`periodic` [`XXZ.periodic`](../../Lean4QIntegrability/Models/XXZ/Basic.lean)；`openFree` [`XXZ.openFree`](../../Lean4QIntegrability/Models/XXZ/Basic.lean)

自旋 1/2 链，含最近邻 XXZ 交换和可随格点变化的纵场，零场 XX 链、零场 XXX 链和交错纵场链都属于这一模型族。

$$
H_N=\sum_j\bigl(X_jX_{j+1}+Y_jY_{j+1}+\Delta Z_jZ_{j+1}+h_{N,j}Z_j\bigr)
$$

| 单点自由度 | 边界 | 物理约束 | 相互作用范围 | 允许尺寸 |
| --- | --- | --- | --- | --- |
| `spinHalf` | `periodic`, `openFree` | 无 | 2 个连续格点 | $N\ge1$ |

子域：`zeroField`、`xx`、`xxx`、`zeroFieldEasyPlane`、`staggeredField`
