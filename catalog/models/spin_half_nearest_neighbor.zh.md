# 均匀最近邻自旋 1/2 链

[English](spin_half_nearest_neighbor.md) | 中文

稳定 ID 为 `SpinHalfNearestNeighbor`。自旋 1/2 链，每条有向最近邻键采用同一个任意实交换矩阵，所有格点受同一个均匀磁场作用。

## Hamiltonian

$$
H_N=\sum_j\left(
  \sum_{\alpha,\beta\in\{x,y,z\}} J_{\alpha\beta}\,\sigma_j^\alpha\sigma_{j+1}^\beta
  +\sum_{\alpha\in\{x,y,z\}} b_\alpha\,\sigma_j^\alpha
\right).
$$

| 设定 | 取值 |
| --- | --- |
| 单点自由度 | `spinHalf` |
| 边界 | `periodic`, `openFree` |
| 物理约束 | 无 |
| 相互作用范围 | 2 个连续格点 |
| 允许尺寸 | `periodic` $N\ge2$，`openFree` $N\ge1$ |

物理空间为 $\mathcal H_N=(\mathbb C^2)^{\otimes N}$。$(\sigma^x,\sigma^y,\sigma^z)=(X,Y,Z)$ 是[单点自由度目录](../sites.md)中 `spinHalf` 的 Pauli 矩阵。在从 $j$ 指向 $k$ 的键上，$J$ 的行指定 $j$ 处的算符，列指定 $k$ 处的算符。记

$$
B_{j,k}(J)=\sum_{\alpha,\beta}J_{\alpha\beta}\,\sigma_j^\alpha\sigma_k^\beta,
\qquad F_j(\mathbf b)=\sum_\alpha b_\alpha\,\sigma_j^\alpha.
$$

公式把加性常数取为零。每个允许尺寸的每条键都连接不同格点，因此键项中的两个 Pauli 因子对易，实系数给出自伴的 $H_N$。

### 边界 `periodic`

按[边界条件目录](../boundaries.md)的 `periodic` 约定，首尾键从 $N-1$ 指向 $0$。求和为

$$
H_N=\sum_{j=0}^{N-1}B_{j,(j+1)\bmod N}(J)+\sum_{j=0}^{N-1}F_j(\mathbf b).
$$

当 $N=2$ 时，两条有向键合计为 $B_{0,1}(J+J^{\mathsf T})$，反对称部分抵消。最小尺寸取二，因为在 $N=1$ 时，乘积规则会把两个因子放在同一格点，实耦合也可能给出 $XY=iZ$。

### 边界 `openFree`

按[边界条件目录](../boundaries.md)的 `openFree` 约定，每条键从左指向右，两个端点各自保留完整的单点场。求和为

$$
H_N=\sum_{j=0}^{N-2}B_{j,j+1}(J)+\sum_{j=0}^{N-1}F_j(\mathbf b).
$$

当 $N=2$ 时，交换项 $B_{0,1}(J)$ 计一次。当 $N=1$ 时，键的求和为空，$H_1=F_0(\mathbf b)$。

## 参数与子域

完整参数空间为 $\theta=(J,\mathbf b)\in\mathbb R^{3\times3}\times\mathbb R^3$，十二个实系数各自独立。

| 参数 | 物理含义 | 取值集合 | 对格点或尺寸的依赖 |
| --- | --- | --- | --- |
| $J$ | 有向键交换矩阵，轴按 $x,y,z$ 排列 | $\mathbb R^{3\times3}$ | 所有键和链长共用同一个矩阵 |
| $\mathbf b$ | 同一组轴下的磁场 | $\mathbb R^3$ | 所有格点和链长共用同一个向量 |

在重建程序的输入中，JSON 对象 `parameters` 恰有 `J` 和 `b` 两个键。`J` 取由三个行数组组成的数组，每行含三个实数型 JSON 数值，行和列都按 $x,y,z$ 排列。`b` 取含三个实数型 JSON 数值的数组，依同一轴序排列。这些数组的维数在每个链长都按自旋轴计数，包括 $N=3$ 的情况。每个输入都显式给出全部十二个系数，包括零系数。

记 $S$ 为条件 $J=J^{\mathsf T}$，$r=\operatorname{rank}J$。对称矩阵 $J$ 的不同特征值个数记为 $d$，区分特征值的正负号。秩为一时，$L=\operatorname{im}J$ 是交换轴。当 $r=3$ 且 $d=2$ 时，$L$ 表示单重特征值的一维特征空间。正交性按欧氏内积定义。这些定义在所有格点共同旋转自旋坐标轴时保持不变。

所有子域都按输入参数判定，适用于两种边界各自允许的所有尺寸。前两行划分完整参数空间，从 `freeSpins` 开始的十一行进一步划分 `symmetricExchange`，与 `Sanatani2026a` 表 1 逐行对应。

| 子域 ID | 精确条件 | 研究动机 |
| --- | --- | --- |
| `symmetricExchange` | $S$ | 交换矩阵在键反向时保持不变 |
| `nonsymmetricExchange` | $J\ne J^{\mathsf T}$ | 交换矩阵含非零反对称部分 |
| ↳ `chiralFullRankAxial` | $J\ne J^{\mathsf T},\quad\det J\ne0,\quad JJ^{\mathsf T}=J^{\mathsf T}J,\quad(J-J^{\mathsf T})\mathbf b=0$ | 六个 ↳ 子行均属于 `nonsymmetricExchange`。本行与下一行划分其中的满秩分支。本行的交换矩阵正规，磁场沿反对称部分的轴，含零场。 |
| ↳ `chiralFullRankNonaxial` | $J\ne J^{\mathsf T},\quad\det J\ne0,\quad(JJ^{\mathsf T}\ne J^{\mathsf T}J\ \lor\ (J-J^{\mathsf T})\mathbf b\ne0)$ | 满秩交换矩阵非正规，或磁场具有垂直于反对称轴的非零分量 |
| ↳ `chiralPlanarNormalField` | $J\ne J^{\mathsf T},\quad\exists n\in\mathbb R^3\setminus\{0\},\quad Jn=J^{\mathsf T}n=0,\quad\mathbf b\in\mathbb R n$ | 交换局限于平面内，磁场沿平面法向，含零场 |
| ↳ `rankTwoDifferentKernels` | $\operatorname{rank}J=2,\quad\ker J\ne\ker J^{\mathsf T},\quad\mathbf b\in\mathbb R^3$ | 左右零空间是不同的直线，磁场任取。 |
| ↳ `chiralRankOneInPlaneField` | $J\ne J^{\mathsf T},\quad\operatorname{rank}J=1,\quad(J\mathbf b\ne0\ \lor\ J^{\mathsf T}\mathbf b\ne0)$ | 磁场在两条交换方向张成的平面内有非零投影。 |
| ↳ `chiralRankTwoInPlaneField` | $J\ne J^{\mathsf T},\quad\operatorname{rank}J=2,\quad\ker J=\ker J^{\mathsf T},\quad J\mathbf b\ne0$ | 磁场有垂直于共同零轴的非零分量。 |
| `freeSpins` | $J=0$ | 任意磁场中的独立自旋 |
| `isingLongitudinal` | $S,\ r=1,\ \mathbf b\in L$ | 纵场 Ising 链，含零场 |
| `isingTransverse` | $S,\ r=1,\ \mathbf b\in L^\perp,\ \mathbf b\ne0$ | 横场 Ising 链 |
| `isingMixed` | $S,\ r=1,\ \mathbf b\notin L\cup L^\perp$ | 混合场 Ising 链 |
| `xyNormalField` | $S,\ r=2,\ J\mathbf b=0$ | 磁场垂直于交换平面的 XY 链，含零场 |
| `xyInPlaneComponent` | $S,\ r=2,\ J\mathbf b\ne0$ | 磁场在交换平面内有非零分量 |
| `xxx` | $S,\ r=3,\ d=1$ | 任意磁场中的各向同性 XXX 链 |
| `xxzAxialField` | $S,\ r=3,\ d=2,\ \mathbf b\in L$ | 沿对称轴加场的 XXZ 链，含零场 |
| `xxzOffAxisField` | $S,\ r=3,\ d=2,\ \mathbf b\notin L$ | 磁场具有垂直于 XXZ 对称轴的非零分量 |
| `xyzZeroField` | $S,\ r=3,\ d=3,\ \mathbf b=0$ | 零场下三个交换本征值互异的 XYZ 链 |
| `xyzNonzeroField` | $S,\ r=3,\ d=3,\ \mathbf b\ne0$ | 非零磁场下三个交换本征值互异的 XYZ 链 |
| `all` | 无条件：全部 $(J,\mathbf b)\in\mathbb R^{3\times3}\times\mathbb R^3$ | 完整参数空间，用于陈述对模型的每条链都成立的结论 |

## 测试用例

每行未列出的交换矩阵元均为零。磁场分量依 $x,y,z$ 排列。

| 边界 | $N$ | 参数 | 输入 | 结果 |
| --- | --- | --- | --- | --- |
| `periodic` | 2 | $J_{xy}=1,\ J_{yx}=-1,\ \mathbf b=(0,0,1)$ | $H_2\lvert01\rangle$ | $0$ |
| `openFree` | 2 | $J_{xy}=1,\ J_{yx}=-1,\ \mathbf b=(0,0,1)$ | $H_2\lvert01\rangle$ | $-2i\lvert10\rangle$ |
| `periodic` | 3 | $J_{xy}=1,\ J_{yx}=-1,\ \mathbf b=(0,0,1)$ | $H_3\lvert100\rangle$ | $\lvert100\rangle+2i\lvert010\rangle-2i\lvert001\rangle$ |
| `periodic` | 2 | $J_{xx}=1,\ \mathbf b=(1,0,0)$ | $H_2\lvert00\rangle$ | $\lvert10\rangle+\lvert01\rangle+2\lvert11\rangle$ |
| `openFree` | 2 | $J_{xx}=1,\ \mathbf b=(1,0,0)$ | $H_2\lvert00\rangle$ | $\lvert10\rangle+\lvert01\rangle+\lvert11\rangle$ |
| `openFree` | 1 | $J_{xy}=1,\ \mathbf b=(1,2,3)$ | $H_1\lvert0\rangle$ | $3\lvert0\rangle+(1+2i)\lvert1\rangle$ |

## 标准形

本节只帮助阅读。它在 Lean 中没有对应物，两种复核都不读它。子域由「参数与子域」中的精确条件定义。

所有格点共同旋转自旋坐标轴是 $H_N$ 的一个幺正变换。它把 $J$ 换成 $RJR^{\mathsf T}$，把 $\mathbf b$ 换成 $R\mathbf b$，其中 $R$ 是旋转矩阵，各子域的条件在这个变换下不变。在下表给出标准形的每一行，一组参数属于该行的子域，当且仅当存在一个旋转把它化为所列的标准形，且取值在最后一列允许的范围内。最后一列没有限制的系数任取实数。$J$ 对称时，旋转把交换矩阵化为对角形。在 `all` 和 `nonsymmetricExchange` 两行，旋转把 $J$ 的对称部分化为对角形，$\boldsymbol\sigma_j=(X_j,Y_j,Z_j)$，向量 $\mathbf D\in\mathbb R^3$ 记录旋转后矩阵的反对称部分，$D_z=(J_{xy}-J_{yx})/2$，其余分量由下标轮换得到。在 `chiralFullRankAxial`、`chiralPlanarNormalField` 和 `chiralRankTwoInPlaneField` 三行，$\mathbf D$ 是 $J$ 的对称部分的特征向量，所以旋转还可以把它转到 $z$ 轴上，得到 $\mathbf D=(0,0,D)$。在 `chiralRankOneInPlaneField` 一行，旋转把 $J$ 的像转到 $x$ 轴上，把 $J^{\mathsf T}$ 的像转进 $xz$ 平面，于是除 $J_{xx}$ 和 $J_{xz}$ 外的矩阵元都为零。`chiralFullRankNonaxial` 和 `rankTwoDifferentKernels` 两个子域没有单一的常用形式，它们的行只给出名称。

| 子域 ID | 名称 | 标准形 | 参数取值 |
| --- | --- | --- | --- |
| `all` | 任意交换，任意磁场 | $H_N=\sum_j\bigl(J_xX_jX_{j+1}+J_yY_jY_{j+1}+J_zZ_jZ_{j+1}+\mathbf D\cdot(\boldsymbol\sigma_j\times\boldsymbol\sigma_{j+1})+h_xX_j+h_yY_j+h_zZ_j\bigr)$ | 九个系数任取实数 |
| `symmetricExchange` | 对称交换，任意磁场 | $H_N=\sum_j\bigl(J_xX_jX_{j+1}+J_yY_jY_{j+1}+J_zZ_jZ_{j+1}+h_xX_j+h_yY_j+h_zZ_j\bigr)$ | 六个系数任取实数 |
| ↳ `freeSpins` | 自由自旋 | $H_N=\sum_jh\,Z_j$ | $h$ 任取实数 |
| ↳ `isingLongitudinal` | 纵场 Ising 链 | $H_N=\sum_j\bigl(J\,Z_jZ_{j+1}+h\,Z_j\bigr)$ | $J\ne0$，$h$ 任取实数 |
| ↳ `isingTransverse` | 横场 Ising 链 | $H_N=\sum_j\bigl(J\,Z_jZ_{j+1}+h\,X_j\bigr)$ | $J\ne0$，$h\ne0$ |
| ↳ `isingMixed` | 混合场 Ising 链 | $H_N=\sum_j\bigl(J\,Z_jZ_{j+1}+h_xX_j+h_zZ_j\bigr)$ | $J\ne0$，$h_x\ne0$，$h_z\ne0$ |
| ↳ `xyNormalField` | XY 链，磁场垂直于交换平面 | $H_N=\sum_j\bigl(J_xX_jX_{j+1}+J_yY_jY_{j+1}+h\,Z_j\bigr)$ | $J_x\ne0$，$J_y\ne0$，$h$ 任取实数 |
| ↳ `xyInPlaneComponent` | XY 链，磁场有面内分量 | $H_N=\sum_j\bigl(J_xX_jX_{j+1}+J_yY_jY_{j+1}+h_xX_j+h_yY_j+h_zZ_j\bigr)$ | $J_x\ne0$，$J_y\ne0$，$(h_x,h_y)\ne(0,0)$，$h_z$ 任取实数 |
| ↳ `xxx` | XXX 链，任意磁场 | $H_N=\sum_j\bigl(J(X_jX_{j+1}+Y_jY_{j+1}+Z_jZ_{j+1})+h\,Z_j\bigr)$ | $J\ne0$，$h$ 任取实数 |
| ↳ `xxzAxialField` | XXZ 链，磁场沿对称轴 | $H_N=\sum_j\bigl(J(X_jX_{j+1}+Y_jY_{j+1})+J_zZ_jZ_{j+1}+h\,Z_j\bigr)$ | $J\ne0$，$J_z\ne0$，$J_z\ne J$，$h$ 任取实数 |
| ↳ `xxzOffAxisField` | XXZ 链，磁场偏离对称轴 | $H_N=\sum_j\bigl(J(X_jX_{j+1}+Y_jY_{j+1})+J_zZ_jZ_{j+1}+h_xX_j+h_zZ_j\bigr)$ | $J\ne0$，$J_z\ne0$，$J_z\ne J$，$h_x\ne0$，$h_z$ 任取实数 |
| ↳ `xyzZeroField` | XYZ 链，零场 | $H_N=\sum_j\bigl(J_xX_jX_{j+1}+J_yY_jY_{j+1}+J_zZ_jZ_{j+1}\bigr)$ | $J_x,J_y,J_z$ 都不为零且互不相等 |
| ↳ `xyzNonzeroField` | XYZ 链，非零磁场 | $H_N=\sum_j\bigl(J_xX_jX_{j+1}+J_yY_jY_{j+1}+J_zZ_jZ_{j+1}+h_xX_j+h_yY_j+h_zZ_j\bigr)$ | $J_x,J_y,J_z$ 都不为零且互不相等，$(h_x,h_y,h_z)\ne(0,0,0)$ |
| `nonsymmetricExchange` | 含 Dzyaloshinskii–Moriya 项的交换 | $H_N=\sum_j\bigl(J_xX_jX_{j+1}+J_yY_jY_{j+1}+J_zZ_jZ_{j+1}+\mathbf D\cdot(\boldsymbol\sigma_j\times\boldsymbol\sigma_{j+1})+h_xX_j+h_yY_j+h_zZ_j\bigr)$ | $\mathbf D\ne0$ |
| ↳ `chiralFullRankAxial` | 含轴向 Dzyaloshinskii–Moriya 项的 XXZ 型链，磁场沿该轴 | $H_N=\sum_j\bigl(J(X_jX_{j+1}+Y_jY_{j+1})+J_zZ_jZ_{j+1}+D(X_jY_{j+1}-Y_jX_{j+1})+h\,Z_j\bigr)$ | $D\ne0$，$J_z\ne0$，$J$ 和 $h$ 任取实数 |
| ↳ `chiralFullRankNonaxial` | 含 Dzyaloshinskii–Moriya 项的满秩交换，非正规或磁场偏离其轴 | 无 | 无 |
| ↳ `chiralPlanarNormalField` | 含法向 Dzyaloshinskii–Moriya 项的平面交换，磁场垂直于交换平面 | $H_N=\sum_j\bigl(J_xX_jX_{j+1}+J_yY_jY_{j+1}+D(X_jY_{j+1}-Y_jX_{j+1})+h\,Z_j\bigr)$ | $D\ne0$，$J_x$、$J_y$ 和 $h$ 任取实数 |
| ↳ `rankTwoDifferentKernels` | 左右零空间不同的秩二交换，任意磁场 | 无 | 无 |
| ↳ `chiralRankOneInPlaneField` | 两个不同方向之间的秩一交换，磁场在二者张成的平面内有分量 | $H_N=\sum_j\bigl(J_{xx}X_jX_{j+1}+J_{xz}X_jZ_{j+1}+h_xX_j+h_yY_j+h_zZ_j\bigr)$ | $J_{xz}\ne0$，$(h_x,h_z)\ne(0,0)$，$J_{xx}$ 和 $h_y$ 任取实数 |
| ↳ `chiralRankTwoInPlaneField` | 含法向 Dzyaloshinskii–Moriya 项的平面交换，磁场有面内分量 | $H_N=\sum_j\bigl(J_xX_jX_{j+1}+J_yY_jY_{j+1}+D(X_jY_{j+1}-Y_jX_{j+1})+h_xX_j+h_yY_j+h_zZ_j\bigr)$ | $D\ne0$，$J_xJ_y+D^2\ne0$，$(h_x,h_y)\ne(0,0)$，$h_z$ 任取实数 |

## 来源与依据

### 边界 `periodic`

Mizuki Sanatani（预印本署名 Mizuki Yamaguchi）、Yuuya Chiba 和 Naoto Shiraishi 在 `Sanatani2026a` 式 (1) 中采用 Pauli 矩阵、均匀系数、对称交换和周期格点编号 $1,\ldots,N$。本文格点编号从零开始，符号与归一化相同。允许任意实矩阵 $J$ 将该 Hamiltonian 扩展到了文献分类的假设之外。[式 (1) 与表 1](https://arxiv.org/html/2411.02162v1#T1)

`nonsymmetricExchange` 下方缩进的六行是本项目定义的子域。一般周期 Hamiltonian 是 `Hokkyo2025` 的 “Models” 小节式 (3) 在 $d=2$、厄米且各格点取相同系数时的特例。在 Pauli 矩阵张积基底中展开两格各因子无迹的键密度，得到 $J$ 的九个实矩阵元。展开无迹单格点密度，则得到 $\mathbf b$。非对称秩一交换可写成 $J=uv^{\mathsf T}$，其中 $u,v$ 线性无关。共同零空间是两者张成平面的法线。对秩二交换，先看左右零轴是否相同。零轴相同时，再按磁场是否在轴上划分。这给出了四个奇异交换子域，加上前两个满秩子域便穷尽均匀非对称交换的参数。[式 (3)](https://arxiv.org/html/2501.18400v3#S2.E3)

`Sanatani2026a` 表 1 将 `freeSpins`、`isingLongitudinal`、`isingTransverse`、`xyNormalField`、`xxx`、`xxzAxialField` 和 `xyzZeroField` 列为可积。全局自旋旋转把对称交换矩阵化为对角形，并将磁场变换到同一组坐标轴。上表的子域条件把文献分类写在原始坐标系中。

不可积的子域为 `isingMixed`、`xyInPlaneComponent`、`xxzOffAxisField` 和 `xyzNonzeroField`。在这些子域上，`Sanatani2026b` 第 II 节定理 1 对所有 $3\le k\le\lfloor N/2\rfloor$ 排除了范围恰为 $k$ 的守恒量。范围恰为 $k$ 指算符可写成每项至多占据 $k$ 个连续格点的和，且无法改写成每项至多占据 $k-1$ 个连续格点的和。候选守恒量的系数可随格点变化。[定义 1–3 与定理 1](https://arxiv.org/html/2411.02163v1#S2)

### 边界 `openFree`

对任意 $J$，切去首尾键并保留两个端点处的磁场即得到这里的自由端开链。当 $N\ge2$ 时，在 `Hokkyo2025` 允许系数随格点变化的式 (3) 中，将从格点 $N-1$ 指向格点 $0$ 的键置零，并保留每个格点的场项，就得到同一个开链算符。当 $N=1$ 时只留下单格点场项。同一组参数子域也适用于自由端开链。`Sanatani2026a` 表 1 的整族分类采用周期边界条件。

对 `isingMixed`，取交换轴为 $z$ 轴，取垂直场分量沿 $x$ 轴。Yuuya Chiba 在 `Chiba2024` 第 V.A 节式 (130) 中给出开链 Hamiltonian，相同耦合下比本文多一个整体负号。由式 (132)，当 $2k\le N$ 时，这条开链上范围至多为 $k$ 的每一个守恒量都是 $I$ 和 $H_N$ 的线性组合。整体负号保持此结论。[式 (130)–(132)](https://arxiv.org/pdf/2307.16703v3#page=10)

## Lean 对照

在 `SpinHalfNearestNeighbor.Parameters` 中，`J : Matrix (Fin 3) (Fin 3) ℝ` 与 `b : Fin 3 → ℝ` 相互独立。下标 0、1、2 依次表示 X、Y、Z。在 `bondDensity p` 中，`p.J` 的行下标选取第一个 Pauli 因子，列下标选取第二个。`hamiltonian bc p N` 把该键算符平移到边界允许的每一条键，再加上所有格点的磁场项。[Basic.lean](../../Lean4QIntegrability/Models/SpinHalfNearestNeighbor/Basic.lean)

### 边界 `periodic`

`SpinHalfNearestNeighbor.periodic` 允许 $N\ge2$。每个格点都是一条有向键的起点，包括最后一个格点。$N=2$ 时两个方向各计一次。

### 边界 `openFree`

`SpinHalfNearestNeighbor.openFree` 允许 $N\ge1$。格点 $j$ 是键的起点当且仅当 $j+2\le N$。$N=1$ 时，哈密顿量只含完整的单格点磁场项。

### 参数子域

| 子域 ID | Lean 谓词 | 条件 |
| --- | --- | --- |
| `symmetricExchange` | `SpinHalfNearestNeighbor.symmetricExchange` | `p.J.IsSymm` |
| `nonsymmetricExchange` | `SpinHalfNearestNeighbor.nonsymmetricExchange` | `¬ symmetricExchange p` |
| `chiralFullRankAxial` | `SpinHalfNearestNeighbor.chiralFullRankAxial` | `nonsymmetricExchange p ∧ p.J.det ≠ 0 ∧ p.J * p.J.transpose = p.J.transpose * p.J ∧ (p.J - p.J.transpose).mulVec p.b = 0` |
| `chiralFullRankNonaxial` | `SpinHalfNearestNeighbor.chiralFullRankNonaxial` | `nonsymmetricExchange p ∧ p.J.det ≠ 0 ∧ (p.J * p.J.transpose ≠ p.J.transpose * p.J ∨ (p.J - p.J.transpose).mulVec p.b ≠ 0)` |
| `chiralPlanarNormalField` | `SpinHalfNearestNeighbor.chiralPlanarNormalField` | `nonsymmetricExchange p ∧ ∃ n : Fin 3 → ℝ, n ≠ 0 ∧ p.J.mulVec n = 0 ∧ p.J.transpose.mulVec n = 0 ∧ ∃ t : ℝ, p.b = t • n` |
| `rankTwoDifferentKernels` | `SpinHalfNearestNeighbor.rankTwoDifferentKernels` | `p.J.rank = 2 ∧ ¬ (∀ v : Fin 3 → ℝ, p.J.mulVec v = 0 ↔ p.J.transpose.mulVec v = 0)` 磁场 `p.b : Fin 3 → ℝ` 不受限制。 |
| `chiralRankOneInPlaneField` | `SpinHalfNearestNeighbor.chiralRankOneInPlaneField` | `nonsymmetricExchange p ∧ p.J.rank = 1 ∧ (p.J.mulVec p.b ≠ 0 ∨ p.J.transpose.mulVec p.b ≠ 0)` |
| `chiralRankTwoInPlaneField` | `SpinHalfNearestNeighbor.chiralRankTwoInPlaneField` | `nonsymmetricExchange p ∧ p.J.rank = 2 ∧ (∀ v, p.J.mulVec v = 0 ↔ p.J.transpose.mulVec v = 0) ∧ p.J.mulVec p.b ≠ 0` |
| `freeSpins` | `SpinHalfNearestNeighbor.freeSpins` | `p.J = 0` |
| `isingLongitudinal` | `SpinHalfNearestNeighbor.isingLongitudinal` | `symmetricExchange p ∧ p.J.rank = 1 ∧ fieldInImage p` 磁场属于 J 的像。 |
| `isingTransverse` | `SpinHalfNearestNeighbor.isingTransverse` | `symmetricExchange p ∧ p.J.rank = 1 ∧ fieldPerpImage p ∧ p.b ≠ 0` 磁场与 J 的像正交。 |
| `isingMixed` | `SpinHalfNearestNeighbor.isingMixed` | `symmetricExchange p ∧ p.J.rank = 1 ∧ ¬ fieldInImage p ∧ ¬ fieldPerpImage p` 磁场既不属于像，也不属于像的正交补。 |
| `xyNormalField` | `SpinHalfNearestNeighbor.xyNormalField` | `symmetricExchange p ∧ p.J.rank = 2 ∧ p.J.mulVec p.b = 0` |
| `xyInPlaneComponent` | `SpinHalfNearestNeighbor.xyInPlaneComponent` | `symmetricExchange p ∧ p.J.rank = 2 ∧ p.J.mulVec p.b ≠ 0` |
| `xxx` | `SpinHalfNearestNeighbor.xxx` | `symmetricExchange p ∧ p.J.rank = 3 ∧ distinctEigenvalues p = 1` 这里计数的是特征多项式的不同实根。 |
| `xxzAxialField` | `SpinHalfNearestNeighbor.xxzAxialField` | `symmetricExchange p ∧ p.J.rank = 3 ∧ distinctEigenvalues p = 2 ∧ fieldOnSimpleAxis p` 这里计数的是特征多项式的不同实根。 轴取重数为一的实根对应的特征子空间，其中包含零向量。 |
| `xxzOffAxisField` | `SpinHalfNearestNeighbor.xxzOffAxisField` | `symmetricExchange p ∧ p.J.rank = 3 ∧ distinctEigenvalues p = 2 ∧ ¬ fieldOnSimpleAxis p` 这里计数的是特征多项式的不同实根。 轴取重数为一的实根对应的特征子空间，其中包含零向量。 |
| `xyzZeroField` | `SpinHalfNearestNeighbor.xyzZeroField` | `symmetricExchange p ∧ p.J.rank = 3 ∧ distinctEigenvalues p = 3 ∧ p.b = 0` 这里计数的是特征多项式的不同实根。 |
| `xyzNonzeroField` | `SpinHalfNearestNeighbor.xyzNonzeroField` | `symmetricExchange p ∧ p.J.rank = 3 ∧ distinctEigenvalues p = 3 ∧ p.b ≠ 0` 这里计数的是特征多项式的不同实根。 |
| `all` | `SpinHalfNearestNeighbor.all` | `True` 谓词不读取 `p`。 |
