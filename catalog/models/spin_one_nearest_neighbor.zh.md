# 均匀最近邻自旋 1 链

[English](spin_one_nearest_neighbor.md) | 中文

稳定 ID 为 `SpinOneNearestNeighbor`。自旋 1 链，相邻格点的八个无迹厄米算符之间具有一般实耦合，各格点具有相同的单点势。

## Hamiltonian

$$
H_N=\sum_j\left(\sum_{a,b=1}^{8}K_{ab}\,T_{a,j}T_{b,j+1}+\sum_{a=1}^{8}v_aT_{a,j}\right).
$$

| 设定 | 取值 |
| --- | --- |
| 单点自由度 | `spinOne` |
| 边界 | `periodic`, `openFree` |
| 物理约束 | 无 |
| 相互作用范围 | 2 个连续格点 |
| 允许尺寸 | `periodic` $N\ge2$，`openFree` $N\ge1$ |

取[单点自由度目录](../sites.md)中 `spinOne` 的 $(X,Y,Z)=(S^x,S^y,S^z)$。基底标签 $0,1,2$ 对应磁量子数 $+1,0,-1$。物理空间为 $\mathcal H_N=(\mathbb C^3)^{\otimes N}$。记 $\{A,B\}=AB+BA$，无迹厄米单点算符的有序基取为

$$
(T_1,\ldots,T_8)=
\bigl(X,Y,Z,\ X^2-Y^2,\ 3Z^2-2I_3,\ \{X,Y\},\ \{Y,Z\},\ \{Z,X\}\bigr).
$$

前三个算符是偶极矩，后五个是四极矩。在此归一化下，$T_4=E_{02}+E_{20}$、$T_5=\operatorname{diag}(1,-2,1)$、$T_6=i(E_{20}-E_{02})$，其中 $E_{ab}=\lvert a\rangle\langle b\rvert$。以 $T_{a,j}$ 表示 $T_a$ 作用于格点 $j$，记 $V=\sum_a v_aT_a$、$B_{j,k}(K)=\sum_{a,b}K_{ab}T_{a,j}T_{b,k}$。矩阵的行指定有向键起点的算符，列指定终点的算符。实系数给出厄米 Hamiltonian。加性常数固定为零。

### 边界 `periodic`

$$
H_N=\sum_{j=0}^{N-1}B_{j,(j+1)\bmod N}(K)+\sum_{j=0}^{N-1}V_j.
$$

闭合键从 $N-1$ 指向 $0$。在 $N=2$ 时，两个方向的键合计为 $B_{0,1}(K+K^{\mathsf T})$，每个格点各计一次 $V$。最小尺寸取 $N=2$，使键的两个端点互异。[边界条件目录](../boundaries.md)

### 边界 `openFree`

$$
H_N=\sum_{j=0}^{N-2}B_{j,j+1}(K)+\sum_{j=0}^{N-1}V_j.
$$

键从左指向右，两个端点均保留完整的单点势。$N=2$ 时只有一条键 $B_{0,1}(K)$。$N=1$ 时键项的和为空，$H_1=V_0$。[边界条件目录](../boundaries.md)

## 参数与子域

完整参数空间为 $\theta=(K,v)\in\mathbb R^{8\times8}\times\mathbb R^8$，共 72 个独立实系数。

| 参数 | 物理含义 | 取值域 | 对格点或尺寸的依赖 |
| --- | --- | --- | --- |
| $K$ | 有向键的耦合 | $\mathbb R^{8\times8}$ | 所有键和尺寸共用同一矩阵 |
| $v$ | 单点势系数 | $\mathbb R^8$ | 所有格点和尺寸共用同一向量 |

重建输入的 `parameters` 仅含 `K` 和 `v` 两个键。`K` 为八行、每行八个 JSON 实数，`v` 为含八个 JSON 实数的数组，均按上述算符顺序排列。所有零元也须给出。用从左至右的格点标签字符串表示每个链基矢，保留前导零。

记 $J=(K_{ab})_{1\le a,b\le3}$，以 $L$ 表示当 $a>3$ 或 $b>3$ 时均有 $K_{ab}=0$。用 $B$ 表示 $K=K^{\mathsf T}\ \land\ L$，记 $r=\operatorname{rank}J$。在 $B$ 内，当 $r=1$ 时取张成 $\operatorname{im}J$ 的任一单位向量 $n$，令 $S^n=n_xX+n_yY+n_zZ$。用 $C$ 表示存在 $\mathbb C^3$ 上的正交投影 $P$，满足 $0<\operatorname{rank}P<3$ 且 $[P,S^n]=[P,V]=0$。此条件与 $n$ 的符号无关。当 $r=2$ 时，$\lambda_1,\lambda_2$ 为 $J$ 的两个非零本征值，按重数计。

前三行互斥且覆盖整个模型族。后六行互斥且覆盖 `symmetricBilinear`。各行均适用于两种边界的所有允许尺寸。键反射对称时有 44 个参数，其中对称双线性族有 14 个参数（交换项六个，单点势八个）。

| 子域 ID | 精确条件 | 动机 |
| --- | --- | --- |
| `nonsymmetricExchange` | $K\ne K^{\mathsf T}$ | 耦合随键方向反转而改变 |
| `symmetricMultipolar` | $K=K^{\mathsf T}\ \land\ \neg L$ | 键反射对称，且至少有一个涉及四极矩的键耦合 |
| `symmetricBilinear` | $B$ | 对称偶极交换与任意单点势 |
| `freeSpins` | $B,\ r=0$ | 相互独立的格点 |
| `rankOneCommonProjector` | $B,\ r=1,\ C$ | 各格点分别有守恒的局域扇区投影 |
| `rankOneNoCommonProjector` | $B,\ r=1,\ \neg C$ | 交换轴算符与单点势共同不可约 |
| `rankTwoEqualMagnitude` | $B,\ r=2,\ \lambda_1^2=\lambda_2^2$ | 涵盖两个交换本征值相等或互为相反数的情形 |
| `rankTwoUnequalMagnitude` | $B,\ r=2,\ \lambda_1^2\ne\lambda_2^2$ | 交换平面内两个主轴的交换强度不同 |
| `rankThree` | $B,\ r=3$ | 满秩对称偶极交换 |

## 测试用例

各行未列出的系数均为零。前两行用同一组参数检验四极矩位于键的哪一端。

| 边界 | $N$ | 参数 | 输入 | 结果 |
| --- | --- | --- | --- | --- |
| `periodic` | 2 | 任意 $t\in\mathbb R$, $K_{34}=t,\ v_3=1$ | $H_2\lvert00\rangle$ | $2\lvert00\rangle+t\lvert02\rangle+t\lvert20\rangle$ |
| `openFree` | 2 | 任意 $t\in\mathbb R$, $K_{34}=t,\ v_3=1$ | $H_2\lvert00\rangle$ | $2\lvert00\rangle+t\lvert02\rangle$ |
| `periodic` | 3 | 任意 $t\in\mathbb R$, $K_{64}=t$ | $\langle202\rvert H_3\lvert000\rangle$ | $it$ |
| `openFree` | 1 | $v_3=2,\ v_5=1$ | $H_1\lvert2\rangle$ | $-\lvert2\rangle$ |

## 标准形

本节只帮助阅读。它在 Lean 中没有对应物，两种复核都不读它。子域由「参数与子域」中的精确条件定义。

所有格点共同旋转自旋坐标轴是 $H_N$ 的一个幺正变换。在 `symmetricBilinear` 内，它把 $J$ 换成 $RJR^{\mathsf T}$，其中 $R$ 是旋转矩阵，把 $V$ 换成另一个无迹厄米的单点算符，下面各行的条件在这个变换下不变。若某个子域的一行给出标准形，一组参数属于该子域，当且仅当存在一个旋转把它化为这个标准形，且取值在最后一列允许的范围内。旋转把 $J$ 化为对角形。各行中 $X,Y,Z$ 是自旋 1 算符，$V_j$ 是同一个无迹厄米算符 $V$ 作用在格点 $j$ 上，最后一列没有限制时任取。基矢 $\lvert0\rangle,\lvert1\rangle,\lvert2\rangle$ 取自单点自由度目录。子域 `nonsymmetricExchange` 和 `symmetricMultipolar` 没有单一的常用形式，它们的行只给出名称。

| 子域 ID | 名称 | 标准形 | 参数取值 |
| --- | --- | --- | --- |
| `nonsymmetricExchange` | 随键方向反转而改变的耦合 | 无 | 无 |
| `symmetricMultipolar` | 含四极项的反射对称耦合 | 无 | 无 |
| `symmetricBilinear` | 偶极交换加单点势 | $H_N=\sum_j\bigl(J_xX_jX_{j+1}+J_yY_jY_{j+1}+J_zZ_jZ_{j+1}+V_j\bigr)$ | $J_x,J_y,J_z$ 任取实数 |
| ↳ `freeSpins` | 相互独立的格点 | $H_N=\sum_jV_j$ | $V$ 任取 |
| ↳ `rankOneCommonProjector` | Ising 型交换，有守恒的局域扇区 | $H_N=\sum_j\bigl(J\,Z_jZ_{j+1}+V_j\bigr)$ | $J\ne0$，且 $\lvert0\rangle,\lvert1\rangle,\lvert2\rangle$ 中有一个是 $V$ 的本征矢 |
| ↳ `rankOneNoCommonProjector` | Ising 型交换，没有守恒的局域扇区 | $H_N=\sum_j\bigl(J\,Z_jZ_{j+1}+V_j\bigr)$ | $J\ne0$，且 $\lvert0\rangle,\lvert1\rangle,\lvert2\rangle$ 都不是 $V$ 的本征矢 |
| ↳ `rankTwoEqualMagnitude` | XY 型交换，两个强度大小相等 | $H_N=\sum_j\bigl(J_xX_jX_{j+1}+J_yY_jY_{j+1}+V_j\bigr)$ | $J_x\ne0$，$J_y=\pm J_x$ |
| ↳ `rankTwoUnequalMagnitude` | XY 型交换，两个强度大小不等 | $H_N=\sum_j\bigl(J_xX_jX_{j+1}+J_yY_jY_{j+1}+V_j\bigr)$ | $J_x\ne0$，$J_y\ne0$，$J_x^2\ne J_y^2$ |
| ↳ `rankThree` | 满秩偶极交换 | $H_N=\sum_j\bigl(J_xX_jX_{j+1}+J_yY_jY_{j+1}+J_zZ_jZ_{j+1}+V_j\bigr)$ | $J_x,J_y,J_z$ 都不为零 |

## 等价关系与相关模型

带单离子各向异性的自旋 1 XXZ 链在 $B$ 中取 $J=\operatorname{diag}(p,p,q)$、$v_5=D/3$，其余 $v_a=0$。在此 Hamiltonian 上加 $(2ND/3)I$ 即得到采用未平移单点项 $DZ^2$ 的约定。

## 来源与依据

Akihiro Hokkyo 在 `Hokkyo2025` 第 II.1 节式 (2)–(3) 中将具有无迹因子的两格点相互作用与单点项分开。这里取两项均匀且厄米、单点维数为三，并用上述八个算符固定实坐标。参数域的划分采用该坐标下的偶极矩和四极矩分块。[式 (2)–(3)](https://arxiv.org/html/2501.18400v3#S2.SS1)

### 边界 `periodic`

在 `Hokkyo2025` 的式 (3) 中，周期求和使用格点 $1,\ldots,N$。这里将其重标为 $0,\ldots,N-1$，保留各项的正号与整体因子一。本模型允许所有 $N\ge2$。

### 边界 `openFree`

自由开边界沿用相同的局域算符，切去闭合键，并保留两个端点的单点势。这一约定也确定了单格点链的 Hamiltonian。

## Lean 对应

[模型声明](../../Lean4QIntegrability/Models/SpinOneNearestNeighbor/Basic.lean)。`Parameters.K` 和 `Parameters.v` 分别以实数存储 64 个键系数和八个势系数。`generator` 从零开始编号，按上文八个偶极和四极算符的顺序排列。`bondDensity` 的行指标作用于张量积的第一个格点，列指标作用于第二个格点。每个格点上加一次 `potential`。

### 边界 `openFree`

`SpinOneNearestNeighbor.openFree` 的允许尺寸恰为 $N\ge1$。有向键的起点 $j$ 必须满足 $j+2\le N$。两端都保留完整的单点势。$N=1$ 时仅有的格点上计入一次单点势，没有键。

### 边界 `periodic`

`SpinOneNearestNeighbor.periodic` 的允许尺寸恰为 $N\ge2$，单点维数为三。周期平移求和在两格点时包括两个取向，在每个允许链长上均包括闭合键。

### 参数子域

`freeSpins` 要求 $K=0$。在 $B$ 下只有偶极块可能非零，秩为零又使该块为零。单点势不受限制。

`rankOneCommonProjector` 将交换写成 $K=c n n^{\mathsf T}$，其中 $c\ne0$ 为实数，实单位向量 $n$ 在末尾补五个零。这是对称秩一偶极块的谱分解，允许非零特征值取任一符号。算符 `axis` 即 $S^n$。不等于零和恒等算符的自伴幂等算符恰为非平凡正交投影，要求它与 `axis` 和 `potential` 都对易。
