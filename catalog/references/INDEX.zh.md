# 文献一览

[English](INDEX.md) | 中文

每次合并后，CI 运行 `python3 tasks/status.py --write`，根据文献库 [references.bib](references.bib) 以及引用它的表述和预期结果生成本页，请勿手工修改。它只供浏览，每篇文献列在引用它所用的键名之下。添加文献见[文献库](README.zh.md)，进度见[当前状态](../../STATUS.zh.md)。

## Brockmann 等 2013

`Brockmann2013` · Michael Brockmann、Andreas Klümper、Vadim Ohanyan. *Exact description of magnetoelectric effect in the spin-1/2 XXZ chain with Dzyaloshinskii–Moriya interaction*. Physical Review B 87, 054407 (2013). · [doi:10.1103/PhysRevB.87.054407](https://doi.org/10.1103/PhysRevB.87.054407) · [arXiv:1210.7693](https://arxiv.org/abs/1210.7693)

公式和定理的编号依据：arXiv v2。

引用它的预期结果：
- [`SpinHalfNearestNeighbor` × `chiralFullRankAxial` × `NoHigherLocalCharges`（`periodic`），式 (7)–(10)，轴向规范旋转](https://arxiv.org/html/1210.7693v2#S2)

## Chiba 2024

`Chiba2024` · Yuuya Chiba. *Proof of absence of local conserved quantities in the mixed-field Ising chain*. Physical Review B 109, 035123 (2024). · [doi:10.1103/PhysRevB.109.035123](https://doi.org/10.1103/PhysRevB.109.035123) · [arXiv:2307.16703](https://arxiv.org/abs/2307.16703)

公式和定理的编号依据：arXiv v3。

引用它的表述：[均匀最近邻自旋 1/2 链](../models/spin_half_nearest_neighbor.zh.md) · [无超出相互作用范围的局域守恒量](../criteria/no_higher_local_charges.zh.md)

引用它的预期结果：
- [`SpinHalfNearestNeighbor` × `isingMixed` × `NoHigherLocalCharges`（`openFree`），§ V.A, Eqs. (130)–(132)](https://arxiv.org/pdf/2307.16703v3#page=10)
- [`SpinHalfNearestNeighbor` × `isingMixed` × `LocalConservedQuantityHierarchy`（`openFree`），§ V.A, Eqs. (130)–(132)](https://arxiv.org/pdf/2307.16703v3#page=10)

## de Leeuw 等 2020

`deLeeuw2020` · Marius de Leeuw、Chiara Paletta、Anton Pribytok、Ana L. Retore、Paul Ryan. *Classifying nearest-neighbour interactions and deformations of AdS*. Physical Review Letters 125, 031604 (2020). · [doi:10.1103/PhysRevLett.125.031604](https://doi.org/10.1103/PhysRevLett.125.031604) · [arXiv:2003.04332](https://arxiv.org/abs/2003.04332)

公式和定理的编号依据：arXiv v2。

引用它的表述：[双参数正则 R 矩阵](../criteria/regular_two_parameter_r_matrix.zh.md)

## Fagotti 2017

`Fagotti2017` · Maurizio Fagotti. *Charges and currents in quantum spin chains: late-time dynamics and spontaneous currents*. Journal of Physics A: Mathematical and Theoretical 50, 034005 (2017). · [doi:10.1088/1751-8121/50/3/034005](https://doi.org/10.1088/1751-8121/50/3/034005) · [arXiv:1608.02869](https://arxiv.org/abs/1608.02869)

公式和定理的编号依据：arXiv v2。

引用它的预期结果：
- [`SpinHalfNearestNeighbor` × `chiralPlanarNormalField` × `LocalConservedQuantityHierarchy`（`periodic`），第 2.2.1 节，式 (2.20)–(2.21)](https://arxiv.org/pdf/1608.02869v2#page=8)
- [`SpinHalfNearestNeighbor` × `chiralPlanarNormalField` × `NoHigherLocalCharges`（`periodic`），第 2.2.1 节，式 (2.20)–(2.21)](https://arxiv.org/pdf/1608.02869v2#page=8)

## Fan 等 2026

`Fan2026` · Wen-Ming Fan、Kun Hao、Yang-Yang Chen、Xiao-Hui Wang、Kun Zhang、Vladimir Korepin. *Minimal nonintegrable models with three-site interactions*. arXiv:2602.07867 (2026). · [arXiv:2602.07867](https://arxiv.org/abs/2602.07867)

公式和定理的编号依据：arXiv v2。

引用它的表述：[广义 Reshetikhin 条件](../criteria/generalized_reshetikhin_condition.zh.md)

## Grabowski & Mathieu 1995

`Grabowski1995` · M. P. Grabowski、P. Mathieu. *Integrability test for spin chains*. Journal of Physics A: Mathematical and General 28, 4777–4798 (1995). · [doi:10.1088/0305-4470/28/17/013](https://doi.org/10.1088/0305-4470/28/17/013) · [arXiv:hep-th/9412039](https://arxiv.org/abs/hep-th/9412039)

公式和定理的编号依据：arXiv v1。

引用它的表述：[确切范围为三的局域守恒量](../criteria/three_local_conserved_quantity.zh.md)

## Grabowski & Mathieu 1996

`Grabowski1996` · M. P. Grabowski、P. Mathieu. *The structure of conserved charges in open spin chains*. Journal of Physics A: Mathematical and General 29, 7635–7650 (1996). · [doi:10.1088/0305-4470/29/23/024](https://doi.org/10.1088/0305-4470/29/23/024) · [arXiv:hep-th/9604079](https://arxiv.org/abs/hep-th/9604079)

公式和定理的编号依据：arXiv v2。

引用它的表述：[对易局域守恒量层级](../criteria/local_conserved_quantity_hierarchy.zh.md)

引用它的预期结果：
- [`XXZ` × `zeroField` × `NoHigherLocalCharges`（`openFree`）](https://doi.org/10.1088/0305-4470/29/23/024)

## Hokkyo 2025

`Hokkyo2025` · Akihiro Hokkyo. *Rigorous Test for Quantum Integrability and Nonintegrability*. arXiv:2501.18400 (2025). · [arXiv:2501.18400](https://arxiv.org/abs/2501.18400)

公式和定理的编号依据：arXiv v3。

引用它的表述：[均匀最近邻自旋 1/2 链](../models/spin_half_nearest_neighbor.zh.md) · [均匀最近邻自旋 1 链](../models/spin_one_nearest_neighbor.zh.md) · [XXZ 链](../models/xxz.zh.md) · [广义 Reshetikhin 条件](../criteria/generalized_reshetikhin_condition.zh.md) · [Hokkyo 不可积性判据](../criteria/hokkyo_nonintegrability.zh.md)

引用它的预期结果：
- [`SpinHalfNearestNeighbor` × `chiralFullRankNonaxial` × `NoHigherLocalCharges`（`periodic`），第 II.2 节定理 1 和 2](https://arxiv.org/html/2501.18400v3#S2.SS2)
- [`SpinHalfNearestNeighbor` × `chiralFullRankNonaxial` × `LocalConservedQuantityHierarchy`（`periodic`），第 II.2 节定理 1 和 2](https://arxiv.org/html/2501.18400v3#S2.SS2)
- [`SpinHalfNearestNeighbor` × `rankTwoDifferentKernels` × `NoHigherLocalCharges`（`periodic`），第 II.2 节定理 1 和 2](https://arxiv.org/html/2501.18400v3#S2)
- [`SpinHalfNearestNeighbor` × `rankTwoDifferentKernels` × `LocalConservedQuantityHierarchy`（`periodic`），第 II.2 节定理 1 和 2](https://arxiv.org/html/2501.18400v3#S2)

## Hokkyo 2026

`Hokkyo2026` · Akihiro Hokkyo. *Integrability from a single conservation law in quantum spin chains*. Physical Review B 114, 055108 (2026). · [doi:10.1103/y66t-t8zw](https://doi.org/10.1103/y66t-t8zw) · [arXiv:2508.20713](https://arxiv.org/abs/2508.20713)

公式和定理的编号依据：arXiv v5。

引用它的表述：[广义 Reshetikhin 条件](../criteria/generalized_reshetikhin_condition.zh.md) · [参数化 Reshetikhin 条件](../criteria/parametrized_reshetikhin_condition.zh.md) · [确切范围为三的局域守恒量](../criteria/three_local_conserved_quantity.zh.md)

引用它的预期结果：
- [`SpinHalfNearestNeighbor` × `chiralFullRankAxial` × `LocalConservedQuantityHierarchy`（`periodic`），第 II 节定理 1 和推论 2](https://arxiv.org/html/2508.20713v5#S2)

## Kitanine 等 2007

`Kitanine2007` · N. Kitanine、K. K. Kozlowski、J. M. Maillet、G. Niccoli、N. A. Slavnov、V. Terras. *Correlation functions of the open XXZ chain I*. Journal of Statistical Mechanics: Theory and Experiment 2007, P10009 (2007). · [doi:10.1088/1742-5468/2007/10/P10009](https://doi.org/10.1088/1742-5468/2007/10/P10009) · [arXiv:0707.1995](https://arxiv.org/abs/0707.1995)

公式和定理的编号依据：arXiv v1。

引用它的表述：[XXZ 链](../models/xxz.zh.md)

## Kulish & Sklyanin 1982

`Kulish1982` · P. P. Kulish、E. K. Sklyanin. *Quantum spectral transform method. Recent developments*. Integrable Quantum Field Theories (1982). · [doi:10.1007/3-540-11190-5_8](https://doi.org/10.1007/3-540-11190-5_8)

公式和定理的编号依据：正式发表版。

引用它的表述：[Reshetikhin 条件](../criteria/reshetikhin_condition.zh.md)

## Links 等 2001

`Links2001` · Jon Links、Huan-Qiang Zhou、Ross H. McKenzie、Mark D. Gould. *Ladder operator for the one-dimensional Hubbard model*. Physical Review Letters 86, 5096–5099 (2001). · [doi:10.1103/PhysRevLett.86.5096](https://doi.org/10.1103/PhysRevLett.86.5096) · [arXiv:cond-mat/0011368](https://arxiv.org/abs/cond-mat/0011368)

公式和定理的编号依据：arXiv v2。

引用它的表述：[参数化 Reshetikhin 条件](../criteria/parametrized_reshetikhin_condition.zh.md) · [双参数正则 R 矩阵](../criteria/regular_two_parameter_r_matrix.zh.md)

## Nozawa & Fukai 2020

`Nozawa2020` · Yuji Nozawa、Kouhei Fukai. *Explicit Construction of Local Conserved Quantities in the XYZ Spin-1/2 Chain*. Physical Review Letters 125, 090602 (2020). · [doi:10.1103/PhysRevLett.125.090602](https://doi.org/10.1103/PhysRevLett.125.090602) · [arXiv:2003.02856](https://arxiv.org/abs/2003.02856)

公式和定理的编号依据：arXiv v3。

引用它的表述：[XXZ 链](../models/xxz.zh.md)

引用它的预期结果：
- [`SpinHalfNearestNeighbor` × `xxx` × `LocalConservedQuantityHierarchy`（`periodic`），式 (15)–(20) 及关于 XXZ 链磁场的讨论](https://arxiv.org/html/2003.02856v3)
- [`SpinHalfNearestNeighbor` × `xxzAxialField` × `LocalConservedQuantityHierarchy`（`periodic`），式 (15)–(20) 及关于 XXZ 链磁场的讨论](https://arxiv.org/html/2003.02856v3)
- [`SpinHalfNearestNeighbor` × `xyzZeroField` × `LocalConservedQuantityHierarchy`（`periodic`），式 (15)–(20)](https://arxiv.org/html/2003.02856v3)

## Sanatani 等 2026

`Sanatani2026` · Mizuki Sanatani、Naoto Shiraishi、Fuga Ishii. *A Simple Necessary and Sufficient Condition for Yang--Baxter Integrability*. arXiv:2607.29660 (2026). · [arXiv:2607.29660](https://arxiv.org/abs/2607.29660)

公式和定理的编号依据：arXiv v2。

引用它的表述：[Reshetikhin 条件](../criteria/reshetikhin_condition.zh.md)

## Sanatani 等 2026a

`Sanatani2026a` · Mizuki Sanatani、Yuuya Chiba、Naoto Shiraishi. *Complete classification of integrability and nonintegrability for spin-$1/2$ chain with symmetric nearest-neighbor interaction*. Physical Review Research 8, 033240 (2026). · [doi:10.1103/k8xr-brs7](https://doi.org/10.1103/k8xr-brs7) · [arXiv:2411.02162](https://arxiv.org/abs/2411.02162)

公式和定理的编号依据：arXiv v1。

引用它的表述：[均匀最近邻自旋 1/2 链](../models/spin_half_nearest_neighbor.zh.md)

## Sanatani 等 2026b

`Sanatani2026b` · Mizuki Sanatani、Yuuya Chiba、Naoto Shiraishi. *Proof of the absence of local conserved quantities in general spin-$1/2$ chains with symmetric nearest-neighbor interaction*. Physical Review B 114, 094437 (2026). · [doi:10.1103/8l6f-z1jm](https://doi.org/10.1103/8l6f-z1jm) · [arXiv:2411.02163](https://arxiv.org/abs/2411.02163)

公式和定理的编号依据：arXiv v1。

引用它的表述：[均匀最近邻自旋 1/2 链](../models/spin_half_nearest_neighbor.zh.md) · [对易局域守恒量层级](../criteria/local_conserved_quantity_hierarchy.zh.md) · [无超出相互作用范围的局域守恒量](../criteria/no_higher_local_charges.zh.md)

引用它的预期结果：
- [`SpinHalfNearestNeighbor` × `isingTransverse` × `LocalConservedQuantityHierarchy`（`periodic`），第 II 节定理 1 后的讨论及第 III 节表 1](https://arxiv.org/html/2411.02163v1#S3)
- [`SpinHalfNearestNeighbor` × `isingMixed` × `NoHigherLocalCharges`（`periodic`），第 II 节定理 1 和第 V.4 节](https://arxiv.org/html/2411.02163v1#S2)
- [`SpinHalfNearestNeighbor` × `isingMixed` × `LocalConservedQuantityHierarchy`（`periodic`），第 II 节定理 1 和第 V.4 节](https://arxiv.org/html/2411.02163v1#S2)
- [`SpinHalfNearestNeighbor` × `xyNormalField` × `LocalConservedQuantityHierarchy`（`periodic`），第 II 节定理 1 后的讨论及第 III 节表 1](https://arxiv.org/html/2411.02163v1#S3)
- [`SpinHalfNearestNeighbor` × `xyInPlaneComponent` × `NoHigherLocalCharges`（`periodic`），第 II 节定理 1 和第 V.5 节](https://arxiv.org/html/2411.02163v1#S2)
- [`SpinHalfNearestNeighbor` × `xyInPlaneComponent` × `LocalConservedQuantityHierarchy`（`periodic`），第 II 节定理 1 和第 V.5 节](https://arxiv.org/html/2411.02163v1#S2)
- [`SpinHalfNearestNeighbor` × `xxzOffAxisField` × `NoHigherLocalCharges`（`periodic`），第 II 节定理 1 和第 V.6 节](https://arxiv.org/html/2411.02163v1#S2)
- [`SpinHalfNearestNeighbor` × `xxzOffAxisField` × `LocalConservedQuantityHierarchy`（`periodic`），第 II 节定理 1 和第 V.6 节](https://arxiv.org/html/2411.02163v1#S2)
- [`SpinHalfNearestNeighbor` × `xyzNonzeroField` × `NoHigherLocalCharges`（`periodic`），第 II 节定理 1 和第 V.6 节](https://arxiv.org/html/2411.02163v1#S2)
- [`SpinHalfNearestNeighbor` × `xyzNonzeroField` × `LocalConservedQuantityHierarchy`（`periodic`），第 II 节定理 1 和第 V.6 节](https://arxiv.org/html/2411.02163v1#S2)

## Shiraishi & Sanatani 2026

`Shiraishi2026` · Naoto Shiraishi、Mizuki Sanatani. *Dichotomy theorem separating complete integrability and nonintegrability of isotropic spin chains*. Physical Review B 113, L241111 (2026). · [doi:10.1103/lcn4-tbcm](https://doi.org/10.1103/lcn4-tbcm) · [arXiv:2504.14315](https://arxiv.org/abs/2504.14315)

公式和定理的编号依据：arXiv v4。

引用它的表述：[无超出相互作用范围的局域守恒量](../criteria/no_higher_local_charges.zh.md) · [确切范围为三的局域守恒量](../criteria/three_local_conserved_quantity.zh.md)

## Žnidarič 等 2008

`Znidaric2008` · Marko Žnidarič、Tomaž Prosen、Peter Prelovšek. *Many-body localization in the Heisenberg XXZ magnet in a random field*. Physical Review B 77, 064426 (2008). · [doi:10.1103/PhysRevB.77.064426](https://doi.org/10.1103/PhysRevB.77.064426) · [arXiv:0706.2539](https://arxiv.org/abs/0706.2539)

公式和定理的编号依据：arXiv v2。

引用它的表述：[XXZ 链](../models/xxz.zh.md)
