# Literature overview

English | [中文](INDEX.zh.md)

After each merge, CI runs `python3 tasks/status.py --write` to generate this page from the literature library [references.bib](references.bib) and from the specifications and expected results that cite it. It is for browsing only. Each work is listed under the key that cites it. To add a work, see [The literature library](README.md). Progress is tracked in [Current status](../../STATUS.md).

## Brockmann et al. 2013

`Brockmann2013` · Michael Brockmann, Andreas Klümper and Vadim Ohanyan. *Exact description of magnetoelectric effect in the spin-1/2 XXZ chain with Dzyaloshinskii–Moriya interaction*. Physical Review B 87, 054407 (2013). · [doi:10.1103/PhysRevB.87.054407](https://doi.org/10.1103/PhysRevB.87.054407) · [arXiv:1210.7693](https://arxiv.org/abs/1210.7693)

Formulas and theorems are numbered as in: arXiv v2.

Expected results:
- [`SpinHalfNearestNeighbor` × `chiralFullRankAxial` × `NoHigherLocalCharges` (`periodic`), Eqs. (7)–(10), axial gauge rotation](https://arxiv.org/html/1210.7693v2#S2)

## Chiba 2024

`Chiba2024` · Yuuya Chiba. *Proof of absence of local conserved quantities in the mixed-field Ising chain*. Physical Review B 109, 035123 (2024). · [doi:10.1103/PhysRevB.109.035123](https://doi.org/10.1103/PhysRevB.109.035123) · [arXiv:2307.16703](https://arxiv.org/abs/2307.16703)

Formulas and theorems are numbered as in: arXiv v3.

Cited by: [Uniform nearest-neighbor spin-1/2 chain](../models/spin_half_nearest_neighbor.md) · [Absence of local conserved quantities beyond the interaction range](../criteria/no_higher_local_charges.md)

Expected results:
- [`SpinHalfNearestNeighbor` × `isingMixed` × `NoHigherLocalCharges` (`openFree`), § V.A, Eqs. (130)–(132)](https://arxiv.org/pdf/2307.16703v3#page=10)
- [`SpinHalfNearestNeighbor` × `isingMixed` × `LocalConservedQuantityHierarchy` (`openFree`), § V.A, Eqs. (130)–(132)](https://arxiv.org/pdf/2307.16703v3#page=10)

## de Leeuw et al. 2020

`deLeeuw2020` · Marius de Leeuw, Chiara Paletta, Anton Pribytok, Ana L. Retore and Paul Ryan. *Classifying nearest-neighbour interactions and deformations of AdS*. Physical Review Letters 125, 031604 (2020). · [doi:10.1103/PhysRevLett.125.031604](https://doi.org/10.1103/PhysRevLett.125.031604) · [arXiv:2003.04332](https://arxiv.org/abs/2003.04332)

Formulas and theorems are numbered as in: arXiv v2.

Cited by: [Regular two-parameter R-matrix](../criteria/regular_two_parameter_r_matrix.md)

## Fagotti 2017

`Fagotti2017` · Maurizio Fagotti. *Charges and currents in quantum spin chains: late-time dynamics and spontaneous currents*. Journal of Physics A: Mathematical and Theoretical 50, 034005 (2017). · [doi:10.1088/1751-8121/50/3/034005](https://doi.org/10.1088/1751-8121/50/3/034005) · [arXiv:1608.02869](https://arxiv.org/abs/1608.02869)

Formulas and theorems are numbered as in: arXiv v2.

Expected results:
- [`SpinHalfNearestNeighbor` × `chiralPlanarNormalField` × `LocalConservedQuantityHierarchy` (`periodic`), § 2.2.1, Eqs. (2.20)–(2.21)](https://arxiv.org/pdf/1608.02869v2#page=8)
- [`SpinHalfNearestNeighbor` × `chiralPlanarNormalField` × `NoHigherLocalCharges` (`periodic`), § 2.2.1, Eqs. (2.20)–(2.21)](https://arxiv.org/pdf/1608.02869v2#page=8)

## Fan et al. 2026

`Fan2026` · Wen-Ming Fan, Kun Hao, Yang-Yang Chen, Xiao-Hui Wang, Kun Zhang and Vladimir Korepin. *Minimal nonintegrable models with three-site interactions*. arXiv:2602.07867 (2026). · [arXiv:2602.07867](https://arxiv.org/abs/2602.07867)

Formulas and theorems are numbered as in: arXiv v2.

Cited by: [Generalized Reshetikhin condition](../criteria/generalized_reshetikhin_condition.md)

## Grabowski & Mathieu 1995

`Grabowski1995` · M. P. Grabowski and P. Mathieu. *Integrability test for spin chains*. Journal of Physics A: Mathematical and General 28, 4777–4798 (1995). · [doi:10.1088/0305-4470/28/17/013](https://doi.org/10.1088/0305-4470/28/17/013) · [arXiv:hep-th/9412039](https://arxiv.org/abs/hep-th/9412039)

Formulas and theorems are numbered as in: arXiv v1.

Cited by: [Conserved quantity of exact range three](../criteria/three_local_conserved_quantity.md)

## Grabowski & Mathieu 1996

`Grabowski1996` · M. P. Grabowski and P. Mathieu. *The structure of conserved charges in open spin chains*. Journal of Physics A: Mathematical and General 29, 7635–7650 (1996). · [doi:10.1088/0305-4470/29/23/024](https://doi.org/10.1088/0305-4470/29/23/024) · [arXiv:hep-th/9604079](https://arxiv.org/abs/hep-th/9604079)

Formulas and theorems are numbered as in: arXiv v2.

Cited by: [Hierarchy of commuting local conserved quantities](../criteria/local_conserved_quantity_hierarchy.md)

Expected results:
- [`XXZ` × `zeroField` × `NoHigherLocalCharges` (`openFree`)](https://doi.org/10.1088/0305-4470/29/23/024)

## Hokkyo 2025

`Hokkyo2025` · Akihiro Hokkyo. *Rigorous Test for Quantum Integrability and Nonintegrability*. arXiv:2501.18400 (2025). · [arXiv:2501.18400](https://arxiv.org/abs/2501.18400)

Formulas and theorems are numbered as in: arXiv v3.

Cited by: [Uniform nearest-neighbor spin-1/2 chain](../models/spin_half_nearest_neighbor.md) · [Uniform nearest-neighbor spin-1 chain](../models/spin_one_nearest_neighbor.md) · [XXZ chain](../models/xxz.md) · [Generalized Reshetikhin condition](../criteria/generalized_reshetikhin_condition.md) · [Hokkyo nonintegrability criterion](../criteria/hokkyo_nonintegrability.md)

Expected results:
- [`SpinHalfNearestNeighbor` × `chiralFullRankNonaxial` × `NoHigherLocalCharges` (`periodic`), § II.2, Theorems 1 and 2](https://arxiv.org/html/2501.18400v3#S2.SS2)
- [`SpinHalfNearestNeighbor` × `chiralFullRankNonaxial` × `LocalConservedQuantityHierarchy` (`periodic`), § II.2, Theorems 1 and 2](https://arxiv.org/html/2501.18400v3#S2.SS2)
- [`SpinHalfNearestNeighbor` × `rankTwoDifferentKernels` × `NoHigherLocalCharges` (`periodic`), § II.2, Theorems 1 and 2](https://arxiv.org/html/2501.18400v3#S2)
- [`SpinHalfNearestNeighbor` × `rankTwoDifferentKernels` × `LocalConservedQuantityHierarchy` (`periodic`), § II.2, Theorems 1 and 2](https://arxiv.org/html/2501.18400v3#S2)

## Hokkyo 2026

`Hokkyo2026` · Akihiro Hokkyo. *Integrability from a single conservation law in quantum spin chains*. Physical Review B 114, 055108 (2026). · [doi:10.1103/y66t-t8zw](https://doi.org/10.1103/y66t-t8zw) · [arXiv:2508.20713](https://arxiv.org/abs/2508.20713)

Formulas and theorems are numbered as in: arXiv v5.

Cited by: [Generalized Reshetikhin condition](../criteria/generalized_reshetikhin_condition.md) · [Parametrized Reshetikhin condition](../criteria/parametrized_reshetikhin_condition.md) · [Conserved quantity of exact range three](../criteria/three_local_conserved_quantity.md)

Expected results:
- [`SpinHalfNearestNeighbor` × `chiralFullRankAxial` × `LocalConservedQuantityHierarchy` (`periodic`), § II, Theorem 1 and Corollary 2](https://arxiv.org/html/2508.20713v5#S2)

## Kitanine et al. 2007

`Kitanine2007` · N. Kitanine, K. K. Kozlowski, J. M. Maillet, G. Niccoli, N. A. Slavnov and V. Terras. *Correlation functions of the open XXZ chain I*. Journal of Statistical Mechanics: Theory and Experiment 2007, P10009 (2007). · [doi:10.1088/1742-5468/2007/10/P10009](https://doi.org/10.1088/1742-5468/2007/10/P10009) · [arXiv:0707.1995](https://arxiv.org/abs/0707.1995)

Formulas and theorems are numbered as in: arXiv v1.

Cited by: [XXZ chain](../models/xxz.md)

## Kulish & Sklyanin 1982

`Kulish1982` · P. P. Kulish and E. K. Sklyanin. *Quantum spectral transform method. Recent developments*. Integrable Quantum Field Theories (1982). · [doi:10.1007/3-540-11190-5_8](https://doi.org/10.1007/3-540-11190-5_8)

Formulas and theorems are numbered as in: published.

Cited by: [Reshetikhin condition](../criteria/reshetikhin_condition.md)

## Links et al. 2001

`Links2001` · Jon Links, Huan-Qiang Zhou, Ross H. McKenzie and Mark D. Gould. *Ladder operator for the one-dimensional Hubbard model*. Physical Review Letters 86, 5096–5099 (2001). · [doi:10.1103/PhysRevLett.86.5096](https://doi.org/10.1103/PhysRevLett.86.5096) · [arXiv:cond-mat/0011368](https://arxiv.org/abs/cond-mat/0011368)

Formulas and theorems are numbered as in: arXiv v2.

Cited by: [Parametrized Reshetikhin condition](../criteria/parametrized_reshetikhin_condition.md) · [Regular two-parameter R-matrix](../criteria/regular_two_parameter_r_matrix.md)

## Nozawa & Fukai 2020

`Nozawa2020` · Yuji Nozawa and Kouhei Fukai. *Explicit Construction of Local Conserved Quantities in the XYZ Spin-1/2 Chain*. Physical Review Letters 125, 090602 (2020). · [doi:10.1103/PhysRevLett.125.090602](https://doi.org/10.1103/PhysRevLett.125.090602) · [arXiv:2003.02856](https://arxiv.org/abs/2003.02856)

Formulas and theorems are numbered as in: arXiv v3.

Cited by: [XXZ chain](../models/xxz.md)

Expected results:
- [`SpinHalfNearestNeighbor` × `xxx` × `LocalConservedQuantityHierarchy` (`periodic`), Eqs. (15)–(20) and the discussion of the XXZ magnetic field](https://arxiv.org/html/2003.02856v3)
- [`SpinHalfNearestNeighbor` × `xxzAxialField` × `LocalConservedQuantityHierarchy` (`periodic`), Eqs. (15)–(20) and the discussion of the XXZ magnetic field](https://arxiv.org/html/2003.02856v3)
- [`SpinHalfNearestNeighbor` × `xyzZeroField` × `LocalConservedQuantityHierarchy` (`periodic`), Eqs. (15)–(20)](https://arxiv.org/html/2003.02856v3)

## Sanatani et al. 2026

`Sanatani2026` · Mizuki Sanatani, Naoto Shiraishi and Fuga Ishii. *A Simple Necessary and Sufficient Condition for Yang--Baxter Integrability*. arXiv:2607.29660 (2026). · [arXiv:2607.29660](https://arxiv.org/abs/2607.29660)

Formulas and theorems are numbered as in: arXiv v2.

Cited by: [Reshetikhin condition](../criteria/reshetikhin_condition.md)

## Sanatani et al. 2026a

`Sanatani2026a` · Mizuki Sanatani, Yuuya Chiba and Naoto Shiraishi. *Complete classification of integrability and nonintegrability for spin-$1/2$ chain with symmetric nearest-neighbor interaction*. Physical Review Research 8, 033240 (2026). · [doi:10.1103/k8xr-brs7](https://doi.org/10.1103/k8xr-brs7) · [arXiv:2411.02162](https://arxiv.org/abs/2411.02162)

Formulas and theorems are numbered as in: arXiv v1.

Cited by: [Uniform nearest-neighbor spin-1/2 chain](../models/spin_half_nearest_neighbor.md)

## Sanatani et al. 2026b

`Sanatani2026b` · Mizuki Sanatani, Yuuya Chiba and Naoto Shiraishi. *Proof of the absence of local conserved quantities in general spin-$1/2$ chains with symmetric nearest-neighbor interaction*. Physical Review B 114, 094437 (2026). · [doi:10.1103/8l6f-z1jm](https://doi.org/10.1103/8l6f-z1jm) · [arXiv:2411.02163](https://arxiv.org/abs/2411.02163)

Formulas and theorems are numbered as in: arXiv v1.

Cited by: [Uniform nearest-neighbor spin-1/2 chain](../models/spin_half_nearest_neighbor.md) · [Hierarchy of commuting local conserved quantities](../criteria/local_conserved_quantity_hierarchy.md) · [Absence of local conserved quantities beyond the interaction range](../criteria/no_higher_local_charges.md)

Expected results:
- [`SpinHalfNearestNeighbor` × `isingTransverse` × `LocalConservedQuantityHierarchy` (`periodic`), § II after Theorem 1 and § III, Table 1](https://arxiv.org/html/2411.02163v1#S3)
- [`SpinHalfNearestNeighbor` × `isingMixed` × `NoHigherLocalCharges` (`periodic`), § II, Theorem 1 and § V.4](https://arxiv.org/html/2411.02163v1#S2)
- [`SpinHalfNearestNeighbor` × `isingMixed` × `LocalConservedQuantityHierarchy` (`periodic`), § II, Theorem 1 and § V.4](https://arxiv.org/html/2411.02163v1#S2)
- [`SpinHalfNearestNeighbor` × `xyNormalField` × `LocalConservedQuantityHierarchy` (`periodic`), § II after Theorem 1 and § III, Table 1](https://arxiv.org/html/2411.02163v1#S3)
- [`SpinHalfNearestNeighbor` × `xyInPlaneComponent` × `NoHigherLocalCharges` (`periodic`), § II, Theorem 1 and § V.5](https://arxiv.org/html/2411.02163v1#S2)
- [`SpinHalfNearestNeighbor` × `xyInPlaneComponent` × `LocalConservedQuantityHierarchy` (`periodic`), § II, Theorem 1 and § V.5](https://arxiv.org/html/2411.02163v1#S2)
- [`SpinHalfNearestNeighbor` × `xxzOffAxisField` × `NoHigherLocalCharges` (`periodic`), § II, Theorem 1 and § V.6](https://arxiv.org/html/2411.02163v1#S2)
- [`SpinHalfNearestNeighbor` × `xxzOffAxisField` × `LocalConservedQuantityHierarchy` (`periodic`), § II, Theorem 1 and § V.6](https://arxiv.org/html/2411.02163v1#S2)
- [`SpinHalfNearestNeighbor` × `xyzNonzeroField` × `NoHigherLocalCharges` (`periodic`), § II, Theorem 1 and § V.6](https://arxiv.org/html/2411.02163v1#S2)
- [`SpinHalfNearestNeighbor` × `xyzNonzeroField` × `LocalConservedQuantityHierarchy` (`periodic`), § II, Theorem 1 and § V.6](https://arxiv.org/html/2411.02163v1#S2)

## Shiraishi & Sanatani 2026

`Shiraishi2026` · Naoto Shiraishi and Mizuki Sanatani. *Dichotomy theorem separating complete integrability and nonintegrability of isotropic spin chains*. Physical Review B 113, L241111 (2026). · [doi:10.1103/lcn4-tbcm](https://doi.org/10.1103/lcn4-tbcm) · [arXiv:2504.14315](https://arxiv.org/abs/2504.14315)

Formulas and theorems are numbered as in: arXiv v4.

Cited by: [Absence of local conserved quantities beyond the interaction range](../criteria/no_higher_local_charges.md) · [Conserved quantity of exact range three](../criteria/three_local_conserved_quantity.md)

## Žnidarič et al. 2008

`Znidaric2008` · Marko Žnidarič, Tomaž Prosen and Peter Prelovšek. *Many-body localization in the Heisenberg XXZ magnet in a random field*. Physical Review B 77, 064426 (2008). · [doi:10.1103/PhysRevB.77.064426](https://doi.org/10.1103/PhysRevB.77.064426) · [arXiv:0706.2539](https://arxiv.org/abs/0706.2539)

Formulas and theorems are numbered as in: arXiv v2.

Cited by: [XXZ chain](../models/xxz.md)
