# Uniform nearest-neighbor spin-1/2 chain

English | [中文](spin_half_nearest_neighbor.zh.md)

Stable ID: `SpinHalfNearestNeighbor`. A spin-1/2 chain with an arbitrary real exchange matrix on oriented nearest-neighbor bonds and a uniform magnetic field.

## Hamiltonian

$$
H_N=\sum_j\left(
  \sum_{\alpha,\beta\in\{x,y,z\}} J_{\alpha\beta}\,\sigma_j^\alpha\sigma_{j+1}^\beta
  +\sum_{\alpha\in\{x,y,z\}} b_\alpha\,\sigma_j^\alpha
\right).
$$

| Setting | Value |
| --- | --- |
| On-site degrees of freedom | `spinHalf` |
| Boundary | `periodic`, `openFree` |
| Physical constraint | None |
| Interaction range | 2 consecutive sites |
| Allowed sizes | `periodic` $N\ge2$, `openFree` $N\ge1$ |

The physical space is $\mathcal H_N=(\mathbb C^2)^{\otimes N}$. The operators $(\sigma^x,\sigma^y,\sigma^z)=(X,Y,Z)$ are the Pauli matrices of `spinHalf` in the [on-site catalog](../sites.md). On a bond directed from $j$ to $k$, the row of $J$ selects the operator at $j$ and the column selects the operator at $k$. Write

$$
B_{j,k}(J)=\sum_{\alpha,\beta}J_{\alpha\beta}\,\sigma_j^\alpha\sigma_k^\beta,
\qquad F_j(\mathbf b)=\sum_\alpha b_\alpha\,\sigma_j^\alpha.
$$

The formula fixes the additive scalar at zero. Each bond joins distinct sites at every allowed size, so its two Pauli factors commute and real coefficients give a self-adjoint $H_N$.

### Boundary `periodic`

Under `periodic` in the [boundary catalog](../boundaries.md), the closing bond points from $N-1$ to $0$. The sum is

$$
H_N=\sum_{j=0}^{N-1}B_{j,(j+1)\bmod N}(J)+\sum_{j=0}^{N-1}F_j(\mathbf b).
$$

At $N=2$ the two directed bonds together give $B_{0,1}(J+J^{\mathsf T})$, so the antisymmetric part cancels. The minimum size is two because at $N=1$ the product rule would place both factors on one site and could give $XY=iZ$ for a real coupling.

### Boundary `openFree`

Under `openFree` in the [boundary catalog](../boundaries.md), the bonds point from left to right. Each end site carries the full on-site field. The sum is

$$
H_N=\sum_{j=0}^{N-2}B_{j,j+1}(J)+\sum_{j=0}^{N-1}F_j(\mathbf b).
$$

At $N=2$ the exchange term is $B_{0,1}(J)$ once. At $N=1$ the bond sum is empty and $H_1=F_0(\mathbf b)$.

## Parameters and subdomains

The full parameter space is $\theta=(J,\mathbf b)\in\mathbb R^{3\times3}\times\mathbb R^3$. All twelve real coefficients are independent.

| Parameter | Physical meaning | Domain | Dependence on site or size |
| --- | --- | --- | --- |
| $J$ | Oriented exchange matrix, in axis order $x,y,z$ | $\mathbb R^{3\times3}$ | One matrix for all bonds and sizes |
| $\mathbf b$ | Magnetic field in the same axes | $\mathbb R^3$ | One vector for all sites and sizes |

For a reconstruction, the JSON object `parameters` has exactly two keys, `J` and `b`. Supply `J` as three rows of three real JSON numbers each. Both row and column indices follow the axis order $x,y,z$. Supply `b` as three real JSON numbers in an array in the same axis order. These array dimensions count spin axes at every chain length, including $N=3$. Each input supplies all twelve coefficients explicitly, including zeros.

Write $S$ for $J=J^{\mathsf T}$ and $r=\operatorname{rank}J$. For symmetric $J$, let $d$ count its distinct eigenvalues, with their signs. At rank one, $L=\operatorname{im}J$ is the exchange axis. When $r=3$ and $d=2$, $L$ denotes the one-dimensional eigenspace of the simple eigenvalue. Orthogonality uses the Euclidean inner product. These definitions are invariant under a common rotation of the spin axes.

All subdomains are conditions on the input parameters and apply at every allowed size of either boundary. The first two rows split the full parameter space. The eleven rows beginning with `freeSpins` partition `symmetricExchange` and correspond one for one to Table 1 of `Sanatani2026a`.

| Subdomain ID | Exact condition | Motivation |
| --- | --- | --- |
| `symmetricExchange` | $S$ | Exchange invariant under bond reversal |
| `nonsymmetricExchange` | $J\ne J^{\mathsf T}$ | Exchange with a nonzero antisymmetric part |
| ↳ `chiralFullRankAxial` | $J\ne J^{\mathsf T},\quad\det J\ne0,\quad JJ^{\mathsf T}=J^{\mathsf T}J,\quad(J-J^{\mathsf T})\mathbf b=0$ | The six ↳ entries are children of `nonsymmetricExchange`. This full-rank row and the next partition its full-rank branch. Here the exchange is normal and the field lies along the antisymmetric axis, including zero field. |
| ↳ `chiralFullRankNonaxial` | $J\ne J^{\mathsf T},\quad\det J\ne0,\quad(JJ^{\mathsf T}\ne J^{\mathsf T}J\ \lor\ (J-J^{\mathsf T})\mathbf b\ne0)$ | Full-rank exchange that is nonnormal or has a field component perpendicular to the antisymmetric axis |
| ↳ `chiralPlanarNormalField` | $J\ne J^{\mathsf T},\quad\exists n\in\mathbb R^3\setminus\{0\},\quad Jn=J^{\mathsf T}n=0,\quad\mathbf b\in\mathbb R n$ | Exchange confined to a plane with a field normal to it, including zero field |
| ↳ `rankTwoDifferentKernels` | $\operatorname{rank}J=2,\quad\ker J\ne\ker J^{\mathsf T},\quad\mathbf b\in\mathbb R^3$ | Different right and left null lines, in any field. |
| ↳ `chiralRankOneInPlaneField` | $J\ne J^{\mathsf T},\quad\operatorname{rank}J=1,\quad(J\mathbf b\ne0\ \lor\ J^{\mathsf T}\mathbf b\ne0)$ | The field has nonzero projection onto the plane spanned by the two exchange directions. |
| ↳ `chiralRankTwoInPlaneField` | $J\ne J^{\mathsf T},\quad\operatorname{rank}J=2,\quad\ker J=\ker J^{\mathsf T},\quad J\mathbf b\ne0$ | The field has a nonzero component perpendicular to the common null line. |
| `freeSpins` | $J=0$ | Independent spins in any field |
| `isingLongitudinal` | $S,\ r=1,\ \mathbf b\in L$ | Ising exchange with longitudinal field, including zero field |
| `isingTransverse` | $S,\ r=1,\ \mathbf b\in L^\perp,\ \mathbf b\ne0$ | Transverse-field Ising chain |
| `isingMixed` | $S,\ r=1,\ \mathbf b\notin L\cup L^\perp$ | Mixed-field Ising chain |
| `xyNormalField` | $S,\ r=2,\ J\mathbf b=0$ | XY chain with field normal to the exchange plane, including zero field |
| `xyInPlaneComponent` | $S,\ r=2,\ J\mathbf b\ne0$ | Field has a nonzero component in the exchange plane |
| `xxx` | $S,\ r=3,\ d=1$ | Isotropic XXX chain in any field |
| `xxzAxialField` | $S,\ r=3,\ d=2,\ \mathbf b\in L$ | XXZ chain with axial field, including zero field |
| `xxzOffAxisField` | $S,\ r=3,\ d=2,\ \mathbf b\notin L$ | Field has a nonzero component perpendicular to the XXZ axis |
| `xyzZeroField` | $S,\ r=3,\ d=3,\ \mathbf b=0$ | Fully anisotropic XYZ chain at zero field |
| `xyzNonzeroField` | $S,\ r=3,\ d=3,\ \mathbf b\ne0$ | Fully anisotropic XYZ chain in a nonzero field |
| `all` | No condition: every $(J,\mathbf b)\in\mathbb R^{3\times3}\times\mathbb R^3$ | The full parameter space, for statements about every chain of the model |

## Test cases

Unlisted exchange entries are zero in each row. Field components are ordered as $x,y,z$.

| Boundary | $N$ | Parameters | Input | Result |
| --- | --- | --- | --- | --- |
| `periodic` | 2 | $J_{xy}=1,\ J_{yx}=-1,\ \mathbf b=(0,0,1)$ | $H_2\lvert01\rangle$ | $0$ |
| `openFree` | 2 | $J_{xy}=1,\ J_{yx}=-1,\ \mathbf b=(0,0,1)$ | $H_2\lvert01\rangle$ | $-2i\lvert10\rangle$ |
| `periodic` | 3 | $J_{xy}=1,\ J_{yx}=-1,\ \mathbf b=(0,0,1)$ | $H_3\lvert100\rangle$ | $\lvert100\rangle+2i\lvert010\rangle-2i\lvert001\rangle$ |
| `periodic` | 2 | $J_{xx}=1,\ \mathbf b=(1,0,0)$ | $H_2\lvert00\rangle$ | $\lvert10\rangle+\lvert01\rangle+2\lvert11\rangle$ |
| `openFree` | 2 | $J_{xx}=1,\ \mathbf b=(1,0,0)$ | $H_2\lvert00\rangle$ | $\lvert10\rangle+\lvert01\rangle+\lvert11\rangle$ |
| `openFree` | 1 | $J_{xy}=1,\ \mathbf b=(1,2,3)$ | $H_1\lvert0\rangle$ | $3\lvert0\rangle+(1+2i)\lvert1\rangle$ |

## Standard forms

This section is a reading aid. Nothing in Lean corresponds to it and neither review reads it. The exact conditions in “Parameters and subdomains” define the subdomains.

A common rotation of the spin axes at all sites acts on $H_N$ as a unitary transformation. It replaces $J$ by $RJR^{\mathsf T}$ and $\mathbf b$ by $R\mathbf b$ for a rotation matrix $R$, and every subdomain condition is invariant under it. In each row below that displays a form, a parameter choice lies in the indicated subdomain exactly when some rotation carries it to the displayed form at values the last column allows. A coefficient that the last column does not restrict is any real number. For symmetric $J$ the rotation makes the exchange matrix diagonal. In the rows of `all` and `nonsymmetricExchange` it makes the symmetric part of $J$ diagonal, $\boldsymbol\sigma_j=(X_j,Y_j,Z_j)$, and the vector $\mathbf D\in\mathbb R^3$ holds the antisymmetric part of the rotated matrix, with $D_z=(J_{xy}-J_{yx})/2$ and cyclic permutations. In the rows of `chiralFullRankAxial`, `chiralPlanarNormalField` and `chiralRankTwoInPlaneField`, $\mathbf D$ is an eigenvector of the symmetric part of $J$, so the rotation can also carry it to the $z$ axis, giving $\mathbf D=(0,0,D)$. In the row of `chiralRankOneInPlaneField` the rotation carries the image of $J$ to the $x$ axis and the image of $J^{\mathsf T}$ into the $xz$ plane, so that every entry other than $J_{xx}$ and $J_{xz}$ vanishes. The subdomains `chiralFullRankNonaxial` and `rankTwoDifferentKernels` have no single familiar form, and their rows give a name only.

| Subdomain ID | Name | Standard form | Parameter values |
| --- | --- | --- | --- |
| `all` | Any exchange in any field | $H_N=\sum_j\bigl(J_xX_jX_{j+1}+J_yY_jY_{j+1}+J_zZ_jZ_{j+1}+\mathbf D\cdot(\boldsymbol\sigma_j\times\boldsymbol\sigma_{j+1})+h_xX_j+h_yY_j+h_zZ_j\bigr)$ | All nine coefficients are arbitrary reals |
| `symmetricExchange` | Symmetric exchange in any field | $H_N=\sum_j\bigl(J_xX_jX_{j+1}+J_yY_jY_{j+1}+J_zZ_jZ_{j+1}+h_xX_j+h_yY_j+h_zZ_j\bigr)$ | All six coefficients are arbitrary reals |
| ↳ `freeSpins` | Free spins | $H_N=\sum_jh\,Z_j$ | Any real $h$ |
| ↳ `isingLongitudinal` | Ising chain in a longitudinal field | $H_N=\sum_j\bigl(J\,Z_jZ_{j+1}+h\,Z_j\bigr)$ | $J\ne0$, any real $h$ |
| ↳ `isingTransverse` | Transverse-field Ising chain | $H_N=\sum_j\bigl(J\,Z_jZ_{j+1}+h\,X_j\bigr)$ | $J\ne0$, $h\ne0$ |
| ↳ `isingMixed` | Mixed-field Ising chain | $H_N=\sum_j\bigl(J\,Z_jZ_{j+1}+h_xX_j+h_zZ_j\bigr)$ | $J\ne0$, $h_x\ne0$, $h_z\ne0$ |
| ↳ `xyNormalField` | XY chain, field normal to the exchange plane | $H_N=\sum_j\bigl(J_xX_jX_{j+1}+J_yY_jY_{j+1}+h\,Z_j\bigr)$ | $J_x\ne0$, $J_y\ne0$, any real $h$ |
| ↳ `xyInPlaneComponent` | XY chain, field with an in-plane component | $H_N=\sum_j\bigl(J_xX_jX_{j+1}+J_yY_jY_{j+1}+h_xX_j+h_yY_j+h_zZ_j\bigr)$ | $J_x\ne0$, $J_y\ne0$, $(h_x,h_y)\ne(0,0)$, any real $h_z$ |
| ↳ `xxx` | XXX chain in any field | $H_N=\sum_j\bigl(J(X_jX_{j+1}+Y_jY_{j+1}+Z_jZ_{j+1})+h\,Z_j\bigr)$ | $J\ne0$, any real $h$ |
| ↳ `xxzAxialField` | XXZ chain, field along the symmetry axis | $H_N=\sum_j\bigl(J(X_jX_{j+1}+Y_jY_{j+1})+J_zZ_jZ_{j+1}+h\,Z_j\bigr)$ | $J\ne0$, $J_z\ne0$, $J_z\ne J$, any real $h$ |
| ↳ `xxzOffAxisField` | XXZ chain, field off the symmetry axis | $H_N=\sum_j\bigl(J(X_jX_{j+1}+Y_jY_{j+1})+J_zZ_jZ_{j+1}+h_xX_j+h_zZ_j\bigr)$ | $J\ne0$, $J_z\ne0$, $J_z\ne J$, $h_x\ne0$, any real $h_z$ |
| ↳ `xyzZeroField` | XYZ chain at zero field | $H_N=\sum_j\bigl(J_xX_jX_{j+1}+J_yY_jY_{j+1}+J_zZ_jZ_{j+1}\bigr)$ | $J_x,J_y,J_z$ nonzero and pairwise distinct |
| ↳ `xyzNonzeroField` | XYZ chain in a nonzero field | $H_N=\sum_j\bigl(J_xX_jX_{j+1}+J_yY_jY_{j+1}+J_zZ_jZ_{j+1}+h_xX_j+h_yY_j+h_zZ_j\bigr)$ | $J_x,J_y,J_z$ nonzero and pairwise distinct, $(h_x,h_y,h_z)\ne(0,0,0)$ |
| `nonsymmetricExchange` | Exchange with a Dzyaloshinskii–Moriya term | $H_N=\sum_j\bigl(J_xX_jX_{j+1}+J_yY_jY_{j+1}+J_zZ_jZ_{j+1}+\mathbf D\cdot(\boldsymbol\sigma_j\times\boldsymbol\sigma_{j+1})+h_xX_j+h_yY_j+h_zZ_j\bigr)$ | $\mathbf D\ne0$ |
| ↳ `chiralFullRankAxial` | XXZ-type chain with an axial Dzyaloshinskii–Moriya term, field along the axis | $H_N=\sum_j\bigl(J(X_jX_{j+1}+Y_jY_{j+1})+J_zZ_jZ_{j+1}+D(X_jY_{j+1}-Y_jX_{j+1})+h\,Z_j\bigr)$ | $D\ne0$, $J_z\ne0$, any real $J$ and $h$ |
| ↳ `chiralFullRankNonaxial` | Full-rank exchange with a Dzyaloshinskii–Moriya term, nonnormal or in a field off its axis | None | None |
| ↳ `chiralPlanarNormalField` | Planar exchange with a normal Dzyaloshinskii–Moriya term, field normal to the plane | $H_N=\sum_j\bigl(J_xX_jX_{j+1}+J_yY_jY_{j+1}+D(X_jY_{j+1}-Y_jX_{j+1})+h\,Z_j\bigr)$ | $D\ne0$, any real $J_x$, $J_y$ and $h$ |
| ↳ `rankTwoDifferentKernels` | Rank-two exchange with different left and right null lines, in any field | None | None |
| ↳ `chiralRankOneInPlaneField` | Rank-one exchange between two different axes, field with a component in their plane | $H_N=\sum_j\bigl(J_{xx}X_jX_{j+1}+J_{xz}X_jZ_{j+1}+h_xX_j+h_yY_j+h_zZ_j\bigr)$ | $J_{xz}\ne0$, $(h_x,h_z)\ne(0,0)$, any real $J_{xx}$ and $h_y$ |
| ↳ `chiralRankTwoInPlaneField` | Planar exchange with a normal Dzyaloshinskii–Moriya term, field with an in-plane component | $H_N=\sum_j\bigl(J_xX_jX_{j+1}+J_yY_jY_{j+1}+D(X_jY_{j+1}-Y_jX_{j+1})+h_xX_j+h_yY_j+h_zZ_j\bigr)$ | $D\ne0$, $J_xJ_y+D^2\ne0$, $(h_x,h_y)\ne(0,0)$, any real $h_z$ |

## Sources and rationale

### Boundary `periodic`

Mizuki Sanatani (published on arXiv as Mizuki Yamaguchi), Yuuya Chiba and Naoto Shiraishi use Pauli matrices, uniform coefficients, symmetric exchange and periodic site labels $1,\ldots,N$ in `Sanatani2026a`, Eq. (1). Here site numbering starts at zero and the sign and normalization are the same. Allowing all real $J$ extends that Hamiltonian beyond the hypothesis of their classification. [Eq. (1) and Table 1](https://arxiv.org/html/2411.02162v1#T1)

The six indented rows under `nonsymmetricExchange` are project subdomains. The general periodic Hamiltonian is the uniform Hermitian $d=2$ specialization of Eq. (3) in the “Models” subsection of `Hokkyo2025`. Expanding the bond density in products of traceless Pauli matrices gives the nine real entries of $J$, and expanding the traceless on-site density gives $\mathbf b$. A nonsymmetric rank-one exchange has the form $J=uv^{\mathsf T}$ with independent $u,v$. Its common null space is the line normal to their span. At rank two, compare the two null lines. When they agree, split by whether the field lies on their common line. These four singular subdomains and the two full-rank subdomains exhaust the uniform nonsymmetric exchange parameters. [Eq. (3)](https://arxiv.org/html/2501.18400v3#S2.E3)

Table 1 of `Sanatani2026a` lists `freeSpins`, `isingLongitudinal`, `isingTransverse`, `xyNormalField`, `xxx`, `xxzAxialField` and `xyzZeroField` as integrable. A global spin rotation diagonalizes the symmetric exchange and rotates the field in the same basis. The subdomain conditions above express the table in the original axes.

The nonintegrable subdomains are `isingMixed`, `xyInPlaneComponent`, `xxzOffAxisField` and `xyzNonzeroField`. On these subdomains, Theorem 1 in Section II of `Sanatani2026b` excludes conserved quantities of exact range $k$ for every $3\le k\le\lfloor N/2\rfloor$. Exact range $k$ means that a sum of terms on at most $k$ consecutive sites cannot be written with at most $k-1$ sites per term. The coefficients of the candidate quantity may depend on the site. [Definitions 1–3 and Theorem 1](https://arxiv.org/html/2411.02163v1#S2)

### Boundary `openFree`

Cutting the closing bond and retaining both end fields defines the free-end extension for every $J$. For $N\ge2$, this operator also follows from the site-dependent Eq. (3) of `Hokkyo2025` by setting the bond from site $N-1$ to site $0$ to zero and keeping every on-site term. At $N=1$ the on-site term alone remains. The same parameter subdomains apply to the free-end chain. The full classification in `Sanatani2026a`, Table 1, has periodic boundary conditions.

For `isingMixed`, choose the exchange axis as $z$ and the perpendicular field component along $x$. Yuuya Chiba gives the open Hamiltonian in `Chiba2024`, Section V.A, Eq. (130), with an overall minus sign relative to the same couplings here. By Eq. (132), every conserved quantity on this chain of range at most $k$ with $2k\le N$ is a linear combination of $I$ and $H_N$. The overall sign preserves this conclusion. [Eqs. (130)–(132)](https://arxiv.org/pdf/2307.16703v3#page=10)

## Lean correspondence

In `SpinHalfNearestNeighbor.Parameters`, `J : Matrix (Fin 3) (Fin 3) ℝ` and `b : Fin 3 → ℝ` are independent. The indices 0, 1 and 2 denote X, Y and Z. In `bondDensity p`, the row index of `p.J` selects the first Pauli factor and the column index selects the second. The operator `hamiltonian bc p N` translates that density over the allowed bonds and adds the field at every site. [Basic.lean](../../Lean4QIntegrability/Models/SpinHalfNearestNeighbor/Basic.lean)

### Boundary `periodic`

`SpinHalfNearestNeighbor.periodic` admits $N\ge2$. The translated density starts at every site, including the last. At $N=2$ both orientations occur.

### Boundary `openFree`

`SpinHalfNearestNeighbor.openFree` admits $N\ge1$. A bond starts at $j$ exactly when $j+2\le N$. At $N=1$ the Hamiltonian consists of the full single-site field.

### Parameter subdomains

| Subdomain ID | Lean predicate | Condition |
| --- | --- | --- |
| `symmetricExchange` | `SpinHalfNearestNeighbor.symmetricExchange` | `p.J.IsSymm` |
| `nonsymmetricExchange` | `SpinHalfNearestNeighbor.nonsymmetricExchange` | `¬ symmetricExchange p` |
| `chiralFullRankAxial` | `SpinHalfNearestNeighbor.chiralFullRankAxial` | `nonsymmetricExchange p ∧ p.J.det ≠ 0 ∧ p.J * p.J.transpose = p.J.transpose * p.J ∧ (p.J - p.J.transpose).mulVec p.b = 0` |
| `chiralFullRankNonaxial` | `SpinHalfNearestNeighbor.chiralFullRankNonaxial` | `nonsymmetricExchange p ∧ p.J.det ≠ 0 ∧ (p.J * p.J.transpose ≠ p.J.transpose * p.J ∨ (p.J - p.J.transpose).mulVec p.b ≠ 0)` |
| `chiralPlanarNormalField` | `SpinHalfNearestNeighbor.chiralPlanarNormalField` | `nonsymmetricExchange p ∧ ∃ n : Fin 3 → ℝ, n ≠ 0 ∧ p.J.mulVec n = 0 ∧ p.J.transpose.mulVec n = 0 ∧ ∃ t : ℝ, p.b = t • n` |
| `rankTwoDifferentKernels` | `SpinHalfNearestNeighbor.rankTwoDifferentKernels` | `p.J.rank = 2 ∧ ¬ (∀ v : Fin 3 → ℝ, p.J.mulVec v = 0 ↔ p.J.transpose.mulVec v = 0)` The field `p.b : Fin 3 → ℝ` is unconstrained. |
| `chiralRankOneInPlaneField` | `SpinHalfNearestNeighbor.chiralRankOneInPlaneField` | `nonsymmetricExchange p ∧ p.J.rank = 1 ∧ (p.J.mulVec p.b ≠ 0 ∨ p.J.transpose.mulVec p.b ≠ 0)` |
| `chiralRankTwoInPlaneField` | `SpinHalfNearestNeighbor.chiralRankTwoInPlaneField` | `nonsymmetricExchange p ∧ p.J.rank = 2 ∧ (∀ v, p.J.mulVec v = 0 ↔ p.J.transpose.mulVec v = 0) ∧ p.J.mulVec p.b ≠ 0` |
| `freeSpins` | `SpinHalfNearestNeighbor.freeSpins` | `p.J = 0` |
| `isingLongitudinal` | `SpinHalfNearestNeighbor.isingLongitudinal` | `symmetricExchange p ∧ p.J.rank = 1 ∧ fieldInImage p` The field lies in the image of J. |
| `isingTransverse` | `SpinHalfNearestNeighbor.isingTransverse` | `symmetricExchange p ∧ p.J.rank = 1 ∧ fieldPerpImage p ∧ p.b ≠ 0` The field is orthogonal to the image of J. |
| `isingMixed` | `SpinHalfNearestNeighbor.isingMixed` | `symmetricExchange p ∧ p.J.rank = 1 ∧ ¬ fieldInImage p ∧ ¬ fieldPerpImage p` The field lies outside both the image and its orthogonal complement. |
| `xyNormalField` | `SpinHalfNearestNeighbor.xyNormalField` | `symmetricExchange p ∧ p.J.rank = 2 ∧ p.J.mulVec p.b = 0` |
| `xyInPlaneComponent` | `SpinHalfNearestNeighbor.xyInPlaneComponent` | `symmetricExchange p ∧ p.J.rank = 2 ∧ p.J.mulVec p.b ≠ 0` |
| `xxx` | `SpinHalfNearestNeighbor.xxx` | `symmetricExchange p ∧ p.J.rank = 3 ∧ distinctEigenvalues p = 1` The count uses the distinct real roots of the characteristic polynomial. |
| `xxzAxialField` | `SpinHalfNearestNeighbor.xxzAxialField` | `symmetricExchange p ∧ p.J.rank = 3 ∧ distinctEigenvalues p = 2 ∧ fieldOnSimpleAxis p` The count uses the distinct real roots of the characteristic polynomial. The axis is the eigenspace of the real root of multiplicity one, including its zero vector. |
| `xxzOffAxisField` | `SpinHalfNearestNeighbor.xxzOffAxisField` | `symmetricExchange p ∧ p.J.rank = 3 ∧ distinctEigenvalues p = 2 ∧ ¬ fieldOnSimpleAxis p` The count uses the distinct real roots of the characteristic polynomial. The axis is the eigenspace of the real root of multiplicity one, including its zero vector. |
| `xyzZeroField` | `SpinHalfNearestNeighbor.xyzZeroField` | `symmetricExchange p ∧ p.J.rank = 3 ∧ distinctEigenvalues p = 3 ∧ p.b = 0` The count uses the distinct real roots of the characteristic polynomial. |
| `xyzNonzeroField` | `SpinHalfNearestNeighbor.xyzNonzeroField` | `symmetricExchange p ∧ p.J.rank = 3 ∧ distinctEigenvalues p = 3 ∧ p.b ≠ 0` The count uses the distinct real roots of the characteristic polynomial. |
| `all` | `SpinHalfNearestNeighbor.all` | `True` The predicate does not read `p`. |
