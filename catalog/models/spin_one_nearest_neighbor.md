# Uniform nearest-neighbor spin-1 chain

English | [中文](spin_one_nearest_neighbor.zh.md)

Stable ID: `SpinOneNearestNeighbor`. A spin-1 chain with a general real coupling between eight traceless Hermitian operators on adjacent sites and a uniform single-site potential.

## Hamiltonian

$$
H_N=\sum_j\left(\sum_{a,b=1}^{8}K_{ab}\,T_{a,j}T_{b,j+1}+\sum_{a=1}^{8}v_aT_{a,j}\right).
$$

| Setting | Value |
| --- | --- |
| On-site degrees of freedom | `spinOne` |
| Boundary | `periodic`, `openFree` |
| Physical constraint | None |
| Interaction range | 2 consecutive sites |
| Allowed sizes | `periodic` $N\ge2$, `openFree` $N\ge1$ |

Use $(X,Y,Z)=(S^x,S^y,S^z)$ of `spinOne` in the [on-site catalog](../sites.md). The labels $0,1,2$ correspond to magnetic quantum numbers $+1,0,-1$. The physical space is $\mathcal H_N=(\mathbb C^3)^{\otimes N}$. With $\{A,B\}=AB+BA$, the ordered single-site basis of traceless Hermitian operators is

$$
(T_1,\ldots,T_8)=
\bigl(X,Y,Z,\ X^2-Y^2,\ 3Z^2-2I_3,\ \{X,Y\},\ \{Y,Z\},\ \{Z,X\}\bigr).
$$

The first three operators are dipoles and the last five are quadrupoles. In this normalization $T_4=E_{02}+E_{20}$, $T_5=\operatorname{diag}(1,-2,1)$ and $T_6=i(E_{20}-E_{02})$, where $E_{ab}=\lvert a\rangle\langle b\rvert$. Write $T_{a,j}$ for $T_a$ acting at site $j$, $V=\sum_a v_aT_a$, and $B_{j,k}(K)=\sum_{a,b}K_{ab}T_{a,j}T_{b,k}$. The row labels the first site of a directed bond and the column labels the second. Real coefficients give a Hermitian Hamiltonian. The additive scalar is fixed to zero.

### Boundary `periodic`

$$
H_N=\sum_{j=0}^{N-1}B_{j,(j+1)\bmod N}(K)+\sum_{j=0}^{N-1}V_j.
$$

The closing bond runs from $N-1$ to $0$. At $N=2$ the two orientations give $B_{0,1}(K+K^{\mathsf T})$ together, and each site carries $V$ once. The minimum $N=2$ keeps the bond endpoints distinct. [Boundary catalog](../boundaries.md)

### Boundary `openFree`

$$
H_N=\sum_{j=0}^{N-2}B_{j,j+1}(K)+\sum_{j=0}^{N-1}V_j.
$$

Bonds run from left to right. Both end sites carry the full potential. At $N=2$ the single bond is $B_{0,1}(K)$. At $N=1$ the bond sum is empty and $H_1=V_0$. [Boundary catalog](../boundaries.md)

## Parameters and subdomains

The full parameter space is $\theta=(K,v)\in\mathbb R^{8\times8}\times\mathbb R^8$. Its 72 real coefficients are independent.

| Parameter | Physical meaning | Domain | Dependence on site or size |
| --- | --- | --- | --- |
| $K$ | Oriented bond couplings | $\mathbb R^{8\times8}$ | One matrix for all bonds and sizes |
| $v$ | Single-site potential coefficients | $\mathbb R^8$ | One vector for all sites and sizes |

In reconstruction inputs, `parameters` has exactly the keys `K` and `v`. Supply `K` as eight rows of eight real JSON numbers and `v` as an array of eight real JSON numbers, in the operator order above. Include every zero. Encode each chain basis vector as the string of its site labels from left to right, retaining leading zeros.

Let $J=(K_{ab})_{1\le a,b\le3}$ and let $L$ mean $K_{ab}=0$ whenever $a>3$ or $b>3$. Write $B$ for $K=K^{\mathsf T}\ \land\ L$ and $r=\operatorname{rank}J$. Inside $B$ at $r=1$, choose either unit vector $n$ spanning $\operatorname{im}J$ and put $S^n=n_xX+n_yY+n_zZ$. Let $C$ mean there exists an orthogonal projector $P$ on $\mathbb C^3$ with $0<\operatorname{rank}P<3$ and $[P,S^n]=[P,V]=0$. This condition is independent of the sign of $n$. At $r=2$, let $\lambda_1,\lambda_2$ be the two nonzero eigenvalues of $J$, counted with multiplicity.

The first three rows are disjoint and cover the full family. The last six are disjoint and cover `symmetricBilinear`. All rows apply to every allowed size of both boundaries. Bond reflection symmetry leaves 44 parameters, of which the symmetric bilinear family retains 14 (six in the exchange and eight in the potential).

| Subdomain ID | Exact condition | Motivation |
| --- | --- | --- |
| `nonsymmetricExchange` | $K\ne K^{\mathsf T}$ | Coupling changes under bond reversal |
| `symmetricMultipolar` | $K=K^{\mathsf T}\ \land\ \neg L$ | Reflection-symmetric bonds with at least one quadrupole coupling |
| `symmetricBilinear` | $B$ | Symmetric dipole exchange with any single-site potential |
| `freeSpins` | $B,\ r=0$ | Independent sites |
| `rankOneCommonProjector` | $B,\ r=1,\ C$ | A local sector projector is conserved at each site |
| `rankOneNoCommonProjector` | $B,\ r=1,\ \neg C$ | The exchange axis and potential act irreducibly together |
| `rankTwoEqualMagnitude` | $B,\ r=2,\ \lambda_1^2=\lambda_2^2$ | Includes both equal and opposite exchange eigenvalues |
| `rankTwoUnequalMagnitude` | $B,\ r=2,\ \lambda_1^2\ne\lambda_2^2$ | Unequal exchange strengths in the active plane |
| `rankThree` | $B,\ r=3$ | Full-rank symmetric dipole exchange |

## Test cases

All coefficients omitted in a row are zero. The same choice in the first two rows tests which end of the bond carries the quadrupole.

| Boundary | $N$ | Parameters | Input | Result |
| --- | --- | --- | --- | --- |
| `periodic` | 2 | Any $t\in\mathbb R$, $K_{34}=t,\ v_3=1$ | $H_2\lvert00\rangle$ | $2\lvert00\rangle+t\lvert02\rangle+t\lvert20\rangle$ |
| `openFree` | 2 | Any $t\in\mathbb R$, $K_{34}=t,\ v_3=1$ | $H_2\lvert00\rangle$ | $2\lvert00\rangle+t\lvert02\rangle$ |
| `periodic` | 3 | Any $t\in\mathbb R$, $K_{64}=t$ | $\langle202\rvert H_3\lvert000\rangle$ | $it$ |
| `openFree` | 1 | $v_3=2,\ v_5=1$ | $H_1\lvert2\rangle$ | $-\lvert2\rangle$ |

## Standard forms

This section is a reading aid. Nothing in Lean corresponds to it and neither review reads it. The exact conditions in “Parameters and subdomains” define the subdomains.

A common rotation of the spin axes at all sites acts on $H_N$ as a unitary transformation. Inside `symmetricBilinear` it replaces $J$ by $RJR^{\mathsf T}$ for a rotation matrix $R$ and $V$ by another traceless Hermitian single-site operator, and the conditions of the rows below are invariant under it. When the row of a subdomain gives a form, a parameter choice lies in that subdomain exactly when some rotation carries it to the form, at values the last column allows. The rotation makes $J$ diagonal. In every row $X,Y,Z$ are the spin-1 operators and $V_j$ is one traceless Hermitian operator $V$ acting at site $j$, arbitrary unless the last column restricts it. The basis vectors $\lvert0\rangle,\lvert1\rangle,\lvert2\rangle$ are those of the on-site catalog. The subdomains `nonsymmetricExchange` and `symmetricMultipolar` have no single familiar form, and their rows give a name only.

| Subdomain ID | Name | Standard form | Parameter values |
| --- | --- | --- | --- |
| `nonsymmetricExchange` | Coupling that changes under bond reversal | None | None |
| `symmetricMultipolar` | Reflection-symmetric coupling with a quadrupole term | None | None |
| `symmetricBilinear` | Dipole exchange with a single-site potential | $H_N=\sum_j\bigl(J_xX_jX_{j+1}+J_yY_jY_{j+1}+J_zZ_jZ_{j+1}+V_j\bigr)$ | Any real $J_x,J_y,J_z$ |
| ↳ `freeSpins` | Independent sites | $H_N=\sum_jV_j$ | Any $V$ |
| ↳ `rankOneCommonProjector` | Ising-type exchange with a conserved local sector | $H_N=\sum_j\bigl(J\,Z_jZ_{j+1}+V_j\bigr)$ | $J\ne0$, and one of $\lvert0\rangle,\lvert1\rangle,\lvert2\rangle$ is an eigenvector of $V$ |
| ↳ `rankOneNoCommonProjector` | Ising-type exchange without a conserved local sector | $H_N=\sum_j\bigl(J\,Z_jZ_{j+1}+V_j\bigr)$ | $J\ne0$, and none of $\lvert0\rangle,\lvert1\rangle,\lvert2\rangle$ is an eigenvector of $V$ |
| ↳ `rankTwoEqualMagnitude` | XY-type exchange of equal magnitudes | $H_N=\sum_j\bigl(J_xX_jX_{j+1}+J_yY_jY_{j+1}+V_j\bigr)$ | $J_x\ne0$, $J_y=\pm J_x$ |
| ↳ `rankTwoUnequalMagnitude` | XY-type exchange of unequal magnitudes | $H_N=\sum_j\bigl(J_xX_jX_{j+1}+J_yY_jY_{j+1}+V_j\bigr)$ | $J_x\ne0$, $J_y\ne0$, $J_x^2\ne J_y^2$ |
| ↳ `rankThree` | Full-rank dipole exchange | $H_N=\sum_j\bigl(J_xX_jX_{j+1}+J_yY_jY_{j+1}+J_zZ_jZ_{j+1}+V_j\bigr)$ | $J_x,J_y,J_z$ all nonzero |

## Equivalences and related models

The spin-1 XXZ chain with single-ion anisotropy has $J=\operatorname{diag}(p,p,q)$ in $B$ and $v_5=D/3$ with all other $v_a=0$. Adding $(2ND/3)I$ to this Hamiltonian restores the convention with the unshifted single-site term $DZ^2$.

## Sources and rationale

Akihiro Hokkyo, `Hokkyo2025`, Section II.1, Eqs. (2)–(3), separates the two-site interaction with traceless factors from the single-site term. Here both terms are uniform and Hermitian, the local dimension is three, and the eight operators above fix their real coordinates. The partition uses the dipole and quadrupole blocks of these coordinates. [Eqs. (2)–(3)](https://arxiv.org/html/2501.18400v3#S2.SS1)

### Boundary `periodic`

The periodic sum in `Hokkyo2025`, Eq. (3), uses sites $1,\ldots,N$. Here they are relabeled $0,\ldots,N-1$ with the same positive signs and unit overall factor. This model admits all $N\ge2$.

### Boundary `openFree`

The free-end extension uses the same local tensors, cuts the closing bond and retains the potential at each end. This convention fixes the Hamiltonian even for a single site.

## Lean correspondence

[Model declarations](../../Lean4QIntegrability/Models/SpinOneNearestNeighbor/Basic.lean). `Parameters.K` and `Parameters.v` store the 64 bond and eight potential coefficients as real numbers. `generator` is indexed from zero and follows the displayed order of the eight dipoles and quadrupoles. In `bondDensity` the row index acts on the first site of the tensor product and the column index on the second. `potential` is added once per site.

### Boundary `openFree`

`SpinOneNearestNeighbor.openFree` admits exactly $N\ge1$. A directed bond starts at $j$ only if $j+2\le N$. Both ends retain the full potential. At $N=1$ the one site receives the potential once and there is no bond.

### Boundary `periodic`

`SpinOneNearestNeighbor.periodic` admits exactly $N\ge2$ and has local dimension three. The cyclic translation sum includes both orientations at length two and the closing bond at every allowed length.

### Parameter subdomains

`freeSpins` requires $K=0$. Under $B$ only the dipole block can be nonzero, and rank zero makes that block vanish. The potential is unrestricted.

`rankOneCommonProjector` writes $K=c n n^{\mathsf T}$ with real $c\ne0$ and a real unit vector $n$ extended by five zeros. This is the spectral form of a symmetric rank-one dipole block, with either sign of the eigenvalue. The operator `axis` is $S^n$. A Hermitian idempotent distinct from zero and the identity is precisely a nontrivial orthogonal projector. It must commute with both `axis` and `potential`.
