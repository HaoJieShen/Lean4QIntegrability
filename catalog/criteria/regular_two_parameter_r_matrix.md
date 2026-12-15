# Regular two-parameter R-matrix

English | [中文](regular_two_parameter_r_matrix.zh.md)

Stable ID: `RegularTwoParameterRMatrix`. Label: integrable. One regular Yang–Baxter solution generates a common bond density for a periodic chain family.

## Criterion condition

For a chain family $H=(H_N)_{N\in S}$ (`chainFamily`), put $V=\mathbb C^d$, $E=\operatorname{End}(V^{\otimes2})$. Let $P(x\otimes y)=y\otimes x$. On ordered factors, $A_{jk}$ acts by $A\in E$ on factors $j,k$ in that order and by the identity elsewhere. Use the periodic density sum (`densitySum`) to define

$$
\mathcal D(H)=\left\{a\in E:a^\dagger=a,\quad
\forall N\in S,\ N\ge2\Rightarrow
\sum_{j=0}^{N-1}a_{j,(j+1)\bmod N}=H_N\right\}.
$$

With $I$ the identity on $V$ and $\operatorname{Tr}_j$ the partial trace over factor $j$, the strict two-site projection is

$$
a^{(2)}=a-\frac{\operatorname{Tr}_2 a}{d}\otimes I
-I\otimes\frac{\operatorname{Tr}_1 a}{d}
+\frac{\operatorname{Tr}a}{d^2} I\otimes I.
$$

Write $D_\rho=\{z\in\mathbb C:|z|<\rho\}$ and let $\mathcal O$ mean joint holomorphy of every matrix entry. Set $h(t)=-iP\,\partial_1 R(t,t)$, differentiating $u\mapsto R(u,t)$ at $u=t$ with the second argument fixed. Require

$$
\exists\rho\in\mathbb R,\ \rho>0,\quad
\exists R\in\mathcal O(D_\rho\times D_\rho,E),\qquad
(1)\land(2)\land(3)\land(4).
$$

1. $\forall z\in D_\rho,\ R(z,z)=P$.
2. $\forall u,v,w\in D_\rho,\ R_{12}(u,v)R_{13}(u,w)R_{23}(v,w)=R_{23}(v,w)R_{13}(u,w)R_{12}(u,v)$.
3. $\forall t\in(-\rho,\rho)\subset\mathbb R,\ h(t)^\dagger=h(t)$.
4. $h(0)\in\mathcal D(H)\ \land\ h(0)^{(2)}\ne0$.

One solution works throughout the bidisc, including coincident spectral parameters. The density must be self-adjoint along the entire real diagonal. Clause (4) tests family matching and nondegeneracy at zero and places no further restrictions at other parameters.

## Scope

| Setting | Value |
| --- | --- |
| Input | `chainFamily` |
| On-site degrees of freedom | Any |
| Boundary | `periodic` |
| Physical constraint | None |
| Interaction range | At most 2 consecutive sites |

1. A fixed integer $d\ge2$ gives the full physical space $V^{\otimes N}$ at each allowed length.
2. The set $S$ of positive lengths is unbounded.
3. $\mathcal D(H)\ne\varnothing$. One density works at every allowed $N\ge2$, counting both directed bonds at $N=2$. Constants and on-site terms are allowed.
4. If $1\in S$, require $H_1^\dagger=H_1$. No density sum is imposed at length one.

## Test cases

| Case | Expected result |
| --- | --- |
| $S=\{2,3,\ldots\}$, $P\in\mathcal D(H)$, $R=P+i(u-v)I^{\otimes2}$ | Valid. The rational solution gives $h(t)=P$ by partial differentiation and $P^{(2)}=P-I^{\otimes2}/d\ne0$. |
| Same family, $R=P+(i(u-v)+u^2-v^2)I^{\otimes2}$ | This witness fails (3). Reparametrization preserves (2), but $h(t)=(1-2it)P$ fails self-adjointness for every nonzero real $t$. The first witness still works. |
| Add length one to the first family. | Any self-adjoint $H_1$ preserves the result. Taking $H_1=iI$ puts the family outside the scope. |
| $H_N=0$ at every positive length, $R=P$ | In scope. This witness fails only (4) since $h(0)=0$. |

## Sources and rationale

Marius de Leeuw, Chiara Paletta, Anton Pribytok, Ana L. Retore and Paul Ryan give the two-parameter equation, regularity and logarithmic derivative in `deLeeuw2020`, Eqs. (1)–(3). The integrable label follows the commuting transfer matrices of Jon Links, Huan-Qiang Zhou, Ross H. McKenzie and Mark D. Gould in `Links2001`, Eqs. (3)–(7).

Here we multiply the density of Eq. (3) of the first work by $-i$. The ordinary tensor product, common bidisc, real-diagonal self-adjointness, family-wide matching and strict projection test specify the catalog version.

## Lean correspondence

[Definitions](../../Lean4QIntegrability/Criteria/RegularTwoParameterRMatrix/Basic.lean) · [Registration](regular_two_parameter_r_matrix.toml)

| Specification | Lean declaration |
| --- | --- |
| Scope | `Applicable` adds the length-one check to `ReshetikhinCondition.Applicable`. |
| Existence and (1) | `Satisfies` chooses a positive radius and a `Checked` function $C=PR$. This fixed row permutation preserves joint analyticity (`AnalyticOnNhd`) and gives $C(z,z)=1$. Values outside the bidisc are arbitrary. |
| (2) | `Braid` uses `rightBond` and `leftBond`. Substituting $R=PC$ and moving the swaps to the left cancels the same reversal $P_{13}$ on both sides, giving the equation below. |
| (3) and (4) | `density` uses the complex `deriv` in the first argument of $C$. `Matrix.IsHermitian` applies throughout the real interval. `ReshetikhinCondition.IsBondDensity` and `GeneralizedReshetikhinCondition.strictPart` test the value at zero. |

$$
C_{23}(u,v)C_{12}(u,w)C_{23}(v,w)=C_{12}(v,w)C_{23}(u,w)C_{12}(u,v).
$$
