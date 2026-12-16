# Exclusion between the Hokkyo nonintegrability criterion and the parametrized Reshetikhin condition

English | [中文](hokkyo_nonintegrability_excludes_parametrized_reshetikhin_condition.zh.md)

Stable ID: `HokkyoNonintegrabilityExcludesParametrizedReshetikhinCondition`. This is a relation between criteria: the [Hokkyo nonintegrability criterion](../criteria/hokkyo_nonintegrability.md) (`HokkyoNonintegrability`) and the [parametrized Reshetikhin condition](../criteria/parametrized_reshetikhin_condition.md) (`ParametrizedReshetikhinCondition`) exclude each other (`excludes`) on periodic chains.

## Scope

Consider a periodic chain family $H=(H_N)_{N\in S}$ (`periodic`) with on-site space $V=\mathbb C^d$. The scope of `ParametrizedReshetikhinCondition` requires $d\ge2$, an unbounded set $S$ of allowed positive lengths, and a self-adjoint bond density that generates $H_N$ at every allowed $N\ge2$. The scope of `HokkyoNonintegrability` contains these requirements. It adds that every $H_N$ is self-adjoint and translation invariant, that some generating density $g$ has a strict two-site projection $g^{(2)}$ that is injective at both ends of the bond, and two-local uniqueness. The common scope is therefore the scope of `HokkyoNonintegrability`.

## Hypotheses

There are no extra hypotheses. From the common scope the proof uses $d\ge2$, the unboundedness of $S$ and a generating density whose strict part is injective. It does not use two-local uniqueness, nor self-adjointness or translation invariance of $H_N$. From the parametrized Reshetikhin condition it uses only that $h(0)$ generates the family and the local identity at $t=0$. It uses neither smoothness nor self-adjointness of the curve, nor the identity at other parameters.

## Conclusion

For every periodic chain family $H$: if $H$ lies in the scope of both criteria and satisfies `HokkyoNonintegrability`, then $H$ does not satisfy `ParametrizedReshetikhinCondition`. Equivalently, by symmetry of exclusion, if $H$ lies in the scope of `HokkyoNonintegrability` and satisfies `ParametrizedReshetikhinCondition`, then $H$ does not satisfy `HokkyoNonintegrability`.

## Proof

Write $\mathcal L_{N,k}$ for the space spanned by the identity and operators on cyclic intervals of at most $k$ sites. For a two-site operator $A$ and a ring of $N$ sites, write $A_j$ for $A$ on the directed bond $(j,j+1)$, with indices modulo $N$. For a one-site operator $X$ write $X_j$ for $X$ at site $j$. Assume that $H$ lies in the scope of both criteria and satisfies both criterion conditions.

The scope of `HokkyoNonintegrability` gives a density $g\in\mathcal D(H)$ whose strict part $u=g^{(2)}$ is injective, and its criterion condition gives a threshold $B\ge6$. The parametrized Reshetikhin condition gives a curve $h$ on an interval around zero. Put $a=h(0)\in\mathcal D(H)$ and $\dot a=\dot h(0)$, and take a two-site operator $K$ with

$$
[a_{12}+a_{23},[a_{12},a_{23}]]
+i\bigl([a_{12},\dot a_{12}]+[a_{12},\dot a_{23}]+[a_{23},\dot a_{12}]\bigr)
=K_{23}-K_{12}.
$$

**Step 1. The two densities have the same strict part.** Take an allowed $N\ge3$. Both $a$ and $g$ generate $H_N$, so $c=a-g$ satisfies $\sum_j c_j=0$. Fix a basis vector $e$ of $V$ and compress every operator on the ring to the bond $(0,1)$ by taking the matrix element between $e\otimes\cdots\otimes e$ on the other $N-2$ sites. The compression is linear and fixes $c_0$. Since $N\ge3$, no other directed bond contains both sites $0$ and $1$, so the compression of every other $c_j$ acts on at most one of the two sites and lies in $\mathcal L_{2,1}$. Compressing $\sum_j c_j=0$ therefore gives $c\in\mathcal L_{2,1}$. The strict projection annihilates $\mathcal L_{2,1}$, so $a^{(2)}=g^{(2)}=u$. Since $a-a^{(2)}\in\mathcal L_{2,1}$, there are one-site operators $X$ and $Y$ with

$$
a=u+X\otimes I_V+I_V\otimes Y .
$$

**Step 2. A conserved operator of range at most three.** Since $S$ is unbounded, take an allowed $N\ge B$, so that $N\ge6$. Define

$$
C=\sum_{j}[a_j,a_{j+1}],\qquad
Q=C+i\sum_{j}\dot a_j\in\mathcal L_{N,3}.
$$

In the notation of the criterion document, $Q=i\sum_j q_j$ with $q_j=-i[a_j,a_{j+1}]+\dot a_j$. Bonds without a common site commute. In $[H_N,C]=\sum_{l,j}[a_l,[a_j,a_{j+1}]]$ the terms with $l=j-1$ and $l=j+2$ cancel after reindexing, because the Jacobi identity and $[a_j,a_{j+2}]=0$ give $[a_j,[a_{j+1},a_{j+2}]]=-[a_{j+2},[a_j,a_{j+1}]]$. The terms with $l\in\{j,j+1\}$ remain. Likewise $[a_l,\dot a_j]$ vanishes unless $l\in\{j-1,j,j+1\}$. Therefore

$$
[H_N,Q]=\sum_j\Bigl([a_j+a_{j+1},[a_j,a_{j+1}]]
+i\bigl([a_j,\dot a_j]+[a_j,\dot a_{j+1}]+[a_{j+1},\dot a_j]\bigr)\Bigr)
=\sum_j\bigl(K_{j+1}-K_j\bigr)=0 .
$$

**Step 3. The three-site test lowers the range.** Now $Q\in\mathcal L_{N,3}$ and $[H_N,Q]=0\in\mathcal L_{N,2}$, so the criterion condition of `HokkyoNonintegrability` at this $N$ gives $Q\in\mathcal L_{N,2}$. The correction $i\sum_j\dot a_j$ lies in $\mathcal L_{N,2}$, hence $C\in\mathcal L_{N,2}$.

**Step 4. Injectivity keeps the range at three.** By Step 1, $[a_j,a_{j+1}]=[u_j,u_{j+1}]+R_j$, where

$$
R_j=[u_j,X_{j+1}]+[Y_{j+1},u_{j+1}]+[Y_{j+1},X_{j+1}]
$$

is a sum of operators on two adjacent sites. Hence $T=\sum_j[u_j,u_{j+1}]\in\mathcal L_{N,2}$. Choose a basis of $\operatorname{End}(V)$ consisting of $I_V$ and traceless operators $e_\alpha$. Products of basis elements over the sites form a basis of the operators on the ring. Call a product marked at $j$ if its non-identity letters lie in $\{j,j+1,j+2\}$ and its letters at $j$ and $j+2$ are traceless. Let $N\ge6$. The sites $j$ and $j+2$ determine $j$, so a product is marked at no more than one $j$. Two adjacent sites never contain both $j$ and $j+2$, so $\mathcal L_{N,2}$ is spanned by products that are not marked, and every operator in $\mathcal L_{N,2}$ has zero coefficient on every marked product. Since $u$ lies in $\operatorname{End}_0(V)\otimes\operatorname{End}_0(V)$, write $u=\sum_\alpha e_\alpha\otimes w_\alpha$ with traceless $w_\alpha$. Then

$$
[u_{12},u_{23}]=\sum_\alpha e_\alpha\otimes[w_\alpha\otimes I_V,u],
$$

and the last letter of every term is traceless because the second factor of $u$ is. Thus $[u_j,u_{j+1}]$ is a combination of products marked at $j$. Products marked at different $j$ are different basis elements, so $T\in\mathcal L_{N,2}$ forces $[u_j,u_{j+1}]=0$ for every $j$, and $[u_{12},u_{23}]=0$ because placing a three-site operator on the ring is injective. Linear independence of the $e_\alpha$ gives $[w_\alpha\otimes I_V,u]=0$ for every $\alpha$, and injectivity at the first site of the bond gives $w_\alpha=0$. Hence $u=0$. But $d\ge2$ provides a nonzero traceless one-site operator, which commutes with $u=0$, contradicting injectivity. This contradiction proves the exclusion.

**Lean correspondence.** The proof is `periodic` in [`Periodic.lean`](../../Lean4QIntegrability/Results/Relations/HokkyoNonintegrabilityExcludesParametrizedReshetikhinCondition/Periodic.lean). Step 1 is `strict_of_density`, which applies `periodic_bond_sum_not_range_one` to the difference of the two densities. Step 2 is `lie_charge`, which combines `lie_translationSum_lie_bonds` for $[H_N,C]$ with `lie_bondSum` for the correction. Step 3 applies `HokkyoNonintegrability.Satisfies`. Step 4 is `top_one_nonzero`: `Highest.assemble_lower` reads membership in $\mathcal L_{N,2}$ from the marked coefficients, `density_not_range_one` with `periodic_bond_sum_not_range_one` shows that the marked coefficients of the bond sum are nonzero, and `top_iterated` with `physical_left_injective` transports them to those of $C$. The lemma `lie_translationSum_lie_bonds` comes from [`BoostCharge.lean`](../../Lean4QIntegrability/Results/XXZ/NoHigherLocalCharges/ZeroField/BoostCharge.lean). The other reused lemmas come from the proof of the relation [The Hokkyo criterion excludes local conserved quantities beyond the interaction range](hokkyo_nonintegrability_implies_no_higher_local_charges.md).

## Sources and rationale

Kind of rationale: a proof in this repository. The full argument is given in the “Proof” section, from the definitions of the [Hokkyo nonintegrability criterion](../criteria/hokkyo_nonintegrability.md) and the [parametrized Reshetikhin condition](../criteria/parametrized_reshetikhin_condition.md).

We did not find this exclusion stated in `Hokkyo2025` or `Hokkyo2026`. The search covered these two works only and did not read them in full. The closest statement we found is a remark in `Hokkyo2025`, Section II.2, after Theorem 2, which compares the action of its Eq. (10) with that of a boost operator and notes that the absence of conserved quantities generated by such a boost can still be proved. Both ingredients of the proof appear in the cited works. The operator $Q$ of Step 2 sums over the ring the density $q_j$ that the criterion document derives from the parametrized boost construction of `Links2001`, Eqs. (10)–(12), and `Hokkyo2026`, Section VI.2. `Hokkyo2026`, Section II, notes after Eq. (3) that the leading part of a boost-generated conserved quantity is nonzero when the injectivity condition of that work holds.
