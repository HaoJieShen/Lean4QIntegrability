# Coverage of the uniform nearest-neighbor spin-1/2 chain by the hierarchy of commuting local conserved quantities and the absence of local conserved quantities beyond the interaction range

English | [中文](local_conserved_quantity_hierarchy_and_no_higher_local_charges_cover_spin_half_nearest_neighbor.zh.md)

Stable ID: `LocalConservedQuantityHierarchyAndNoHigherLocalChargesCoverSpinHalfNearestNeighbor`. This is a relation between criteria: the [hierarchy of commuting local conserved quantities](../criteria/local_conserved_quantity_hierarchy.md) (`LocalConservedQuantityHierarchy`) and the [absence of local conserved quantities beyond the interaction range](../criteria/no_higher_local_charges.md) (`NoHigherLocalCharges`) cover (`covers`) the whole parameter space of the [uniform nearest-neighbor spin-1/2 chain](../models/spin_half_nearest_neighbor.md) (`SpinHalfNearestNeighbor`) on the periodic boundary.

## Scope

The model is `SpinHalfNearestNeighbor`, the subdomain is `all` and the boundary is `periodic`. The statement is about the chain families $H(J,\mathbf b)=(H_N)_{N\ge2}$ that the model gives for a real exchange matrix $J\in\mathbb R^{3\times3}$ and a real uniform field $\mathbf b\in\mathbb R^3$, with the periodic Hamiltonian of the model specification.

The statement says nothing about the boundary `openFree`, and nothing about chains outside this model, such as chains with complex or site-dependent couplings or with interactions beyond nearest neighbors.

## Hypotheses

There is no extra hypothesis.

## Conclusion

The subdomain `all` is nonempty. For every $(J,\mathbf b)\in\mathbb R^{3\times3}\times\mathbb R^3$, the periodic chain family $H(J,\mathbf b)$ is in the scope of at least one of `LocalConservedQuantityHierarchy` and `NoHigherLocalCharges` and satisfies the criterion condition of that criterion.

## Proof

The model specification names seventeen subdomains that have no subdomain below them: the eleven that partition `symmetricExchange` and the six indented under `nonsymmetricExchange`. We call them leaves. The proof has two steps: every parameter choice lies in a leaf, and on every leaf one of the two criteria applies and holds.

**Step 1: every $(J,\mathbf b)$ lies in a leaf.** Write $r=\operatorname{rank}J$ and use the notation of the model specification.

Let $J=J^{\mathsf T}$.

- $r=0$. Then $J=0$, which is `freeSpins`.
- $r=1$. Let $L=\operatorname{im}J$. If $\mathbf b\in L$ the parameters are in `isingLongitudinal`. If $\mathbf b\notin L$ and $\mathbf b\in L^\perp$, then $\mathbf b\ne0$ because $0\in L$, which is `isingTransverse`. Otherwise $\mathbf b\notin L\cup L^\perp$, which is `isingMixed`.
- $r=2$. Either $J\mathbf b=0$, which is `xyNormalField`, or $J\mathbf b\ne0$, which is `xyInPlaneComponent`.
- $r=3$. A real symmetric $3\times3$ matrix has three real eigenvalues counted with multiplicity, so the number $d$ of distinct eigenvalues is 1, 2 or 3. If $d=1$ the parameters are in `xxx`. If $d=2$, the field lies on the axis $L$ of the simple eigenvalue or it does not, which gives `xxzAxialField` and `xxzOffAxisField`. If $d=3$, either $\mathbf b=0$ or $\mathbf b\ne0$, which gives `xyzZeroField` and `xyzNonzeroField`.

Let $J\ne J^{\mathsf T}$. Then $J\ne0$, so $r\ge1$.

- $r=3$. If $JJ^{\mathsf T}=J^{\mathsf T}J$ and $(J-J^{\mathsf T})\mathbf b=0$ the parameters are in `chiralFullRankAxial`. Otherwise they are in `chiralFullRankNonaxial`.
- $r=2$ and $\ker J\ne\ker J^{\mathsf T}$. This is `rankTwoDifferentKernels`.
- $r=2$ and $\ker J=\ker J^{\mathsf T}$. The common kernel is a line $\mathbb R n$ with $n\ne0$. If $J\mathbf b\ne0$ the parameters are in `chiralRankTwoInPlaneField`. If $J\mathbf b=0$, then $\mathbf b\in\ker J=\mathbb R n$ and $Jn=J^{\mathsf T}n=0$, which is `chiralPlanarNormalField`.
- $r=1$. Write $J=uv^{\mathsf T}$ with nonzero $u,v\in\mathbb R^3$. Since $J\ne J^{\mathsf T}$, the vectors $u$ and $v$ are not parallel, so $\ker J\cap\ker J^{\mathsf T}=v^\perp\cap u^\perp$ is a line $\mathbb R n$ with $n\ne0$. If $J\mathbf b\ne0$ or $J^{\mathsf T}\mathbf b\ne0$ the parameters are in `chiralRankOneInPlaneField`. Otherwise $\mathbf b\in\mathbb R n$ and $Jn=J^{\mathsf T}n=0$, which is `chiralPlanarNormalField`.

**Step 2: on every leaf one of the two criteria applies and holds.** Each row of the table is an expected result of the registry that has been verified on the periodic boundary. A verified result of this kind states that, for every parameter choice in the subdomain, the chain family is in the scope of the criterion and satisfies its criterion condition.

| Leaf | Criterion that applies and holds | Verification record |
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

**Step 3: conclusion.** The subdomain `all` contains $J=0$, $\mathbf b=0$, so it is nonempty. Given $(J,\mathbf b)$, step 1 gives a leaf that contains it, and the row of that leaf in step 2 gives a criterion of the two that applies to $H(J,\mathbf b)$ and holds. $\blacksquare$

**Exactly one.** The two criteria have the same scope, item by item, and [exclude each other](local_conserved_quantity_hierarchy_excludes_no_higher_local_charges.md) without extra hypotheses. So for every $(J,\mathbf b)$ both criteria apply to the periodic chain family and exactly one of the two criterion conditions holds.

**Lean correspondence.** Step 1 is `classify_contains` in [Classification/Domains.lean](../../Lean4QIntegrability/Results/SpinHalfNearestNeighbor/Classification/Domains.lean) and step 2 is `domain_claim` in [Classification/Periodic.lean](../../Lean4QIntegrability/Results/SpinHalfNearestNeighbor/Classification/Periodic.lean). The generated proposition is a `Criterion.Covers` of the two periodic criteria on `Model.range SpinHalfNearestNeighbor.periodic SpinHalfNearestNeighbor.all`. Its proof is in [Basic.lean](../../Lean4QIntegrability/Results/Relations/LocalConservedQuantityHierarchyAndNoHigherLocalChargesCoverSpinHalfNearestNeighbor/Basic.lean).

## Sources and rationale

Kind of rationale: a proof in this repository. The full derivation is in the “Proof” section.

The symmetric half of the classification follows Table 1 of `Sanatani2026a` together with Theorem 1 of `Sanatani2026b`, as the [model specification](../models/spin_half_nearest_neighbor.md) records. The six subdomains with nonsymmetric exchange are project subdomains, and their results are proved in this repository.
