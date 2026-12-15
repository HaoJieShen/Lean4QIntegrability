# Criterion overview

English | [中文](INDEX.zh.md)

After each merge, CI runs `python3 tasks/status.py --write` to generate this page from the criterion specifications in this directory. It is for browsing only. Each entry quotes the linked specification, which is the authoritative statement. To add a criterion, see [Submitting a criterion specification](README.md). Progress is tracked in [Current status](../../STATUS.md).

Criteria are grouped by label. A label records whether the literature calls models that satisfy the criterion integrable or nonintegrable. The condition and settings of a criterion that still needs a rigorous specification are provisional.

## Labeled integrable

### [Generalized Reshetikhin condition](generalized_reshetikhin_condition.md)

`GeneralizedReshetikhinCondition` · Lean declaration: `periodic` [`GeneralizedReshetikhinCondition.criterion`](../../Lean4QIntegrability/Criteria/GeneralizedReshetikhinCondition/Basic.lean)

A uniform periodic nearest-neighbor chain family satisfies the criterion when one two-site correction turns the sum of adjacent interaction commutators into a conserved quantity of exact range three on every sufficiently long allowed ring.

$$
h^{(2)}=h-\frac{\operatorname{Tr}_2 h}{d}\otimes I
          -I\otimes\frac{\operatorname{Tr}_1 h}{d}
          +\frac{\operatorname{Tr}h}{d^2}I\otimes I .
$$

| Input | On-site degrees of freedom | Boundary | Physical constraint | Interaction range |
| --- | --- | --- | --- | --- |
| `chainFamily` | Any | `periodic` | None | At most 2 consecutive sites |

### [Hierarchy of commuting local conserved quantities](local_conserved_quantity_hierarchy.md)

`LocalConservedQuantityHierarchy` · Lean declaration: `periodic` [`LocalConservedQuantityHierarchy.periodic`](../../Lean4QIntegrability/Criteria/LocalConservedQuantityHierarchy/Basic.lean); `openFree` [`LocalConservedQuantityHierarchy.openFree`](../../Lean4QIntegrability/Criteria/LocalConservedQuantityHierarchy/Basic.lean)

A finite-range chain family satisfies this criterion if it admits a hierarchy of pairwise commuting local conserved quantities of strictly increasing exact ranges on sufficiently long chains.

$$
   r<k(1),\qquad
   \forall a\in\mathbb N_{\ge1},\quad k(a)<k(a+1) \land 2k(a)\le B(a).
   
$$

| Input | On-site degrees of freedom | Boundary | Physical constraint | Interaction range |
| --- | --- | --- | --- | --- |
| `chainFamily` | Any | Any | None | Any |

### [Parametrized Reshetikhin condition](parametrized_reshetikhin_condition.md)

`ParametrizedReshetikhinCondition` · Lean declaration: `periodic` [`ParametrizedReshetikhinCondition.criterion`](../../Lean4QIntegrability/Criteria/ParametrizedReshetikhinCondition/Basic.lean)

A periodic chain family satisfies the criterion when one of its bond densities extends to a smooth curve satisfying a local commutator identity throughout a real interval.

$$
\mathcal D(H)=\{a\in\operatorname{Herm}(V^{\otimes2}) :
\forall N\in S,\ N\ge2\ \Longrightarrow\ Q_N[a]=H_N\}.
$$

| Input | On-site degrees of freedom | Boundary | Physical constraint | Interaction range |
| --- | --- | --- | --- | --- |
| `chainFamily` | Any | `periodic` | None | At most 2 consecutive sites |

### [Regular two-parameter R-matrix](regular_two_parameter_r_matrix.md)

`RegularTwoParameterRMatrix` · Lean declaration: `periodic` [`RegularTwoParameterRMatrix.criterion`](../../Lean4QIntegrability/Criteria/RegularTwoParameterRMatrix/Basic.lean)

One regular Yang–Baxter solution generates a common bond density for a periodic chain family.

$$
\mathcal D(H)=\left\{a\in E:a^\dagger=a,\quad
\forall N\in S,\ N\ge2\Rightarrow
\sum_{j=0}^{N-1}a_{j,(j+1)\bmod N}=H_N\right\}.
$$

| Input | On-site degrees of freedom | Boundary | Physical constraint | Interaction range |
| --- | --- | --- | --- | --- |
| `chainFamily` | Any | `periodic` | None | At most 2 consecutive sites |

### [Reshetikhin condition](reshetikhin_condition.md)

`ReshetikhinCondition` · Lean declaration: `periodic` [`ReshetikhinCondition.criterion`](../../Lean4QIntegrability/Criteria/ReshetikhinCondition/Basic.lean)

A uniform periodic nearest-neighbor chain satisfies the criterion if it admits a bond density whose double commutator on three sites is the difference of two translates of one two-site operator.

$$
\mathcal D(H)=
\left\{ h\in\operatorname{End}(V^{\otimes2})\ \middle|\
h^\dagger=h\ \land\
\bigl(\forall N\in S\cap\{2,3,\ldots\},\ Q_N[h]=H_N\bigr)
\right\}.
$$

| Input | On-site degrees of freedom | Boundary | Physical constraint | Interaction range |
| --- | --- | --- | --- | --- |
| `chainFamily` | Any | `periodic` | None | At most 2 consecutive sites |

### [Conserved quantity of exact range three](three_local_conserved_quantity.md)

`ThreeLocalConservedQuantity` · Lean declaration: `periodic` [`ThreeLocalConservedQuantity.criterion`](../../Lean4QIntegrability/Criteria/ThreeLocalConservedQuantity/Basic.lean)

A uniform periodic nearest-neighbor chain family passes this test if every sufficiently long allowed chain admits a self-adjoint conserved quantity of exact range three.

$$
\exists B\in\mathbb N,\ B\ge 6,\quad
\forall N\in S,\ N\ge B\ \Longrightarrow\
\exists Q\in\mathcal L_{N,3}\setminus\mathcal L_{N,2},\quad
Q^\dagger=Q\ \land\ [H_N,Q]=0 .
$$

| Input | On-site degrees of freedom | Boundary | Physical constraint | Interaction range |
| --- | --- | --- | --- | --- |
| `chainFamily` | Any | `periodic` | None | At most 2 consecutive sites |

## Labeled nonintegrable

### [Hokkyo nonintegrability criterion](hokkyo_nonintegrability.md)

`HokkyoNonintegrability` · Lean declaration: `periodic` [`HokkyoNonintegrability.criterion`](../../Lean4QIntegrability/Criteria/HokkyoNonintegrability/Basic.lean)

On a periodic nearest-neighbor chain with injective bond interaction and two-local uniqueness, this criterion tests whether the commutator of every operator of exact range three with the Hamiltonian has range greater than two on all sufficiently long rings.

$$
\exists B\in\mathbb N,\quad B\ge6\quad\land\quad
\forall N\in S,\quad N\ge B\ \Longrightarrow\
\bigl(\forall Q\in\mathcal L_{N,3},\quad
[H_N,Q]\in\mathcal L_{N,2}\ \Longrightarrow\ Q\in\mathcal L_{N,2}\bigr).
$$

| Input | On-site degrees of freedom | Boundary | Physical constraint | Interaction range |
| --- | --- | --- | --- | --- |
| `chainFamily` | Any | `periodic` | None | At most 2 consecutive sites |

### [Absence of local conserved quantities beyond the interaction range](no_higher_local_charges.md)

`NoHigherLocalCharges` · Lean declaration: `periodic` [`NoHigherLocalCharges.periodic`](../../Lean4QIntegrability/Criteria/NoHigherLocalCharges/Basic.lean); `openFree` [`NoHigherLocalCharges.openFree`](../../Lean4QIntegrability/Criteria/NoHigherLocalCharges/Basic.lean)

A finite-range chain family satisfies this criterion if, at every fixed local range and on all sufficiently long chains, every conserved quantity of that range can be written as a sum of terms within the interaction range of the Hamiltonian.

$$
\forall\, k\in\mathbb N,\ k>r,\quad
\exists\, B\in\mathbb N,\quad
\forall\, N\in\Lambda,\ N\ge B,\quad
\forall\, Q\in\mathcal L_{N,k},\qquad
[H_N,Q]=0\ \Longrightarrow\ Q\in\mathcal L_{N,r}.
$$

| Input | On-site degrees of freedom | Boundary | Physical constraint | Interaction range |
| --- | --- | --- | --- | --- |
| `chainFamily` | Any | Any | None | Any |
