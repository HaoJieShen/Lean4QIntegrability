# Model overview

English | [中文](INDEX.zh.md)

After each merge, CI runs `python3 tasks/status.py --write` to generate this page from the model specifications in this directory. It is for browsing only. Each entry quotes the linked specification, which is the authoritative statement. To add a model, see [Submitting a model specification](README.md). Progress is tracked in [Current status](../../STATUS.md).

## [Uniform nearest-neighbor spin-1/2 chain](spin_half_nearest_neighbor.md)

`SpinHalfNearestNeighbor` · Lean declaration: `periodic` [`SpinHalfNearestNeighbor.periodic`](../../Lean4QIntegrability/Models/SpinHalfNearestNeighbor/Basic.lean); `openFree` [`SpinHalfNearestNeighbor.openFree`](../../Lean4QIntegrability/Models/SpinHalfNearestNeighbor/Basic.lean)

A spin-1/2 chain with an arbitrary real exchange matrix on oriented nearest-neighbor bonds and a uniform magnetic field.

$$
H_N=\sum_j\left(
  \sum_{\alpha,\beta\in\{x,y,z\}} J_{\alpha\beta}\,\sigma_j^\alpha\sigma_{j+1}^\beta
  +\sum_{\alpha\in\{x,y,z\}} b_\alpha\,\sigma_j^\alpha
\right).
$$

| On-site degrees of freedom | Boundary | Physical constraint | Interaction range | Allowed sizes |
| --- | --- | --- | --- | --- |
| `spinHalf` | `periodic`, `openFree` | None | 2 consecutive sites | `periodic` $N\ge2$, `openFree` $N\ge1$ |

Subdomains: `symmetricExchange`, `nonsymmetricExchange`, `chiralFullRankAxial`, `chiralFullRankNonaxial`, `chiralPlanarNormalField`, `rankTwoDifferentKernels`, `chiralRankOneInPlaneField`, `chiralRankTwoInPlaneField`, `freeSpins`, `isingLongitudinal`, `isingTransverse`, `isingMixed`, `xyNormalField`, `xyInPlaneComponent`, `xxx`, `xxzAxialField`, `xxzOffAxisField`, `xyzZeroField`, `xyzNonzeroField`, `all`

## [Uniform nearest-neighbor spin-1 chain](spin_one_nearest_neighbor.md)

`SpinOneNearestNeighbor` · Lean declaration: `openFree` [`SpinOneNearestNeighbor.openFree`](../../Lean4QIntegrability/Models/SpinOneNearestNeighbor/Basic.lean); `periodic` [`SpinOneNearestNeighbor.periodic`](../../Lean4QIntegrability/Models/SpinOneNearestNeighbor/Basic.lean)

A spin-1 chain with a general real coupling between eight traceless Hermitian operators on adjacent sites and a uniform single-site potential.

$$
H_N=\sum_j\left(\sum_{a,b=1}^{8}K_{ab}\,T_{a,j}T_{b,j+1}+\sum_{a=1}^{8}v_aT_{a,j}\right).
$$

| On-site degrees of freedom | Boundary | Physical constraint | Interaction range | Allowed sizes |
| --- | --- | --- | --- | --- |
| `spinOne` | `periodic`, `openFree` | None | 2 consecutive sites | `periodic` $N\ge2$, `openFree` $N\ge1$ |

Subdomains: `nonsymmetricExchange`, `symmetricMultipolar`, `symmetricBilinear`, `freeSpins`, `rankOneCommonProjector`, `rankOneNoCommonProjector`, `rankTwoEqualMagnitude`, `rankTwoUnequalMagnitude`, `rankThree`

## [XXZ chain](xxz.md)

`XXZ` · Lean declaration: `periodic` [`XXZ.periodic`](../../Lean4QIntegrability/Models/XXZ/Basic.lean); `openFree` [`XXZ.openFree`](../../Lean4QIntegrability/Models/XXZ/Basic.lean)

A spin-1/2 chain with nearest-neighbor XXZ exchange and a longitudinal field that may vary by site, containing the zero-field XX and XXX chains and the staggered-field chain.

$$
H_N=\sum_j\bigl(X_jX_{j+1}+Y_jY_{j+1}+\Delta Z_jZ_{j+1}+h_{N,j}Z_j\bigr)
$$

| On-site degrees of freedom | Boundary | Physical constraint | Interaction range | Allowed sizes |
| --- | --- | --- | --- | --- |
| `spinHalf` | `periodic`, `openFree` | None | 2 consecutive sites | $N\ge1$ |

Subdomains: `zeroField`, `xx`, `xxx`, `zeroFieldEasyPlane`, `staggeredField`
