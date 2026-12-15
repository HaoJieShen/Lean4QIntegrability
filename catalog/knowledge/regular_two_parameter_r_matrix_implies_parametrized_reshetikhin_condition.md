# A regular two-parameter R-matrix implies the parametrized Reshetikhin condition

English | [中文](regular_two_parameter_r_matrix_implies_parametrized_reshetikhin_condition.zh.md)

Stable ID: `RegularTwoParameterRMatrixImpliesParametrizedReshetikhinCondition`. The [regular two-parameter R-matrix criterion](../criteria/regular_two_parameter_r_matrix.md) (`RegularTwoParameterRMatrix`) implies the [parametrized Reshetikhin condition](../criteria/parametrized_reshetikhin_condition.md) (`ParametrizedReshetikhinCondition`) (`implies`).

## Scope

Consider any periodic chain family $H$ in the scope of `RegularTwoParameterRMatrix`. The dimension bound, unbounded allowed lengths and common Hermitian bond density already give the scope of `ParametrizedReshetikhinCondition`. The latter leaves $H_1$ unrestricted.

## Hypotheses

There are no extra hypotheses.

## Conclusion

If the source criterion holds, the density it generates satisfies the parametrized local identity on the entire real interval of the witness. Thus the target criterion holds.

## Proof

Let $C=PR$ for a witness on $D_\rho^2$. Put $A(v)=\partial_1 C(v,v)$. Joint holomorphy makes $A$ holomorphic, by evaluating the differential at $(1,0)$ along the diagonal. Hence $h(t)=-iA(t)$ is smooth on $(-\rho,\rho)$, with $\dot h(t)=-iA'(t)$. The source supplies self-adjointness there and $h(0)\in\mathcal D(H)$.

Fix $t$ in this interval. Write $F(v)=C(v,t)$, $L=F_{12}$, $Q=F_{23}$, $X=A_{12}$ and $Y=A_{23}$. Differentiate

$$
C_{23}(u,v)L(u)Q(v)=L(v)Q(u)C_{12}(u,v)
$$

with respect to $u$ at $u=v$. Since $C(v,v)=1$, we obtain the Sutherland identity for every $v\in D_\rho$,

$$
Y LQ + L'Q = LQ' + LQ X.
$$

For the remaining derivatives, hold $t$ fixed, differentiate with respect to $v$ and evaluate at $v=t$. Write $D=A'$, $E=A''$, $B=F''$, $T=F'''$. In particular $F=1$ and $F'=A$. Differentiating once gives

$$
D_{23}+Y(X+Y)+B_{12}+XY=XY+B_{23}+(X+Y)X+D_{12}.
$$

Thus $c=B-D-A^2$ satisfies $c_{12}=c_{23}$. Fix any basis index $j$. Matrix elements between $(a,b,j)$ and $(p,q,j)$ give $c_{ab,pq}=\delta_{ap}c_{bj,qj}=\delta_{ap}\delta_{bq}c_{jj,jj}$, so $c$ is scalar. The second derivative, with $S=X+Y$ and $U=B_{12}+2XY+B_{23}$, gives

$$
\begin{aligned}
&E_{23}+2D_{23}S+YU+T_{12}+2B_{12}Y+XB_{23}\\
&= B_{12}Y+2XB_{23}+T_{23}+UX+2SD_{12}+E_{12}.
\end{aligned}
$$

Substitute $B=D+A^2+c$ and collect products in their original order. For $W=T-E-2DA-AD-A^3-3cA$ this yields

$$
[S,[X,Y]]-[X,D_{12}]-[X,D_{23}]-[Y,D_{12}]=W_{23}-W_{12}.
$$

Multiplication by $i$ gives the required identity with $K=iW$ at this $t$,

$$
[h_{12}+h_{23},[h_{12},h_{23}]]
+i([h_{12},\dot h_{12}]+[h_{12},\dot h_{23}]+[h_{23},\dot h_{12}])
=K_{23}-K_{12}.
$$

## Sources and rationale

The proof above is specific to this repository. Compare Jon Links, Huan-Qiang Zhou, Ross H. McKenzie and Mark D. Gould, `Links2001`, [Eqs. (10)–(12)](https://arxiv.org/pdf/cond-mat/0011368v2#page=3). Here the calculation keeps the scalar term and uses the self-adjoint normalization. [Lean proof](../../Lean4QIntegrability/Results/Relations/RegularTwoParameterRMatrixImpliesParametrizedReshetikhinCondition/Periodic.lean) · [Verification](../results/RegularTwoParameterRMatrixImpliesParametrizedReshetikhinCondition_periodic.json)
