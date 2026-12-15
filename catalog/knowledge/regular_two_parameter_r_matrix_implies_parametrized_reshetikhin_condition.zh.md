# 双参数正则 R 矩阵蕴含参数化 Reshetikhin 条件

[English](regular_two_parameter_r_matrix_implies_parametrized_reshetikhin_condition.md) | 中文

稳定 ID 为 `RegularTwoParameterRMatrixImpliesParametrizedReshetikhinCondition`。[双参数正则 R 矩阵判据](../criteria/regular_two_parameter_r_matrix.zh.md)（`RegularTwoParameterRMatrix`）蕴含[参数化 Reshetikhin 条件](../criteria/parametrized_reshetikhin_condition.zh.md)（`ParametrizedReshetikhinCondition`）（`implies`）。

## 适用范围

考虑 `RegularTwoParameterRMatrix` 适用范围内的任意周期链族 $H$。单点维数下界、允许链长无上界和共同自伴键密度已保证它落在 `ParametrizedReshetikhinCondition` 的适用范围内。后者对 $H_1$ 没有限制。

## 前提

无额外前提。

## 结论

若起点判据成立，其生成的密度在见证的整个实区间上满足参数化局域恒等式，故终点判据成立。

## 证明

对 $D_\rho^2$ 上的见证令 $C=PR$，记 $A(v)=\partial_1 C(v,v)$。沿对角线把微分作用在 $(1,0)$ 上，由联合全纯性知 $A$ 全纯。故 $h(t)=-iA(t)$ 在 $(-\rho,\rho)$ 上光滑，且 $\dot h(t)=-iA'(t)$。区间上的自伴性及 $h(0)\in\mathcal D(H)$ 由起点判据给出。

在此区间固定 $t$。记 $F(v)=C(v,t)$，$L=F_{12}$，$Q=F_{23}$，$X=A_{12}$，$Y=A_{23}$。对下式

$$
C_{23}(u,v)L(u)Q(v)=L(v)Q(u)C_{12}(u,v)
$$

在 $u=v$ 处对 $u$ 求导。由 $C(v,v)=1$，对每个 $v\in D_\rho$ 得到 Sutherland 恒等式

$$
Y LQ + L'Q = LQ' + LQ X.
$$

以下均固定 $t$，对 $v$ 求导后在 $v=t$ 处取值。记 $D=A'$，$E=A''$，$B=F''$，$T=F'''$。此时 $F=1$，$F'=A$。求一次导数得

$$
D_{23}+Y(X+Y)+B_{12}+XY=XY+B_{23}+(X+Y)X+D_{12}.
$$

因此 $c=B-D-A^2$ 满足 $c_{12}=c_{23}$。固定任意基指标 $j$，取 $(a,b,j)$ 与 $(p,q,j)$ 间的矩阵元，得 $c_{ab,pq}=\delta_{ap}c_{bj,qj}=\delta_{ap}\delta_{bq}c_{jj,jj}$，故 $c$ 是标量算符。记 $S=X+Y$，$U=B_{12}+2XY+B_{23}$，求二阶导数得

$$
\begin{aligned}
&E_{23}+2D_{23}S+YU+T_{12}+2B_{12}Y+XB_{23}\\
&= B_{12}Y+2XB_{23}+T_{23}+UX+2SD_{12}+E_{12}.
\end{aligned}
$$

代入 $B=D+A^2+c$，按原次序合并各乘积。令 $W=T-E-2DA-AD-A^3-3cA$，整理得

$$
[S,[X,Y]]-[X,D_{12}]-[X,D_{23}]-[Y,D_{12}]=W_{23}-W_{12}.
$$

两边乘以 $i$，在该 $t$ 处取 $K=iW$ 即得所需恒等式

$$
[h_{12}+h_{23},[h_{12},h_{23}]]
+i([h_{12},\dot h_{12}]+[h_{12},\dot h_{23}]+[h_{23},\dot h_{12}])
=K_{23}-K_{12}.
$$

## 来源与依据

以上推导为本库给出的证明。可对照 Jon Links、Huan-Qiang Zhou、Ross H. McKenzie 和 Mark D. Gould 的 `Links2001`，[式 (10)–(12)](https://arxiv.org/pdf/cond-mat/0011368v2#page=3)。此处保留标量项并采用自伴归一化。[Lean 证明](../../Lean4QIntegrability/Results/Relations/RegularTwoParameterRMatrixImpliesParametrizedReshetikhinCondition/Periodic.lean) · [验收记录](../results/RegularTwoParameterRMatrixImpliesParametrizedReshetikhinCondition_periodic.json)
