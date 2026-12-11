# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    An exact five-point negative-type counterexample to negative-weight deletion

## Original statement

    Let $b_0=(0,0,0,0,0)$, $b_1=(1,1,0,0,1)$, $b_2=(0,0,1,0,1)$, $b_3=(0,1,0,1,1)$, $b_4=(0,0,1,1,1)$, let $H$ be the $5\times5$ Hamming distance matrix of these points, $c=\log(20/19)$, $d(i,j)=cH_{ij}$, and $Z_{ij}=e^{-d(i,j)}=(19/20)^{H_{ij}}$. Then: (i) $d$ is of negative type, i.e. there are a Euclidean space and a map $\varphi$ with $\|\varphi(i)-\varphi(j)\|=\sqrt{d(i,j)}$; (ii) every nonempty principal submatrix of $Z$ is positive definite; (iii) the deletion procedure (start with $A=X$, solve $Z_Aw_A=\mathbf 1_A$ and extend by zero; if some coordinate is negative replace $A$ by $\{i:w_i>0\}$ and repeat; at the first nonnegative solve return $p=w/\sum_i w_i$) makes exactly two solves, on $X$ and then on $\{0,1,4\}$, and returns $p=\frac1{61601}(15961,22820,0,0,22820)$; (iv) with $E(p)=p^TZp$ and $p'=\frac{999}{1000}p+\frac1{1000}e_3=\frac1{61601000}(15945039,22797180,0,61601,22797180)$, both probability vectors, $E(p)-E(p')=\frac{1707687919}{246404000000000}>0$. So $p$ is not diversity-maximizing (a minimizer of $E$ on the simplex).

## Source or original work

    The cited manuscript, version 2.

## Definitions and assumptions

    None beyond the fixed data.
