# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Tavakoli et al.’s question on the score bound with biseparable measurement operators

## Original statement

    In the game defined below, is it true that for every $n,d\ge 2$, every integer $0\le k\le d^n$, and every allowed strategy, if at least $k$ outcome operators $M_b$ are biseparable, then
    $$
    \mathcal A_{n,d}\le \frac{d^n-k+k/d}{d^n}\,?
    $$
    A positive answer would imply that any strategy scoring strictly above this threshold uses at least $d^n-k+1$ genuinely multipartite entangled outcome operators.

## Source or original work

    Tavakoli, Abbott, Renou, Gisin and Brunner, Semi-device-independent characterisation of multipartite entangled states and measurements, first arXiv version, page four of the PDF, first open question in the Conclusion.

## Definitions and assumptions

    There are $n$ parties with arbitrary positive local input dimensions $h_1,\dots,h_n$. The shared state $\rho$ is positive semidefinite with trace one on $\bigotimes_{i=1}^n\mathbb C^{h_i}$. Each party $i$ receives independent uniform inputs $x_i,y_i\in\mathbb Z/d\mathbb Z$ and applies an arbitrary completely positive trace-preserving map $\mathcal T^{(i)}_{x_i,y_i}$ from its input system to a $d$-dimensional system, using only its own inputs. The receiver performs an arbitrary positive operator-valued measure $\{M_b\}_{b\in(\mathbb Z/d\mathbb Z)^n}$ on $(\mathbb C^d)^{\otimes n}$, with $M_b\succeq0$ and $\sum_b M_b=I$.
    
    The winning outcome $C(x,y)$ satisfies $C_1(x,y)=\sum_{i=1}^n x_i$ and $C_j(x,y)=y_j-y_1$ for $2\le j\le n$, with all arithmetic modulo $d$. The score is the uniform average winning probability
    $$
    \mathcal A_{n,d}
     =\frac{1}{d^{2n}}\sum_{x,y\in(\mathbb Z/d\mathbb Z)^n}
     \operatorname{tr}\!\left[
     \left(\bigotimes_{i=1}^n\mathcal T^{(i)}_{x_i,y_i}\right)(\rho)\,M_{C(x,y)}
     \right].
    $$
    
    An outcome operator is biseparable if it is a finite sum $M_b=\sum_{\ell=1}^L P_\ell\otimes Q_\ell$, where each $\varnothing\ne S_\ell\subsetneq\{1,\dots,n\}$ determines a bipartition, and $P_\ell$ and $Q_\ell$ are positive semidefinite operators on the output factors in $S_\ell$ and its complement, respectively. Products are identified with operators on the full output space by reordering the tensor factors. The bipartition may vary with the summand and outcome. Genuine multipartite entanglement of an outcome operator means failure of this decomposition.
    
    If arbitrary input dimensions include infinite-dimensional input spaces, local finite-dimensional compressions of trace-class shared states and continuity of the score give the same bound from the finite-dimensional formulation.
