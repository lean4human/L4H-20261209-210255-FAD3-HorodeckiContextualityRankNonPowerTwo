# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    A quantum behavior with contextuality rank not a power of two

## Original statement

    Construct a quantum behavior $P$ whose rank of contextuality $\operatorname{RC}(P)$ differs from $2^n$ for every integer $n\ge 0$. It suffices to give a finite-dimensional realization with binary outcomes and a nonempty finite family of nonempty contexts.

## Source or original work

    Karol Horodecki et al., The rank of contextuality, arXiv:2205.10307v1 (20 May 2022). Journal version: New Journal of Physics 25 (2023), 073003, DOI 10.1088/1367-2630/acdf78. § IX, “Concluding Remarks,” p. 13 (PDF p. 13), right column, final paragraph before Acknowledgments, first sentence, beginning “Finally, it would be interesting to construct a quantum behavior”.

## Definitions and assumptions

    In the finite binary formulation, $V$ is the set of observable labels and each context $X$ lists distinct labels in $V$ in a chosen order. The behavior $P(a\mid X)$ gives the joint outcome law for each context. A quantum realization uses a complex density matrix $\rho$ and Hermitian involutions $O_v$ that commute within each context. Encode the signs $+1,-1$ by the bits $0,1$, respectively. The Born probabilities are
    
    $$
    P(a\mid X)=\operatorname{tr}\!\left(\rho \prod_{v\in X}\frac{I+(-1)^{a_v}O_v}{2}\right).
    $$
    
    A noncontextual behavior $N$ on the same scenario is given by the marginals of a single probability law on global assignments $g\colon V\to\{0,1\}$. The rank $\operatorname{RC}(P)$ is the least cardinality of a finite set $S$ of such behaviors for which every context $X$ has some $N\in S$ satisfying $N(a\mid X)=P(a\mid X)$ for all outcomes $a$ at $X$. The chosen $N$ can depend on $X$.
