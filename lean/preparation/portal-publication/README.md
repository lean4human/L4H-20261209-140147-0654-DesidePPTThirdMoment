# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Does the Deside–Kala–Cerf third-moment realignment criterion detect PPT entanglement?

## Original statement

    For every positive integer $d$, does every density matrix on $\mathbb{C}^d\otimes\mathbb{C}^d$ with positive partial transpose satisfy the third-moment realignment bound (D17)?
    
    $$
    3r_1r_2-2r_3+\left|w_1^3-3w_1w_2+2w_3\right|\le 1.
    $$
    
    A PPT state with left-hand side strictly greater than one would violate the separability bound.

## Source or original work

    Serge Deside, Vojtěch Kala, and Nicolas J. Cerf, Entanglement detection from moments of the realigned state: application to continuous-variable quantum systems, arXiv:2611.17021v1 (2026). § VI (p. 11) and Appendix D, equation (D17) (p. 15).

## Definitions and assumptions

    Use the fixed product basis of $\mathbb{C}^d\otimes\mathbb{C}^d$. The density matrix $\rho$ is positive semidefinite and has trace one. Its partial transpose on the second factor has entries $(\rho^{T_B})_{(i,j),(k,\ell)}=\rho_{(i,\ell),(k,j)}$ and must be positive semidefinite.
    
    The realigned matrix is defined by $R(\rho)_{(i,k),(j,\ell)}=\rho_{(i,j),(k,\ell)}$. For $n=1,2,3$, write $r_n=\sum_s \sigma_s(R(\rho))^n$, with all singular values counted with multiplicities, and $w_n=\operatorname{Re}\operatorname{Tr}(R(\rho)^n)$. Appendix A shows that these power traces are real on density matrices.
