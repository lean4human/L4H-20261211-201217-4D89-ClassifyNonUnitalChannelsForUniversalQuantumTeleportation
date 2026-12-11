# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Which non-unital qubit channels enable universal quantum teleportation?

## Original statement

    Classify all non-unital qubit channels whose action on one half of a non-maximally entangled two-qubit pure state yields a shared resource useful for universal quantum teleportation (UQT). Prove the following classification in the Schmidt coordinates of the input.
    
    Write the input as $|\Psi_a\rangle=\sqrt{a}|00\rangle+\sqrt{1-a}|11\rangle$, with $1/2<a<1$. For the channel $\Phi$ on Bob's qubit, take its real Bloch matrix $M$ and displacement $b$, in Pauli order $X,Y,Z$ with indices $1,2,3$, given by
    $$
    M_{ij}=\tfrac12\operatorname{Re}\operatorname{Tr}\!\bigl(\Phi(\sigma_j)\sigma_i\bigr),
    \qquad
    b_i=\tfrac12\operatorname{Re}\operatorname{Tr}\!\bigl(\Phi(I_2)\sigma_i\bigr).
    $$
    With $c=2\sqrt{a(1-a)}$ and $r=2a-1$, form the real matrix with the three indicated columns
    $$
    Q=\begin{bmatrix}cM_{\cdot 1}&cM_{\cdot 2}&M_{\cdot 3}+rb\end{bmatrix},
    \qquad G=Q^{\mathsf T}Q, \qquad s=G_{11}.
    $$
    For every such $a$ and every such $\Phi$, the shared output is useful for UQT if and only if
    $$
    G=sI_3,\qquad s>\tfrac19,\qquad \det Q>0.
    $$

## Source or original work

    Arkaprabha Ghosal, Debarshi Das and Subhashish Banerjee. Characterizing qubit channels in the context of quantum teleportation. Physical Review A 103, 052422 (2021). DOI 10.1103/PhysRevA.103.052422. arXiv 2102.02054v2. Section Seven, printed and PDF page sixteen, final sentence of the first paragraph in the right column.

## Definitions and assumptions

    The map $\Phi$ ranges over all completely positive trace-preserving qubit channels with $\Phi(I_2)\ne I_2$. Equivalently, take an arbitrary finite family of complex two-by-two Kraus matrices with
    $$
    \Phi(A)=\sum_k K_k A K_k^\dagger,\qquad
    \sum_k K_k^\dagger K_k=I_2,\qquad \sum_k K_kK_k^\dagger\ne I_2.
    $$
    Alice's qubit is kept, so the shared output is $\rho_{a,\Phi}=(\operatorname{id}\otimes\Phi)(|\Psi_a\rangle\langle\Psi_a|)$. For a two-qubit state $\rho$, usefulness for UQT means maximal average fidelity strictly greater than $2/3$ and zero fidelity deviation in the optimal protocol. In the paper's canonical form this is equivalent to the existence of single-qubit unitaries $U,V$ and a real $t>1/3$ such that, for $\rho'=(U\otimes V)\rho(U\otimes V)^\dagger$,
    $$
    T(\rho')=-t I_3,\qquad T(\rho')_{ij}=\operatorname{Re}\operatorname{Tr}\!\bigl(\rho'(\sigma_i\otimes\sigma_j)\bigr).
    $$
