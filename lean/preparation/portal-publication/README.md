# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Removing the stabilizer-state promise in uniform quantum state certification

## Original statement

    For every positive integer $n$ and every pure stabilizer target on $n$ qubits $P_\psi=|\psi\rangle\langle\psi|$, suppose $P_\psi$ is the only pure stabilizer state with its full uniform measurement data. Is $P_\psi$ then the only density operator with those data?
    
    Here full uniform measurement data consist of the probabilities
    $$p_\rho(U,b)=\langle b|U^{\otimes n}\rho (U^{\otimes n})^\dagger|b\rangle$$
    for every single-qubit unitary $U\in\mathrm{U}(2)$ and every labelled computational-basis outcome $b\in\{0,1\}^n$. In the hypothesis, every normalized stabilizer vector $\phi$ with $p_{P_\phi}(U,b)=p_{P_\psi}(U,b)$ for all $U,b$ must satisfy $P_\phi=P_\psi$. The conjectured conclusion asks that every positive semidefinite, trace-one $\rho$ with $p_\rho(U,b)=p_{P_\psi}(U,b)$ for all $U,b$ satisfy $\rho=P_\psi$.

## Source or original work

    Liang Mao, Yifei Wang, Yingfei Gu, and Chengshu Li. Certifying Quantum States with Uniform Measurements. ArXiv preprint, revised May 2026. Conjecture One in the Two Conjectures section, page two of the supplementary materials, page ten of the PDF.

## Definitions and assumptions

    A pure stabilizer state is the projector $P_v=|v\rangle\langle v|$ for a unit vector $v$ spanning the common $+1$ eigenspace of $n$ pairwise commuting signed Pauli strings. Each such string is an overall sign times a tensor product of factors from $I,X,Y,Z$. Equality of projectors identifies unit vectors up to global phase.
    
    Under the stabilizer promise, the supplementary materials ask whether the supplied state equals the target. For unrestricted inputs, uniqueness from the full data is equivalent to certification at arbitrary fidelity resolution. Given any $0<\delta<1$, there is some $0<\varepsilon<\delta$ and a finite independent-copy test that accepts when $F_\psi(\rho)>1-\varepsilon$ and rejects when $F_\psi(\rho)\le 1-\delta$, each with probability at least $2/3$, where $F_\psi(\rho)=\langle\psi|\rho|\psi\rangle$. Indeed, compactness separates the latter states from the target by finitely many outcome probabilities. Continuity then gives a sufficiently small near-target range, and repeated measurements estimate the separating probabilities. A distinct density operator with the same outcome laws would prevent this for an infidelity gap that includes that operator.
