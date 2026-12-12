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

## Source attribution

Authors: Liang Mao, Yifei Wang, Yingfei Gu, Chengshu Li

Location: Conjecture One in the Two Conjectures section, page two of the supplementary materials, page ten of the PDF.

Mao, Wang, Gu, and Li posed the conjecture and proved identification of the even-chain example under the stabilizer promise in the following supplementary section. Their first theorem gives a certification guarantee for the odd open chain with arbitrary input density operators.

Previous manuscript commit: `eb03f161a4310aeef8637f51e3302339694ef8d7`

## 中文题面

对每个正整数 $n$ 和每个 $n$ 量子比特的纯稳定子目标态 $P_\psi=|\psi\rangle\langle\psi|$，假设在所有纯稳定子态中，只有 $P_\psi$ 具有它的完整一致测量数据。那么，在所有密度算符中，是否也只有 $P_\psi$ 具有这些数据？

完整一致测量数据包括以下概率
$$p_\rho(U,b)=\langle b|U^{\otimes n}\rho (U^{\otimes n})^\dagger|b\rangle$$
其中 $U\in\mathrm{U}(2)$ 遍历所有单量子比特酉矩阵，$b\in\{0,1\}^n$ 遍历所有保留比特位置标签的计算基测量结果。前提要求每个满足对所有 $U,b$ 均有 $p_{P_\phi}(U,b)=p_{P_\psi}(U,b)$ 的归一化稳定子向量 $\phi$ 都给出 $P_\phi=P_\psi$。猜想的结论要求每个满足对所有 $U,b$ 均有 $p_\rho(U,b)=p_{P_\psi}(U,b)$ 的半正定、迹为一的 $\rho$ 都等于 $P_\psi$。
