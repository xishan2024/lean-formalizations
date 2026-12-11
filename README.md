# The Quantum Hamming Bound in Arbitrary Local Dimension

- Yu-Xuan Zhang and Jing-Ling Chen, [Degeneracy Cannot Violate the Quantum Hamming Bound](https://arxiv.org/abs/2606.15558v1).
- Yu-Xuan Zhang and Jing-Ling Chen, [The Quantum Hamming Bound in Arbitrary Local Dimension](https://arxiv.org/abs/2606.22538v2).

## Quantum Hamming bound

Let `((n, K, d))_q` be an exact quantum subspace code with local dimension $q\ge 2$,
code dimension $K\ge 2$, and minimum distance at least $d$. For every integer $t\ge 0$
with $2t<d$,
$$
K\sum_{j=0}^{t}\binom{n}{j}(q^2-1)^j \le q^n.
$$
The code need not be pure or additive.

[Lean proof](QuantumFormalizations/HammingBound/HammingTheorem.lean)

## Rains's length bound

An exact binary quantum subspace code of dimension $K\ge 2$ that corrects $t$ errors
has length $n\ge 6t-1$.

[Lean proof](QuantumFormalizations/HammingBound/RainsPhysicalLength.lean) ·
[Quantum Shadow Enumerators](https://arxiv.org/abs/quant-ph/9611001)

## Proof structure

- [Common reduction](QuantumFormalizations/HammingBound/PhysicalFramePolynomial.lean): quantum weight enumerators and the MacWilliams identity.
- [Binary case](QuantumFormalizations/HammingBound/BinaryShellBounds.lean): the Lloyd polynomial, length reduction, and node–edge bounds.
- [Nonbinary case](QuantumFormalizations/HammingBound/NonbinaryCodeBound.lean): Jacobi estimates for $q\ge 4$ and the filtered Lloyd polynomial for $q=3$.

[Proof map by section of the two papers](PROOF-MAP.md)

## Build

With Lean 4.35.0, run from this directory:

```sh
lake exe cache get
lake build Solution
lake env lean verification/axioms.lean
```
