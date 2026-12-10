# The Quantum Hamming Bound in Arbitrary Local Dimension

Lean proof accompanying Yu-Xuan Zhang and Jing-Ling Chen,
[Degeneracy Cannot Violate the Quantum Hamming Bound](https://arxiv.org/abs/2606.15558v1)
and [The Quantum Hamming Bound in Arbitrary Local Dimension](https://arxiv.org/abs/2606.22538v2).

## Theorem

Let an exact quantum subspace code on $n$ sites have local dimension
$q\ge 2$, code dimension $K\ge 2$, and distance at least $d$.
For every nonnegative integer $t$ with $2t<d$,
$$
K\sum_{j=0}^{t}\binom{n}{j}(q^2-1)^j \le q^n.
$$
The code need not be pure or additive.

[One Lean theorem](QuantumFormalizations/HammingBound/HammingVerifiedFinal.lean):
`QuantumFormalizations.HammingBound.physicalCode_hamming`.
The split $q=2$ versus $q\ge 3$ is internal to the proof.

## Binary length bound

[Binary length theorem](QuantumFormalizations/HammingBound/RainsPhysicalLength.lean):
a nontrivial binary code correcting $t$ errors has $n\ge 6t-1$.
The project proves this consequence of Rains’ shadow-enumerator method using the
physical spin flip, the two polynomial expansions at the critical forbidden
length, and padding by fixed ancillary qubits. The unified theorem takes no
external mathematical hypothesis for this length bound.

## Proof structure

- [Binary critical shell inequality](QuantumFormalizations/HammingBound/BinaryVerifiedFinal.lean):
  both initial separations, the Lloyd decrement and normalized length reduction, the node–edge
  bounds and their exact polynomial certificates, and all exceptional shells.
- [Nonbinary theorem](QuantumFormalizations/HammingBound/QutritVerifiedFinal.lean):
  the qutrit case and local dimensions $q\ge4$.
- [Common physical-code formulation and MacWilliams reduction](QuantumFormalizations/HammingBound/PhysicalFramePolynomial.lean).

The [proof map](PROOF-MAP.md) connects the supplement sections to Lean definitions and theorems.

## Build

Lean 4.19.0 and the Mathlib revision in `lake-manifest.json` are pinned.
From this directory run:

```sh
lake exe cache get
bash verify-serial.sh
```
