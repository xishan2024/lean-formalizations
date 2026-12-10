# Exact POVM Steering Bound for High-Dimensional Werner States

[Proof map](ProofMap.md)

## Theorem 1: The single-copy threshold

For every local dimension $d\ge 2$ and visibility $0\le\eta\le 1$, the Werner state has a common local hidden-state model for all POVMs if and only if $\eta\le 1-1/d$. The model covers standard Borel outcome spaces. Above the threshold, rank-one projective measurements suffice.

[Lean proof](QuantumFormalizations/Werner/Threshold.lean): `WernerThreshold.werner_povm_steering_threshold`.

## Theorem 2: Two copies at the critical point

In every local dimension $d\ge 2$, the minimum number of critical Werner copies needed for steering is two. Projective measurements suffice. For $d\ge 3$, finitely many local basis measurements together with one two-outcome joint Bell measurement suffice.

- [Lean proof](QuantumFormalizations/Werner/TwoCopyTheorem.lean): `WernerThreshold.two_copy_critical_minimum`.
- [Finite measurement family](QuantumFormalizations/Werner/TwinFiniteFull.lean): `WernerThreshold.finite_basis_and_bell_no_model`.
- [Joint Bell outcome](QuantumFormalizations/Werner/TwoCopyWitness.lean): `WernerThreshold.eq13_exact` and `WernerThreshold.eq13_negativity`.

## Further results

- [Regular simplex POVM and its conditional spectrum](QuantumFormalizations/Werner/SimplexPOVM.lean), including the qutrit tetrahedron and the impossibility of simulating this POVM by a finite mixture of projective measurements with classical postprocessing.
- [Covariant response for arbitrary measurable outcome sets](QuantumFormalizations/Werner/CovariantPhysical.lean), including the probability kernel in Eq. (14) and its conditional operators.
- [Deterministic partitions](QuantumFormalizations/Werner/WernerRayPartition.lean) reproduce the critical assemblage for every finite-outcome POVM.
- [One parent POVM](QuantumFormalizations/Werner/WernerParentPOVM.lean) for the critical conditional effects and [Bell locality](QuantumFormalizations/Werner/WernerBellLocality.lean) throughout the single-copy unsteerable interval.
- [Separability of the two-qubit conditional operators](QuantumFormalizations/Werner/QubitConditionalSeparable.lean), [exact probability of the joint Bell outcome](QuantumFormalizations/Werner/BellOutcomeProbability.lean), and [finite-setting stability below critical visibility](QuantumFormalizations/Werner/TwinFiniteRobustness.lean).

## Build

With Lean 4.19.0 and the pinned Mathlib revision:

```sh
lake exe cache get
lake build
```

## Reference

Yu-Xuan Zhang and Jing-Ling Chen, [Exact POVM Steering Bound for High-Dimensional Werner States](https://arxiv.org/abs/2612.03902v1).
