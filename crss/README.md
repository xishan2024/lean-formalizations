# Purity in the CRSS Linear Program

Lean proofs accompanying [Purity in the CRSS Linear Program](https://doi.org/10.5281/zenodo.25009587), by Yu-Xuan Zhang. The results concern formal weight enumerators of the CRSS linear program, not their realization by quantum codes.

## Theorems

- **Counterexample to the original purity conjecture.** At length $121$ and distance $41$, the maximum feasible real dimension is attained and lies in $[4/3,2)$. No feasible enumerator is pure at any positive dimension. [Lean proof](QuantumFormalizations/CRSS/OriginalMaximum.lean)
- **Distance three.** For every $n\ge 5$, the residue-class formula gives the attained maximum dimension, and every optimal enumerator is pure. The optimizer need not be unique: at $n=10$, there are two distinct pure optimizers with $q=128/3$. [Maximum and purity](QuantumFormalizations/CRSS/DistanceThreeTable.lean) · [Nonuniqueness](QuantumFormalizations/CRSS/DistanceThreeNonunique.lean)
- **Distance four.** For $n\ge 10$, the formula gives the attained maximum dimension, and every optimal enumerator is pure. For $n\le 9$, no dimension $K>1$ is feasible. [Maximum and purity](QuantumFormalizations/CRSS/DistanceFour.lean) · [Short lengths](QuantumFormalizations/CRSS/DistanceFourShort.lean)

## Build

With Lean 4.19.0, run `lake exe cache get` and then `lake build` from this directory.
