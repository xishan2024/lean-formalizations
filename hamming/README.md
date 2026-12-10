# The Quantum Hamming Bound in Arbitrary Local Dimension

Lean 4 formalization accompanying [Yu-Xuan Zhang's paper](https://arxiv.org/abs/2606.22538v2).

The proof for local dimension at least four is included. The nonbinary assembly states the remaining qutrit bridge as an explicit hypothesis; it is not an unconditional qutrit proof. The finite certificate for correction radii 46–47 uses exact integer arithmetic with Lean's native evaluator.

To build, enter this directory and run `lake exe cache get` followed by `lake build`. Lean and Mathlib versions are pinned.
