# Formal quantum weight enumerators

These modules formalize the real CRSS linear program. The coefficient vectors
are formal weight enumerators; there is no claim that a feasible vector is
realized by a quantum code.

* OriginalMaximum: at length 121 and distance 41, the maximum real dimension
  is attained, lies in [4/3,2), and no feasible enumerator at any positive
  dimension is pure. OriginalCertificate independently checks the integer
  arithmetic for the rational witness, both residue vectors, and the two
  exact transform identities.
* DistanceThreeTable: for every length n ≥ 5, the residue-class formula gives
  an attained maximum dimension, and every optimal enumerator is pure. The
  finite certificates cover 5 ≤ n < 256; the remainder uses quadratic
  residue-grid signs and weighted Krawtchouk estimates.
* DistanceThreeNonunique: at n=10, there are two distinct pure optimizers.
  Their q value is 128/3. This is the correction to the uniqueness claim
  in the first draft of the note.
* DistanceFour: for every length n ≥ 10, the tabulated residue-class formula
  (with the exceptional n = 12 value) gives an attained maximum dimension
  greater than one, and every optimal enumerator is pure. The finite
  certificates cover 10 ≤ n < 512. At every larger length, the primal and
  dual polynomial identities, parity-grid cubic signs, and high-row bounds
  are proved symbolically.
* DistanceFourShort: at n ≤ 9 no dimension K > 1 is feasible. The short
  length certificates are checked by kernel reduction.

The generation scripts emit exact certificate data and, for some cases,
Lean source that checks it. They are not proof oracles: Lean verifies all
equalities and signs used in the proofs. The large finite Boolean checks currently use Lean's
native decision procedure; the compiled theorem axiom listings identify
Lean.ofReduceBool explicitly.

## Source and build

The corrected note: https://doi.org/10.5281/zenodo.25009587.

From the extracted project with Lean 4.19.0 selected, run `lake exe cache get` for the pinned Mathlib build cache, then `lake build`.
