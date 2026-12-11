# Exact binary PR box cost of a qutrit game

This Lean development presents one game with 31 Alice questions, 43 Bob
questions and 93 scored incidences. A maximally entangled qutrit pair with
local projective measurements wins with probability one. With at most
`k` independent binary PR boxes, the optimal score is
`1 - 1/(93 * 2^k)`.

The [research note](https://doi.org/10.5281/zenodo.25088166) states the game and proofs.

Both sides may select box order adaptively and stop at different times.
The resource law is the normalized product of the individual PR factors.
The upper bound is also valid for arbitrary probability laws of random
seeds. The lower bound is an explicit ripple-carry wiring that loses on
exactly one incidence/tape pair.

| Module | Content |
| --- | --- |
| `Game` | Incidence table and coloring |
| `Geometry` | Ray realization, projections and Born probabilities |
| `Wiring` | Adaptive query trees, compatible tapes and exact PR law |
| `Carry`, `CarryWiring` | Binary modular addition and its wiring |
| `Upper` | Signed incidence obstruction |
| `Strategy`, `Physical` | Unique failure of the optimal wiring |
| `BellValue` | Exact score and randomized strategies |

Use Lean 4.35.0 and the pinned dependency manifest. Run `lake build` to
compile the sources and `lake env lean Axioms.lean` for the axiom report.
The Challenge contains the two intentional theorem placeholders. The
Solution supplies their proofs. The bundle covers the qutrit PR theorem;
it does not claim a complete formalization of the more general finite
resource obstruction.
