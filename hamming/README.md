# The Nonbinary Quantum Hamming Bound

Lean proof accompanying [The Quantum Hamming Bound in Arbitrary Local Dimension](https://arxiv.org/abs/2606.22538v2), by Yu-Xuan Zhang and Jing-Ling Chen.

## Theorem

Let a quantum code on $n$ sites of local dimension $q\ge 3$ have code dimension $K\ge 2$ and distance at least $d$. For every nonnegative integer $t$ with $2t<d$,
$$
K\sum_{j=0}^{t}\binom{n}{j}(q^2-1)^j \le q^n.
$$
The code need not be pure.

The theorem is [`physicalCode_hamming_nonbinary`](QuantumFormalizations/HammingBound/QutritVerifiedFinal.lean). The proof includes the qutrit case and all local dimensions $q\ge 4$.

## Build

The project uses Lean 4.19.0 and the version of Mathlib pinned in `lake-manifest.json`. From this directory, run:

```sh
lake exe cache get
bash verify-serial.sh
```
