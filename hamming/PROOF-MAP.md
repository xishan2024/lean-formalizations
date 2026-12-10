# Proof map

The final theorem is [`physicalCode_hamming`](QuantumFormalizations/HammingBound/HammingVerifiedFinal.lean). The code is a complex matrix `U` with orthonormal columns. Its distance hypothesis says that every operator supported on fewer than `d` sites has scalar compression to the code. No stabilizer, additivity, or nondegeneracy condition is imposed.

## Binary case

[Paper and supplement](https://arxiv.org/html/2606.15558v1)

| Supplement | Lean development |
| --- | --- |
| S1: LP reduction and Fourier normalization | [Physical enumerators and MacWilliams](QuantumFormalizations/HammingBound/PhysicalMacWilliams.lean), [LP polynomial](QuantumFormalizations/HammingBound/PhysicalFramePolynomial.lean), [ball transform](QuantumFormalizations/HammingBound/Fourier.lean) |
| S2–S3: overlap tails and dependence on length | [Shells](QuantumFormalizations/HammingBound/DistanceShells.lean), [overlap comparison](QuantumFormalizations/HammingBound/OverlapComparison.lean), [binary Lloyd bounds](QuantumFormalizations/HammingBound/BinaryLloyd.lean), [length propagation](QuantumFormalizations/HammingBound/BinaryLength.lean) |
| S4–S5: separation and the node–edge decomposition | [Lloyd decrement](QuantumFormalizations/HammingBound/BinaryDecrement.lean), [critical shell comparison](QuantumFormalizations/HammingBound/BinaryCritical.lean), [node–edge charges](QuantumFormalizations/HammingBound/BinaryCharging.lean) |
| S6–S8: local loads, polynomial inequalities, and exceptional families | [Loads](QuantumFormalizations/HammingBound/BinaryLoads.lean), [scalar inequalities](QuantumFormalizations/HammingBound/BinaryScalar.lean), [low separations](QuantumFormalizations/HammingBound/BinaryLowCharges.lean), [terminal case](QuantumFormalizations/HammingBound/BinaryTerminal.lean), [critical charge assembly](QuantumFormalizations/HammingBound/BinaryVerifiedFinal.lean) |

The critical length follows from [`rains_binary_length`](QuantumFormalizations/HammingBound/RainsPhysicalLength.lean). The proof uses the [spin-flip shadow enumerator](QuantumFormalizations/HammingBound/RainsShadowFrame.lean), [the coefficient comparison at length `6t-2`](QuantumFormalizations/HammingBound/RainsAbstractLength.lean), and [padding of physical codes](QuantumFormalizations/HammingBound/RainsPhysicalPadding.lean).

## Nonbinary case

[Paper and supplement](https://arxiv.org/html/2606.22538v2)

| Supplement | Lean development |
| --- | --- |
| S1–S2: Fourier reduction and length monotonicity | [LP polynomial](QuantumFormalizations/HammingBound/PhysicalFramePolynomial.lean), [length recurrences](QuantumFormalizations/HammingBound/LengthRecurrences.lean), [length propagation](QuantumFormalizations/HammingBound/LengthPropagation.lean) |
| S3–S4: Jacobi overlap estimates and high-alphabet gap | [Jacobi bounds](QuantumFormalizations/HammingBound/JacobiActualBound.lean), [high-alphabet comparison](QuantumFormalizations/HammingBound/JacobiHighBound.lean), [initial ratios](QuantumFormalizations/HammingBound/HighAlphabetRatios.lean) |
| S5: qutrit exterior ranges | [Quantum Singleton](QuantumFormalizations/HammingBound/SingletonPhysical.lean), [short range](QuantumFormalizations/HammingBound/QutritShort.lean), [long range](QuantumFormalizations/HammingBound/QutritLong.lean), [long-range scalar inequalities](QuantumFormalizations/HammingBound/QutritScalarCertificate.lean) |
| S6: qutrit filtered bridge | [Filtered operator](QuantumFormalizations/HammingBound/QutritFilteredOperator.lean), [analytic estimates](QuantumFormalizations/HammingBound/QutritAnalyticAssembly.lean), [finite radii](QuantumFormalizations/HammingBound/QutritFiniteChecksAll.lean) |
| S7 and exact certificates | [Physical qutrit assembly](QuantumFormalizations/HammingBound/QutritPhysicalAssembly.lean), [nonbinary theorem](QuantumFormalizations/HammingBound/QutritVerifiedFinal.lean), [Bernstein certificates](QuantumFormalizations/HammingBound/BernsteinCertificate.lean) |
