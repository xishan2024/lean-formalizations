# 非二元量子汉明界：Lean 源码与核验

对应 arXiv:2606.22538 v2。使用 Lean 4.19.0，Mathlib 锁定在
`c44e0c8ee63ca166450922a373c7409c5d26b00b`。

入口是 `QuantumFormalizations.lean`。最终物理量子码定理是
`QuantumFormalizations.HammingBound.physicalCode_hamming_nonbinary`。
对局部维数 (q\ge3)、码空间维数 (K\ge2)、码距至少 (d) 且 (2t<d)，它证明
(K\sum_{j=0}^{t}\binom nj(q^2-1)^j\le q^n)。最终陈述不假设任何尚需计算的证书。

## 解析证明

- `QutritBridgeHalfGap.lean`：连接早、晚段的 (S) 比较与壳层界，再由 Lloyd 递推和最初两层得到核心区半间隙。
- `QutritCoreAnalyticMultiplier.lean`、`QutritSparse*Sound.lean`：连接四组 Bernstein 系数证书与实际乘子不等式；首层另证于 `QutritCoreShellOne.lean`。
- `QutritCoreBridgeDefect.lean`：合并核心区、解析尾区及有限区。`QutritAnalyticAssembly.lean` 把结果接到物理量子码和一般非二元主定理。

## 有限计算

- `QutritFiniteChecksAll.lean` 覆盖 (t=2,\ldots,224) 的全部 251,602 个码长与壳层组合。(t=2,\ldots,99) 检查所有相关壳层，(t=100,\ldots,224) 只检查核心区以外的壳层。
- `QutritBalancedRatio.lean` 证明旧有限检查和新版共享数组算法的输出等价。新版每个码长只建一次重用表。
- 两个面及两个内部的 Bernstein 系数非负检查分别在 `QutritMultiplierCheck*.lean`，其中早段内部拆为 12 批。 `QutritCachedAffineWeights.lean` 证明缓存权重的四维检查与原检查等价。
- `QutritVerifiedFinal.lean` 代入所有证书，给出无证书前提的定理。

## 复核

安装锁定的 Lean 与 Mathlib 依赖后，从包的根目录运行 `bash verify-serial.sh`，
按照 `verification/module-order.txt` 串行检查。最终入口的打印与公理审计见
`verification/entrypoint.log`。公理列表包括 `Lean.ofReduceBool`（`native_decide` 的精确计算），不含 `sorryAx`。
本次以逐模块核验和最终入口导入为准，未将一次全新构建计入本次核验。
