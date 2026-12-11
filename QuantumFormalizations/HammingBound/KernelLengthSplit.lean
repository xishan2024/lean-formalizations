module

public import QuantumFormalizations.HammingBound.QutritBalancedRatio

@[expose] public section

namespace QuantumFormalizations.HammingBound

/-- Check precisely the indicated consecutive lengths with the seeded checker. -/
def sharedBalancedRowBlock (t start len : ℕ) : Bool :=
  HammingKernelLength.checkRows 8 t (seededBalancedCheckLength t) len start (firstRowSeed start t)

private theorem rowSeed_eq (n t : ℕ) :
    firstRowSeed n t = HammingKernelLength.rowSeed 8 n t := by
  unfold firstRowSeed HammingKernelLength.rowSeed HammingKernelLength.volume
  rw [HammingKernelVolume.volume_eq, fastChoose_eq, fastChoose_eq]
  rfl

private theorem gamma_eq (n t : ℕ) (C : ℤ → ℤ) (s : ℤ) :
    fastGammaFive n t C s = fastQutritGammaNine n t C s :=
  (HammingKernelStencil.gammaFivePoint (n:ℤ) _ _ s C).symm

private theorem rowCheck_eq (t n : ℕ) (ht : 1≤t) (hn : 1≤n) :
    seededBalancedCheckLength t n (HammingKernelLength.rowSeed 8 n t) =
      sharedBalancedCheckLength t n := by
  unfold seededBalancedCheckLength sharedBalancedCheckLength
  rw [seededLloydRow_eq n t hn ht]
  have hv : (HammingKernelLength.rowSeed 8 n t).vol = fastBinomialVolume 8 n t := by
    simp only [HammingKernelLength.rowSeed, HammingKernelLength.volume,
      HammingKernelLength.weight, fastBinomialVolume_eq, binomialVolume, binomialWeight]
  simp only [hv, gamma_eq]

theorem sharedBalancedRowBlock_eq (t start len : ℕ) (ht : 1≤t) (hstart : t≤start) :
    sharedBalancedRowBlock t start len =
      HammingKernelChunks.checkInterval (sharedBalancedCheckLength t) start len := by
  unfold sharedBalancedRowBlock HammingKernelChunks.checkInterval
  rw [rowSeed_eq, HammingKernelLength.checkRows_exact _ _ _ _ hstart]
  apply congrArg ((List.range len).all)
  funext i
  exact rowCheck_eq t _ ht (by omega)

/-- Two adjacent independently verified length slices cover precisely their union. -/
theorem sharedBalancedRowBlock_join (t start m n : ℕ) (ht : 1≤t) (hstart : t≤start)
    (left : sharedBalancedRowBlock t start m = true)
    (right : sharedBalancedRowBlock t (start+m) n = true) :
    sharedBalancedRowBlock t start (m+n) = true := by
  rw [sharedBalancedRowBlock_eq t start _ ht hstart]
  rw [sharedBalancedRowBlock_eq t start _ ht hstart] at left
  rw [sharedBalancedRowBlock_eq t (start+m) _ ht (by omega)] at right
  exact HammingKernelChunks.checkInterval_of_split _ start m n left right

/-- A block covering the complete original length domain proves the radius check. -/
theorem sharedFiniteRadius_of_rows (t : ℕ) (ht : 1≤t)
    (h : sharedBalancedRowBlock t (HammingKernelChunks.firstBridge t)
      (HammingKernelChunks.countBridge t) = true) :
    sharedBalancedCheckBlock t 1 = true := by
  have hz : t ≠ 0 := by omega
  have hr : optimizedBalancedCheckRadius t = true := by
    unfold optimizedBalancedCheckRadius
    rw [if_neg hz]
    exact h
  simpa [sharedBalancedCheckBlock] using hr

#print axioms sharedBalancedRowBlock_join
#print axioms sharedFiniteRadius_of_rows
end QuantumFormalizations.HammingBound
