module

public import QuantumFormalizations.HammingBound.BinaryLloyd
public import QuantumFormalizations.HammingBound.OverlapComparison

@[expose] public section

namespace QuantumFormalizations.HammingBound

private theorem binaryVolume_pos (n j : ℕ) : 0 < alignedVolume 2 n (j:ℤ) := by
  rw [alignedVolume_eq_binomialVolume]
  cases j with
  | zero => simp [binomialVolume_zero]
  | succ j =>
    rw [binomialVolume_succ_head]
    positivity

theorem overlapRatio_binary_step_of_overlap (n s j : ℕ)
    (ht : 1 ≤ j+1) (hn : 6*(j+1)-2 ≤ n) (hs : s ≤ 2*(j+1)-1)
    (hball : overlapAt 2 (n+1) (s+1) (j:ℤ) (j:ℤ) *
        alignedVolume 2 (n+1) ((j+1:ℕ):ℤ) ≤
      overlapAt 2 (n+1) (s+1) ((j+1:ℕ):ℤ) ((j+1:ℕ):ℤ) *
        alignedVolume 2 (n+1) (j:ℤ)) :
    overlapRatio 2 (n+2) (s+1) ((j+1:ℕ):ℤ) ≤
      overlapRatio 2 (n+1) (s+1) ((j+1:ℕ):ℤ) := by
  let v := alignedVolume 2 (n+1) ((j+1:ℕ):ℤ)
  let v0 := alignedVolume 2 (n+1) (j:ℤ)
  let c := overlapAt 2 (n+1) (s+1) ((j+1:ℕ):ℤ) ((j+1:ℕ):ℤ)
  let c0 := overlapAt 2 (n+1) (s+1) (j:ℤ) (j:ℤ)
  let L := lloydAt 2 (n+1) (s+1) ((j+1:ℕ):ℤ)
  let L0 := lloydAt 2 (n+1) (s+1) (j:ℤ)
  let b := 3
  let D : ℤ := b*((n-j:ℕ):ℤ)
  let t : ℤ := (j:ℤ)+1
  change c0*v ≤ c*v0 at hball
  have hv : 0 < v := binaryVolume_pos (n+1) (j+1)
  have hv0 : 0 ≤ v0 := alignedVolume_nonneg 2 (n+1) (j:ℤ)
  have hc : 0 ≤ c := overlapAt_nonneg 2 (n+1) (s+1) _ _
  have ht : 0 < t := by dsimp [t]; omega
  have hL : 0 < L := by
    dsimp [L]
    rw [lloydAt_shift]
    exact (krawtchoukAt_binary_pos_bound n s (j+1) (j+1) (by omega) hn hs le_rfl).1
  have hL0 : 0 ≤ L0 := by
    dsimp [L0]
    rw [lloydAt_shift]
    exact (krawtchoukAt_binary_pos_bound n s (j+1) j (by omega) hn hs (by omega)).1.le
  have hVLd : D*v0 ≤ t*v := by
    have h₁ := alignedVolume_decay_general 2 (n+1) j
    change ((b*(((n+1-j):ℕ):ℤ))*v0 ≤ t*v) at h₁
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by omega) (by dsimp [b]; omega)) hv0).trans h₁
  have hLLd : t*L ≤ D*L0 := by
    dsimp only [t,L,D,b,L0]
    rw [lloydAt_shift,lloydAt_shift]
    simpa using krawtchoukAt_binary_ratio_lower n s (j+1) j (by omega) hn hs le_rfl
  have hVL : v0*L ≤ v*L0 := by
    apply le_of_mul_le_mul_left _ ht
    have h₁ := mul_le_mul_of_nonneg_left hLLd hv0
    have h₂ := mul_le_mul_of_nonneg_right hVLd hL0
    nlinarith only [h₁,h₂]
  have hCL : c0*L ≤ c*L0 := by
    apply le_of_mul_le_mul_left _ hv
    have h₁ := mul_le_mul_of_nonneg_right hball hL.le
    have h₂ := mul_le_mul_of_nonneg_left hVL hc
    nlinarith only [h₁,h₂]
  let a : ℤ := ((j+1:ℕ):ℤ)
  have ha : a-1 = (j:ℤ) := by dsimp [a]; omega
  have h₁ : 0 ≤ lloydAt 2 (n+1) (s+1) (a-1) := by rw [ha]; exact hL0
  have h₂ : alignedVolume 2 (n+1) (a-1)*lloydAt 2 (n+1) (s+1) a ≤
    alignedVolume 2 (n+1) a * lloydAt 2 (n+1) (s+1) (a-1) := by rw [ha]; exact hVL
  have h₃ : overlapAt 2 (n+1) (s+1) (a-1) (a-1)*lloydAt 2 (n+1) (s+1) a ≤
    overlapAt 2 (n+1) (s+1) a a * lloydAt 2 (n+1) (s+1) (a-1) := by rw [ha]; exact hCL
  exact (overlapRatio_succ_le_of_cross 2 (n+1) (s+1) (by omega) a hL h₁ h₂ h₃).1

/-- The normalized binary overlap ratio is nonincreasing in length,
starting at the shortest Rains-admissible length. -/
theorem overlapRatio_binary_step (n s j : ℕ)
    (ht : 1 ≤ j+1) (hn : 6*(j+1)-2 ≤ n) (hs : s ≤ 2*(j+1)-1) :
    overlapRatio 2 (n+2) (s+1) ((j+1:ℕ):ℤ) ≤
      overlapRatio 2 (n+1) (s+1) ((j+1:ℕ):ℤ) := by
  apply overlapRatio_binary_step_of_overlap n s j (by omega) hn hs
  simpa [mul_comm] using overlapAt_ball_cross 2 (n+1) (s+1) (j+1) (by omega) (by omega)


/-- The critical-length shell estimate suffices at every longer length
for every positive binary correction radius. -/
theorem overlapRatio_binary_from_critical (n s t : ℕ)
    (ht : 1 ≤ t) (hn : 6*t-1 ≤ n) (hs₁ : 1 ≤ s) (hs₂ : s ≤ 2*t) :
    overlapRatio 2 n s (t:ℤ) ≤ overlapRatio 2 (6*t-1) s (t:ℤ) := by
  induction n, hn using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
    apply le_trans _ ih
    have h := overlapRatio_binary_step (m-1) (s-1) (t-1) (by omega) (by omega) (by omega)
    have h₁ : m-1+2 = m+1 := by omega
    have h₂ : m-1+1 = m := by omega
    have h₃ : s-1+1 = s := by omega
    have h₄ : t-1+1 = t := by omega
    rw [h₁,h₂,h₃,h₄] at h
    exact h

#print axioms overlapRatio_binary_from_critical
end QuantumFormalizations.HammingBound
