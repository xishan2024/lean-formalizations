module

public import QuantumFormalizations.HammingBound.VolumeComparison

@[expose] public section

/-! The Hamming-ball overlap ratio comparison (S44).
Induct over the differing coordinates, applying the aligned-volume
comparison once at each terminal pair of budgets. -/
namespace QuantumFormalizations.HammingBound

private theorem walk_append_func (k : ℕ) (F : ℤ → ℤ → ℤ) (xs ys : List Bool)
    (a b : ℤ) :
    walk k F (xs++ys) a b = walk k (walk k F ys) xs a b := by
  induction xs generalizing a b with
  | nil => rfl
  | cons c xs ih => cases c <;> simp [walk,step,ih]

private theorem min_down (a b : ℤ) : min (a-1) (b-1) = min a b - 1 := by
  simp only [min_def]
  split <;> split <;> omega

private theorem differing_prefix_bound (k m s t ℓ : ℕ)
    (hm : 4*t+1 ≤ m) (hs : s ≤ 2*t) (a b : ℤ)
    (ha : a ≤ (t:ℤ)) (hb : b ≤ (t:ℤ))
    (hab : a+b ≤ 2*(t:ℤ)-(s:ℤ)+(ℓ:ℤ)) :
    walk k (ballCount k (List.replicate (m-s) false)) (List.replicate ℓ true) (a-1) (b-1) *
        alignedVolume k m (t:ℤ) ≤
      alignedVolume k m ((t:ℤ)-1) *
        walk k (ballCount k (List.replicate (m-s) false)) (List.replicate ℓ true) a b := by
  induction ℓ generalizing a b with
  | zero =>
    simp only [List.replicate_zero, walk, ballCount_aligned, min_down]
    let u := min a b
    change alignedVolume k (m-s) (u-1)*alignedVolume k m (t:ℤ) ≤
      alignedVolume k m ((t:ℤ)-1)*alignedVolume k (m-s) u
    by_cases hu : u < 0
    · rw [alignedVolume_neg _ _ u hu, alignedVolume_neg _ _ _ (by omega)]
      simp
    · let r := u.toNat
      let h := t-r
      have hru : (r:ℤ) = u := Int.toNat_of_nonneg (by omega)
      have hminA : u ≤ a := min_le_left _ _
      have hminB : u ≤ b := min_le_right _ _
      have hrt : r ≤ t := by omega
      have hrh : r+h=t := by dsimp [h]; omega
      have hhalf : s ≤ 2*h := by dsimp [h]; omega
      have HH := alignedVolume_compare_shift k (m-s) m r h (by omega) (by omega) (by omega)
      rw [hrh,hru] at HH
      exact HH
  | succ ℓ ih =>
    simp only [List.replicate_succ, walk, step, ↓reduceIte]
    have h₁ := ih (a-1) b (by omega) hb (by omega)
    have h₂ := ih a (b-1) ha (by omega) (by omega)
    have h₃ := ih (a-1) (b-1) (by omega) (by omega) (by omega)
    have h₄ := mul_le_mul_of_nonneg_left h₃ (show 0 ≤ (k:ℤ) by positivity)
    simp only [show a-1-1=a-2 by omega, show b-1-1=b-2 by omega] at h₁ h₂ h₄ ⊢
    nlinarith only [h₁,h₂,h₄]

/-- Cross-multiplied (S44), on the real recursive intersection table. -/
theorem overlapAt_ball_cross (k m s t : ℕ) (hm : 4*t+1 ≤ m) (hs : s ≤ 2*t) :
    overlapAt k m s ((t:ℤ)-1) ((t:ℤ)-1) * alignedVolume k m (t:ℤ) ≤
      alignedVolume k m ((t:ℤ)-1) * overlapAt k m s (t:ℤ) (t:ℤ) := by
  have h := differing_prefix_bound k m s t s hm hs (t:ℤ) (t:ℤ) le_rfl le_rfl (by omega)
  unfold overlapAt distanceMask
  simp only [ballCount, walk_append_func] at h ⊢
  exact h

/-- Length monotonicity (S55) in the high-alphabet range. -/
theorem overlapRatio_high_step (k n s j : ℕ)
    (hk : 14 ≤ k) (hn : 4*(j+1) ≤ n) (hs : s ≤ 2*(j+1)-1) :
    overlapRatio k (n+2) (s+1) ((j+1:ℕ):ℤ) ≤
      overlapRatio k (n+1) (s+1) ((j+1:ℕ):ℤ) := by
  apply overlapRatio_high_step_of_overlap k n s j hk hn hs
  have hc := overlapAt_ball_cross k (n+1) (s+1) (j+1) (by omega) (by omega)
  rw [show ((j+1:ℕ):ℤ)-1 = (j:ℤ) by omega] at hc
  simpa only [mul_comm] using hc

#print axioms QuantumFormalizations.HammingBound.overlapAt_ball_cross
#print axioms QuantumFormalizations.HammingBound.overlapRatio_high_step
end QuantumFormalizations.HammingBound
