module

public import QuantumFormalizations.HammingBound.OverlapComparison

@[expose] public section

/-! Iterated length monotonicity (S56) and the complete initial-distance half
gap (S151)-(S155), keeping the arbitrary distance step separate. -/
namespace QuantumFormalizations.HammingBound

theorem overlapRatio_high_length_reduce (k n s j : ℕ)
    (hk : 14 ≤ k) (hn : 4*(j+1)+1 ≤ n) (hs : s ≤ 2*(j+1)-1) :
    overlapRatio k n (s+1) ((j+1:ℕ):ℤ) ≤
      overlapRatio k (4*(j+1)+1) (s+1) ((j+1:ℕ):ℤ) := by
  have hi (r : ℕ) : overlapRatio k (4*(j+1)+1+r) (s+1) ((j+1:ℕ):ℤ) ≤
      overlapRatio k (4*(j+1)+1) (s+1) ((j+1:ℕ):ℤ) := by
    induction r with
    | zero => simp
    | succ r ih =>
      have hh := overlapRatio_high_step k (4*(j+1)+r) s j hk (by omega) hs
      rw [show 4*(j+1)+r+2 = 4*(j+1)+1+(r+1) by omega,
        show 4*(j+1)+r+1 = 4*(j+1)+1+r by omega] at hh
      exact hh.trans ih
  have hh := hi (n-(4*(j+1)+1))
  rwa [Nat.add_sub_of_le hn] at hh

private theorem radius_one_second (k : ℕ) :
    overlapRatio k 5 2 1 = 2*(5*((k:ℝ)+2)-4)/(3*((k:ℝ)+2)-4)^2 := by
  unfold overlapRatio
  rw [show 5 = 3+2 by decide, overlapAt_two, lloydAt_two]
  have h4 : alignedVolume k (3+2) 1 = 5*((k:ℤ)+2)-4 := by
    simp [alignedVolume,lloydAt,distanceMask,lloyd,nonzeroWeight,List.replicate_succ]
    ring
  have h3 : alignedVolume k 3 1 = 3*((k:ℤ)+2)-2 := by
    simp [alignedVolume,lloydAt,distanceMask,lloyd,nonzeroWeight,List.replicate_succ]
    ring
  have hm : alignedVolume k 3 (1-2) = 0 := alignedVolume_neg _ _ _ (by omega)
  rw [show (1:ℤ)-1=0 by decide, alignedVolume_zero,hm,h4,h3]
  push_cast
  ring_nf

private theorem radius_one_second_half (k : ℕ) (hk : 14 ≤ k) :
    overlapRatio k 5 2 1 < 1/2 := by
  rw [radius_one_second]
  have hkR : (14:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk
  have hd : 0 < (3*((k:ℝ)+2)-4)^2 := sq_pos_of_pos (by linarith)
  apply (div_lt_iff₀ hd).2
  have hp := mul_pos (show 0 < (k:ℝ)-2 by linarith)
    (show 0 < 9*(k:ℝ)+10 by linarith)
  nlinarith

/-- For all admissible lengths, both initial separations already have
the half-gap without the general separation propagation argument. -/
theorem overlapRatio_high_first_half (k n j : ℕ)
    (hk : 14 ≤ k) (hn : 4*(j+1)+1 ≤ n) :
    overlapRatio k n 1 ((j+1:ℕ):ℤ) ≤ 1/2 := by
  have hs : 0 ≤ 2*(j+1)-1 := Nat.zero_le _
  have hkR : (14:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk
  exact (overlapRatio_high_length_reduce k n 0 j hk hn hs).trans
    ((overlapRatio_first k j).trans (initialConstant_one_half ((k:ℝ)+2) (by linarith)))

theorem overlapRatio_high_second_half (k n j : ℕ)
    (hk : 14 ≤ k) (hn : 4*(j+1)+1 ≤ n) :
    overlapRatio k n 2 ((j+1:ℕ):ℤ) < 1/2 := by
  have hs : 1 ≤ 2*(j+1)-1 := by omega
  apply (overlapRatio_high_length_reduce k n 1 j hk hn hs).trans_lt
  cases j with
  | zero => exact radius_one_second_half k hk
  | succ j =>
    have hkR : (14:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk
    exact (overlapRatio_second k j).trans_lt (initialConstant_two_half ((k:ℝ)+2) (by linarith))

#print axioms QuantumFormalizations.HammingBound.overlapRatio_high_length_reduce
#print axioms QuantumFormalizations.HammingBound.overlapRatio_high_second_half
end QuantumFormalizations.HammingBound
