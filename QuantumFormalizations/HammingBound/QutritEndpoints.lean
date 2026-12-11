module

public import QuantumFormalizations.HammingBound.QutritLloydPositive
public import QuantumFormalizations.HammingBound.SecondRatio

@[expose] public section

namespace QuantumFormalizations.HammingBound

theorem qutrit_endpoint_one (n t : ℕ) (ht : 1≤t) (hn : 4*t+1≤n) :
    overlapRatio 7 n 1 (t:ℤ)<1 := by
  let j := t-1
  have hh := overlapRatio_first_length 7 (n-1) j (by dsimp [j]; omega)
  rw [show n-1+1=n by omega,show j+1=t by dsimp [j]; omega] at hh
  exact hh.trans_lt (by norm_num)

theorem qutrit_endpoint_two_large_radius (n t : ℕ) (ht : 2≤t) (hn : 4*t+1≤n) :
    overlapRatio 7 n 2 (t:ℤ)<1 := by
  let j := t-2
  have hh := overlapRatio_second_length 7 (n-2) j (by dsimp [j]; omega)
  rw [show n-2+2=n by omega,show j+2=t by dsimp [j]; omega] at hh
  exact hh.trans_lt (by norm_num)

private theorem alignedVolume_qutrit_radius_one (n : ℕ) :
    alignedVolume 7 n 1=8*(n:ℤ)+1 := by
  have h := alignedVolume_eq_binomialVolume 7 n 1
  norm_num [binomialVolume,binomialWeight,Finset.sum_range_succ] at h
  rw [h]
  ring

theorem qutrit_endpoint_two_radius_one (n : ℕ) (hn : 6≤n) :
    overlapRatio 7 n 2 1<1 := by
  let m := n-2
  have hm : 4≤m := by dsimp [m]; omega
  rw [show n=m+2 by dsimp [m]; omega,overlapRatio,overlapAt_two, lloydAt_two]
  have hneg : alignedVolume 7 m ((1:ℤ)-2)=0 := alignedVolume_neg _ _ _ (by norm_num)
  rw [hneg,show (1:ℤ)-1=0 by norm_num,alignedVolume_zero,
    alignedVolume_qutrit_radius_one,alignedVolume_qutrit_radius_one]
  push_cast
  have hmR : 4≤(m:ℝ) := by exact_mod_cast hm
  have hden : 0<(8*(m:ℝ)-1)^2 := sq_pos_of_pos (by linarith)
  have h : 0≤((m:ℝ)-4)^2 := sq_nonneg _
  norm_num
  apply (div_lt_iff₀ (by convert hden using 1 <;> ring)).2
  nlinarith only [h,hmR]

theorem qutrit_long_endpoints (n t : ℕ) (ht : 1≤t) (hn : 373*t≤84*(n-1)) :
    overlapRatio 7 n 1 (t:ℤ)<1 ∧ overlapRatio 7 n 2 (t:ℤ)<1 := by
  refine ⟨qutrit_endpoint_one n t ht (by omega),?_⟩
  by_cases hh : t=1
  · simpa only [hh,Nat.cast_one] using qutrit_endpoint_two_radius_one n (by omega)
  exact qutrit_endpoint_two_large_radius n t (by omega) (by omega)

#print axioms QuantumFormalizations.HammingBound.qutrit_long_endpoints
end QuantumFormalizations.HammingBound
