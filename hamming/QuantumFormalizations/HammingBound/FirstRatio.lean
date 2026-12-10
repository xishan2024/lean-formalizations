import QuantumFormalizations.HammingBound.VolumeDecay

/-! First initial-separation ratio bound (S151). -/
namespace QuantumFormalizations.HammingBound
open scoped BigOperators

theorem aligned_weight_int (k n j : ℕ) :
    alignedVolume k n ((j+1:ℕ):ℤ) - alignedVolume k n (j:ℤ) =
      (binomialWeight (k+1) n (j+1) : ℤ) := by
  rw [alignedVolume_eq_binomialVolume, alignedVolume_eq_binomialVolume]
  have h : binomialVolume (k+1) n (j+1) =
      binomialVolume (k+1) n j + binomialWeight (k+1) n (j+1) := by
    unfold binomialVolume
    rw [Finset.sum_range_succ]
  rw [h]
  push_cast
  ring

noncomputable def overlapRatio (k n s : ℕ) (a : ℤ) : ℝ :=
  (alignedVolume k n a : ℝ) * (overlapAt k n s a a : ℝ) /
    (lloydAt k n s a : ℝ)^2

theorem overlapRatio_first_length (k n j : ℕ) (hn : 4*(j+1)≤n) :
    overlapRatio k (n+1) 1 ((j+1:ℕ):ℤ) ≤
      4*((k:ℝ)+2)*(((k:ℝ)+2)-1)/(3*((k:ℝ)+2)-4)^2 := by
  let a : ℤ := ((j+1:ℕ):ℤ)
  let Q : ℝ := (k:ℝ)+2
  let u : ℝ := (alignedVolume k n (j:ℤ) : ℝ)
  let v : ℝ := (alignedVolume k n a : ℝ)
  let w : ℝ := v-u
  have ha : a-1 = (j:ℤ) := by dsimp [a]; omega
  have hq : 2 ≤ Q := by dsimp [Q]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hQ : 0 ≤ Q := by linarith
  have hq' : 0 < 3*Q-4 := by linarith
  have hu : 0 ≤ u := by dsimp [u]; exact_mod_cast alignedVolume_nonneg k n (j:ℤ)
  have hd : 3*(Q-1)*u ≤ v := by
    have hb := alignedVolume_decay_critical k n j (by omega)
    have hc : (3:ℝ)*((k:ℝ)+1)*(alignedVolume k n (j:ℤ):ℝ) ≤
        (alignedVolume k n ((j+1:ℕ):ℤ):ℝ) := by exact_mod_cast hb
    dsimp [Q,u,v,a]; convert hc using 1 <;> ring
  have hw : 0 < w := by
    have h := aligned_weight_int k n j
    have hpos : 0 < binomialWeight (k+1) n (j+1) := by
      unfold binomialWeight
      exact Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.pow_pos (by omega))
    have hr : (alignedVolume k n a : ℝ) - (alignedVolume k n (j:ℤ) : ℝ) =
        (binomialWeight (k+1) n (j+1):ℝ) := by exact_mod_cast h
    dsimp [w,v,u]; rw [hr]; exact_mod_cast hpos
  have hr : (3*Q-4)*u ≤ w := by dsimp [w]; nlinarith [hd]
  have hC : Q*u/w ≤ Q/(3*Q-4) := by
    apply (div_le_div_iff₀ hw hq').2
    have h := mul_le_mul_of_nonneg_left hr hQ
    nlinarith
  have hV : (v+(Q-1)*u)/w ≤ 4*(Q-1)/(3*Q-4) := by
    apply (div_le_div_iff₀ hw hq').2
    have h := mul_le_mul_of_nonneg_left hr hQ
    dsimp [w] at *
    nlinarith
  have hC0 : 0 ≤ Q*u/w := div_nonneg (mul_nonneg hQ hu) hw.le
  have h := initialRatio_one Q ((v+(Q-1)*u)/w) (Q*u/w) hq hC0 hV hC
  change overlapRatio k (n+1) 1 a ≤ 4*Q*(Q-1)/(3*Q-4)^2
  rw [overlapRatio, alignedVolume_succ, overlapAt_one, lloydAt_one, ha]
  push_cast
  have hE : ((alignedVolume k n a : ℝ) + ((k:ℝ)+1)*(alignedVolume k n (j:ℤ):ℝ)) *
        (((k:ℝ)+2)*(alignedVolume k n (j:ℤ):ℝ)) /
        ((alignedVolume k n a : ℝ)-(alignedVolume k n (j:ℤ):ℝ))^2 =
      (v+(Q-1)*u)/w * (Q*u/w) := by
    dsimp [w,v,u,Q]
    rw [div_mul_div_comm, pow_two]
    ring
  rw [hE]
  exact h

theorem overlapRatio_first (k j : ℕ) :
    overlapRatio k (4*(j+1)+1) 1 ((j+1:ℕ):ℤ) ≤
      4*((k:ℝ)+2)*(((k:ℝ)+2)-1)/(3*((k:ℝ)+2)-4)^2 :=
  overlapRatio_first_length k (4*(j+1)) j le_rfl

#print axioms QuantumFormalizations.HammingBound.overlapRatio_first
end QuantumFormalizations.HammingBound
