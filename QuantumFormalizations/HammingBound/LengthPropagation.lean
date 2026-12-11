module

public import QuantumFormalizations.HammingBound.HighAlphabetRatios

@[expose] public section

/-! Algebraic length propagation for the actual ratio (S35).
The two cross inequalities on its inputs are kept explicit; a caller
must prove them for the desired Hamming shells. -/
namespace QuantumFormalizations.HammingBound

theorem overlapAt_nonneg (k n s : ℕ) (a b : ℤ) : 0 ≤ overlapAt k n s a b := by
  unfold overlapAt
  rw [ballCount_eq_countP]
  positivity

theorem overlapRatio_succ_le_of_cross (k n s : ℕ) (h : s ≤ n) (a : ℤ)
    (hL : 0 < lloydAt k n s a) (hL0 : 0 ≤ lloydAt k n s (a-1))
    (hVL : (alignedVolume k n (a-1))*(lloydAt k n s a) ≤
      (alignedVolume k n a)*(lloydAt k n s (a-1)))
    (hCL : (overlapAt k n s (a-1) (a-1))*(lloydAt k n s a) ≤
      (overlapAt k n s a a)*(lloydAt k n s (a-1))) :
    overlapRatio k (n+1) s a ≤ overlapRatio k n s a ∧
      0 < lloydAt k (n+1) s a := by
  let v : ℝ := alignedVolume k n a
  let v0 : ℝ := alignedVolume k n (a-1)
  let c : ℝ := overlapAt k n s a a
  let c0 : ℝ := overlapAt k n s (a-1) (a-1)
  let L : ℝ := lloydAt k n s a
  let L0 : ℝ := lloydAt k n s (a-1)
  let b : ℝ := (k:ℝ)+1
  have hv : 0 ≤ v := by dsimp [v]; exact_mod_cast alignedVolume_nonneg k n a
  have hv0 : 0 ≤ v0 := by dsimp [v0]; exact_mod_cast alignedVolume_nonneg k n (a-1)
  have hc : 0 ≤ c := by dsimp [c]; exact_mod_cast overlapAt_nonneg k n s a a
  have hc0 : 0 ≤ c0 := by dsimp [c0]; exact_mod_cast overlapAt_nonneg k n s (a-1) (a-1)
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hL' : 0 < L := by dsimp [L]; exact_mod_cast hL
  have hL0' : 0 ≤ L0 := by dsimp [L0]; exact_mod_cast hL0
  have hp : 0 < L+b*L0 := add_pos_of_pos_of_nonneg hL' (mul_nonneg hb hL0')
  have hV : v0*L ≤ v*L0 := by dsimp [v0,L,v,L0]; exact_mod_cast hVL
  have hC : c0*L ≤ c*L0 := by dsimp [c0,L,c,L0]; exact_mod_cast hCL
  have hvL : (v+b*v0)*L ≤ v*(L+b*L0) := by
    have hh := mul_le_mul_of_nonneg_left hV hb
    linarith only [show (v+b*v0)*L-v*(L+b*L0) = b*(v0*L-v*L0) by ring, hh]
  have hcL : (c+b*c0)*L ≤ c*(L+b*L0) := by
    have hh := mul_le_mul_of_nonneg_left hC hb
    linarith only [show (c+b*c0)*L-c*(L+b*L0) = b*(c0*L-c*L0) by ring, hh]
  constructor
  · rw [overlapRatio,overlapRatio,alignedVolume_succ,overlapAt_succ_length k n s h,
      lloydAt_succ_length k n s h]
    push_cast
    change (v+b*v0)*(c+b*c0)/(L+b*L0)^2 ≤ v*c/L^2
    apply (div_le_div_iff₀ (sq_pos_of_pos hp) (sq_pos_of_pos hL')).2
    have hh := mul_le_mul hvL hcL
      (mul_nonneg (add_nonneg hc (mul_nonneg hb hc0)) hL'.le)
      (mul_nonneg hv hp.le)
    linarith only [show (v+b*v0)*(c+b*c0)*L^2=((v+b*v0)*L)*((c+b*c0)*L) by ring,
      show v*c*(L+b*L0)^2=(v*(L+b*L0))*(c*(L+b*L0)) by ring, hh]
  · rw [lloydAt_succ_length k n s h]
    exact add_pos_of_pos_of_nonneg hL (mul_nonneg (by positivity) hL0)

private theorem alignedVolume_pos_nat (k n j : ℕ) : 0 < alignedVolume k n (j:ℤ) := by
  rw [alignedVolume_eq_binomialVolume]
  cases j with
  | zero => simp [binomialVolume_zero]
  | succ j =>
    rw [binomialVolume_succ_head]
    positivity

/-- Assemble S35, S46, and S53. Only the combinatorial overlap comparison
(S44) is an outstanding hypothesis for length monotonicity. -/
theorem overlapRatio_high_step_of_overlap (k n s j : ℕ)
    (hk : 14 ≤ k) (hn : 4*(j+1) ≤ n) (hs : s ≤ 2*(j+1)-1)
    (hball : overlapAt k (n+1) (s+1) (j:ℤ) (j:ℤ) *
        alignedVolume k (n+1) ((j+1:ℕ):ℤ) ≤
      overlapAt k (n+1) (s+1) ((j+1:ℕ):ℤ) ((j+1:ℕ):ℤ) *
        alignedVolume k (n+1) (j:ℤ)) :
    overlapRatio k (n+2) (s+1) ((j+1:ℕ):ℤ) ≤
      overlapRatio k (n+1) (s+1) ((j+1:ℕ):ℤ) := by
  let v := alignedVolume k (n+1) ((j+1:ℕ):ℤ)
  let v0 := alignedVolume k (n+1) (j:ℤ)
  let c := overlapAt k (n+1) (s+1) ((j+1:ℕ):ℤ) ((j+1:ℕ):ℤ)
  let c0 := overlapAt k (n+1) (s+1) (j:ℤ) (j:ℤ)
  let L := lloydAt k (n+1) (s+1) ((j+1:ℕ):ℤ)
  let L0 := lloydAt k (n+1) (s+1) (j:ℤ)
  let b := (k:ℤ)+1
  let D : ℤ := b*((n-j:ℕ):ℤ)
  let t : ℤ := (j:ℤ)+1
  change c0*v ≤ c*v0 at hball
  have hv : 0 < v := alignedVolume_pos_nat k (n+1) (j+1)
  have hv0 : 0 ≤ v0 := alignedVolume_nonneg k (n+1) (j:ℤ)
  have hc : 0 ≤ c := overlapAt_nonneg k (n+1) (s+1) _ _
  have ht : 0 < t := by dsimp [t]; omega
  have hL : 0 < L := by
    dsimp [L]
    rw [lloydAt_shift]
    exact (krawtchoukAt_high_pos_bound k n s (j+1) (j+1) hk (by omega) hn hs le_rfl).1
  have hL0 : 0 ≤ L0 := by
    dsimp [L0]
    rw [lloydAt_shift]
    exact (krawtchoukAt_high_pos_bound k n s (j+1) j hk (by omega) hn hs (by omega)).1.le
  have hVLd : D*v0 ≤ t*v := by
    have h₁ := alignedVolume_decay_general k (n+1) j
    change ((b*(((n+1-j):ℕ):ℤ))*v0 ≤ t*v) at h₁
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by omega) (by dsimp [b]; omega)) hv0).trans h₁
  have hLLd : t*L ≤ D*L0 := by
    dsimp only [t,L,D,b,L0]
    rw [lloydAt_shift,lloydAt_shift]
    simpa using krawtchoukAt_ratio_lower k n s (j+1) j hk (by omega) hn hs le_rfl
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
  have h₁ : 0 ≤ lloydAt k (n+1) (s+1) (a-1) := by rw [ha]; exact hL0
  have h₂ : alignedVolume k (n+1) (a-1)*lloydAt k (n+1) (s+1) a ≤
    alignedVolume k (n+1) a * lloydAt k (n+1) (s+1) (a-1) := by rw [ha]; exact hVL
  have h₃ : overlapAt k (n+1) (s+1) (a-1) (a-1)*lloydAt k (n+1) (s+1) a ≤
    overlapAt k (n+1) (s+1) a a * lloydAt k (n+1) (s+1) (a-1) := by rw [ha]; exact hCL
  exact (overlapRatio_succ_le_of_cross k (n+1) (s+1) (by omega) a hL h₁ h₂ h₃).1

#print axioms QuantumFormalizations.HammingBound.overlapRatio_high_step_of_overlap
#print axioms QuantumFormalizations.HammingBound.overlapRatio_succ_le_of_cross
end QuantumFormalizations.HammingBound
