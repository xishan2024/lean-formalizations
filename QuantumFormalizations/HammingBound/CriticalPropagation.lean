module

public import QuantumFormalizations.HammingBound.CriticalLloyd

@[expose] public section

/-! The actual separation-step implication (S116)-(S118). The remaining
input is the specified Jacobi overlap bound, expressed without division. -/
namespace QuantumFormalizations.HammingBound

private theorem step_algebra (E q L Δ C I : ℤ)
    (hL : 0 < L) (hq : q < E) (hE : 0 < E) (hC : 0 ≤ C)
    (hΔ : E*Δ ≤ q*L)
    (hI : q*(2*E-q)*C ≤ E^2*I) :
    0 < L-Δ ∧ (C-I)*L^2 ≤ C*(L-Δ)^2 := by
  have hsum : 0 ≤ (2*E-q)*L-E*Δ := by
    have h := mul_pos (show 0 < E-q by omega) hL
    nlinarith only [h,hΔ]
  have hprod := mul_nonneg (show 0 ≤ q*L-E*Δ by omega) hsum
  have hquad : E^2*(Δ*(2*L-Δ)) ≤ q*(2*E-q)*L^2 := by nlinarith only [hprod]
  have h₁ := mul_le_mul_of_nonneg_right hquad hC
  have h₂ := mul_le_mul_of_nonneg_right hI (sq_nonneg L)
  have hcancel : Δ*(2*L-Δ)*C ≤ I*L^2 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hE)
    nlinarith only [h₁,h₂]
  have hlpos : 0 < L-Δ := by
    have h := mul_pos (show 0 < E-q by omega) hL
    apply pos_of_mul_pos_right _ hE.le
    nlinarith only [h,hΔ]
  exact ⟨hlpos,by nlinarith only [hcancel]⟩

/-- If the overlap increment satisfies the cleared form of (S117),
the actual overlap ratio cannot grow from separation x+1 to x+2. -/
theorem overlapRatio_critical_sep_of_increment (k t x : ℕ)
    (hk : 14 ≤ k) (ht : 2 ≤ t) (hx : x ≤ 2*t-2)
    (hI : (8*((k:ℤ)+2)*(t:ℤ))*(2*criticalDenEight k t x-8*((k:ℤ)+2)*(t:ℤ)) *
        overlapAt k (4*t+1) (x+1) (t:ℤ) (t:ℤ) ≤
      (criticalDenEight k t x)^2*
        balancedCoefficient k (4*t+1) (x+1) (t:ℤ) (t:ℤ)) :
    overlapRatio k (4*t+1) (x+2) (t:ℤ) ≤ overlapRatio k (4*t+1) (x+1) (t:ℤ) := by
  let E := criticalDenEight k t x
  let q := 8*((k:ℤ)+2)*(t:ℤ)
  let L := lloydAt k (4*t+1) (x+1) (t:ℤ)
  let M := krawtchoukAt k (4*t-1) x ((t:ℤ)-1)
  let Δ := ((k:ℤ)+2)*M
  let C := overlapAt k (4*t+1) (x+1) (t:ℤ) (t:ℤ)
  let I := balancedCoefficient k (4*t+1) (x+1) (t:ℤ) (t:ℤ)
  have hq : q < E := criticalDenEight_gt k t x hk ht hx
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hE : 0 < E := lt_of_le_of_lt hq0 hq
  obtain ⟨hL,_,hEL⟩ := critical_lloyd_ratio k t x hk ht hx
  change 0 < L at hL
  change E*M ≤ 8*(t:ℤ)*L at hEL
  have hΔ : E*Δ ≤ q*L := by
    have h := mul_le_mul_of_nonneg_left hEL (show 0 ≤ (k:ℤ)+2 by positivity)
    dsimp [Δ,q]
    nlinarith only [h]
  have hC : 0 ≤ C := overlapAt_nonneg k _ _ _ _
  change q*(2*E-q)*C ≤ E^2*I at hI
  obtain ⟨hnext,hcross⟩ := step_algebra E q L Δ C I hL hq hE hC hΔ hI
  have hLnext : lloydAt k (4*t+1) (x+2) (t:ℤ) = L-Δ :=
    critical_lloyd_separation_step k t x ht hx
  have hCnext : overlapAt k (4*t+1) (x+2) (t:ℤ) (t:ℤ) = C-I := by
    have hh := overlapAt_separation_diff k (4*t+1) (x+1) (t:ℤ) (t:ℤ) (by omega)
    change C-overlapAt k (4*t+1) (x+2) (t:ℤ) (t:ℤ) = I at hh
    omega
  unfold overlapRatio
  rw [hLnext,hCnext]
  have hLR : 0 < (L:ℝ) := by exact_mod_cast hL
  have hNR : 0 < ((L-Δ:ℤ):ℝ) := by exact_mod_cast hnext
  have hv : 0 ≤ (alignedVolume k (4*t+1) (t:ℤ):ℝ) := by
    exact_mod_cast alignedVolume_nonneg k (4*t+1) (t:ℤ)
  apply (div_le_div_iff₀ (sq_pos_of_pos hNR) (sq_pos_of_pos hLR)).2
  have hh : ((C-I:ℤ):ℝ)*(L:ℝ)^2 ≤ (C:ℝ)*((L-Δ:ℤ):ℝ)^2 := by exact_mod_cast hcross
  have hmul := mul_le_mul_of_nonneg_left hh hv
  nlinarith only [hmul]

#print axioms QuantumFormalizations.HammingBound.overlapRatio_critical_sep_of_increment
end QuantumFormalizations.HammingBound
