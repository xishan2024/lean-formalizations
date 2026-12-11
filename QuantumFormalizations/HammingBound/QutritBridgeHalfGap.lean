module

public import QuantumFormalizations.HammingBound.QutritHalfGapShellThreshold
public import QuantumFormalizations.HammingBound.QutritEarlyGapPhysical
public import QuantumFormalizations.HammingBound.QutritLateGapPhysical
public import QuantumFormalizations.HammingBound.QutritHalfGapFaces
public import QuantumFormalizations.HammingBound.QutritBridgeInitialActual
public import QuantumFormalizations.HammingBound.QutritCoreLloydStep

@[expose] public section

namespace QuantumFormalizations.HammingBound

theorem qutrit_halfGap_all_charts (x u w : ℝ)
    (hx : 0<x) (hx' : x≤1/10) (hu : 29/200≤u) (hu' : u≤2-2*x)
    (hw : w=0 ∨ (x≤w ∧ w≤u ∧ w≤2-u)) :
    halfGapChargeBound x u w≤halfGapThreshold x u := by
  rcases hw with rfl|⟨hw,hwU,hwS⟩
  · exact coreHalfGap_face_charge x u hx hx' hu hu'
  · by_cases h : u≤1
    · exact coreHalfGap_late_domain x u w hx hx' hu h hu' hw hwU hwS
    · exact coreHalfGap_early_domain x u w hx hx' (by linarith) hu' hw hwS

theorem qutrit_halfGap_core_comparison (n s t : ℕ)
    (ht : 10≤t) (hs : 2≤s) (hst : s≤2*t) (hlo : 72*t≤17*n)
    (hcore : 29*t≤200*(2*t-s)) :
    (overlapAt 7 n s (t:ℤ) (t:ℤ):ℝ) ≤
       realBridgeThreshold t (realBridgeD n t s)*(balancedCoefficient 7 n s (t:ℤ) (t:ℤ):ℝ) := by
  apply qutrit_halfGap_shell_threshold_of_nodes n s t ht hs hst hlo hcore
  intro c hc
  have htR : (10:ℝ)≤t := by exact_mod_cast ht
  have ht0 : 0<(t:ℝ) := by linarith
  have hsR : (2:ℝ)≤s := by exact_mod_cast hs
  have hcoreR : (29:ℝ)*t≤200*((2*t-s:ℕ):ℝ) := by exact_mod_cast hcore
  push_cast [Nat.cast_sub hst] at hcoreR
  have hmem : c≤s ∧ c≤2*t-s := by
    simp only [coreNodeIndices,Finset.mem_filter,Finset.mem_range] at hc
    omega
  obtain ⟨hcS,hcR⟩ := hmem
  have hcR' : (c:ℝ)≤2*(t:ℝ)-s := by
    have h : (c:ℝ)≤((2*t-s:ℕ):ℝ) := by exact_mod_cast hcR
    push_cast [Nat.cast_sub hst] at h
    exact h
  have hcS' : (c:ℝ)≤s := by exact_mod_cast hcS
  have hsDiv : 2-(2*(t:ℝ)-s)/t=(s:ℝ)/t := by field_simp [ht0.ne'] <;> ring
  have htwo : 2-2*(1/(t:ℝ))=(2*(t:ℝ)-2)/t := by field_simp [ht0.ne'] <;> ring
  apply qutrit_halfGap_all_charts
  · positivity
  · exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) htR
  · exact (le_div_iff₀ ht0).2 (by linarith)
  · rw [htwo]; exact div_le_div_of_nonneg_right (by linarith) ht0.le
  · by_cases h : c=0
    · left; simp [h]
    · right
      rw [hsDiv]
      exact ⟨div_le_div_of_nonneg_right (by exact_mod_cast (show 1≤c by omega)) ht0.le,
        div_le_div_of_nonneg_right hcR' ht0.le,div_le_div_of_nonneg_right hcS' ht0.le⟩

/-- S267: the actual Lloyd-square half-gap throughout the overlapping core. -/
theorem qutrit_core_half_gap (n s t : ℕ) (ht : 10≤t)
    (hs : 1≤s) (hst : s≤2*t) (hlo : 72*t≤17*n) (hcore : 29*t≤200*(2*t-s)) :
    2*(alignedVolume 7 n (t:ℤ):ℝ)*(overlapAt 7 n s (t:ℤ) (t:ℤ):ℝ) <
      (lloydAt 7 n s (t:ℤ):ℝ)^2 := by
  have hloR : (72:ℝ)*t≤17*(n:ℝ) := by exact_mod_cast hlo
  have htR : (10:ℝ)≤t := by exact_mod_cast ht
  have ht0 : 0<(t:ℝ) := by linarith
  have hd (j : ℕ) (hj : 2≤j) (hj' : j≤s) : 9*(t:ℝ)<realBridgeD n t j := by
    have hjcore : 29*t≤200*(2*t-j) := by omega
    have hjcoreR : (29:ℝ)*t≤200*((2*t-j:ℕ):ℝ) := by exact_mod_cast hjcore
    push_cast [Nat.cast_sub (show j≤2*t by omega)] at hjcoreR
    exact qutrit_core_D_gt n j t htR (by linarith) (by exact_mod_cast (show 1≤j by omega)) (by linarith)
  have haux (j : ℕ) (hj : j+2≤s) : overlapRatio 7 n (j+2) (t:ℤ)<1/2 := by
    induction j with
    | zero => exact qutrit_core_initial_two n t ht hlo
    | succ j ih =>
      have hstep := qutrit_core_step n t (j+2) (by omega) hlo (by omega) (by omega)
        (by omega) (hd (j+2) (by omega) (by omega))
        (qutrit_halfGap_core_comparison n (j+2) t ht (by omega) (by omega) hlo (by omega))
      exact hstep.trans_lt (ih (by omega))
  have hh : 0<(lloydAt 7 n s (t:ℤ):ℝ) ∧ overlapRatio 7 n s (t:ℤ)<1/2 := by
    by_cases h : s=1
    · simpa [h] using qutrit_core_initial_one n t ht hlo
    · have hs2 : 2≤s := by omega
      obtain ⟨hM,hLm⟩ := qutrit_core_contiguous_lloyd n t s (by omega) hlo hs2 (by omega) hcore
      have hd0 : 0<realBridgeD n t s := lt_trans (by positivity) (hd s hs2 le_rfl)
      exact ⟨lt_of_lt_of_le (mul_pos (div_pos hd0 ht0) hM) hLm,
        by simpa only [show s-2+2=s by omega] using haux (s-2) (by omega)⟩
  unfold overlapRatio at hh
  have h := (div_lt_iff₀ (sq_pos_of_pos hh.1)).1 hh.2
  linarith only [h]

#print axioms qutrit_halfGap_core_comparison
#print axioms qutrit_core_half_gap
end QuantumFormalizations.HammingBound
