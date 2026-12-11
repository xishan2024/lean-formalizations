module

public import QuantumFormalizations.HammingBound.QutritMultiplierCharts
public import QuantumFormalizations.HammingBound.QutritCoreResidualBridge

@[expose] public section

namespace QuantumFormalizations.HammingBound

/-- All proof steps from the four checked polynomial charts to the
physical shell, leaving only their calculated positivity inputs explicit. -/
theorem qutrit_core_multiplier_bridge_of_controls (n s t : ℕ)
    (ht : 100≤t) (hlo : 72*t≤17*n) (hhi : 84*n≤373*t+84)
    (hs : 2≤s) (hst : s≤2*t) (hcore : 29*t≤200*(2*t-s))
    (hLC : ∀ r, InUnitCube r → 0≤multLateC0Expr r)
    (hLI : ∀ r, InUnitCube r → 0≤multLateInteriorExpr r)
    (hEC : ∀ r, InUnitCube r → 0≤multEarlyC0Expr r)
    (hEI : ∀ r, InUnitCube r → 0≤multEarlyInteriorExpr r) :
    qutritFiltered n t (qutritRadialOverlap n t) (s:ℤ) ≤
      2*qutritFilter n t s*qutritRadialOverlap n t (s:ℤ) := by
  apply qutrit_core_shell_multiplier_of_cert n s t ht hlo hs hst hcore
  intro c hc
  have htR : (100:ℝ)≤t := by exact_mod_cast ht
  have ht0 : 0<(t:ℝ) := by linarith
  have hsR : (2:ℝ)≤s := by exact_mod_cast hs
  have hloR : (72:ℝ)*t≤17*(n:ℝ) := by exact_mod_cast hlo
  have hhiR : (84:ℝ)*n≤373*(t:ℝ)+84 := by exact_mod_cast hhi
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
  have hup : 373/84+1/(t:ℝ)=(373/84*(t:ℝ)+1)/(t:ℝ) := by field_simp [ht0.ne'] <;> ring
  apply coreMultiplier_numerator_every_chart_of_controls _ _ _ _
  · positivity
  · exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) htR
  · exact (le_div_iff₀ ht0).2 (by linarith)
  · rw [htwo]; exact div_le_div_of_nonneg_right (by linarith) ht0.le
  · exact (le_div_iff₀ ht0).2 (by linarith)
  · rw [hup]; exact div_le_div_of_nonneg_right (by linarith) ht0.le
  · by_cases h : c=0
    · left; simp [h]
    · right
      rw [hsDiv]
      exact ⟨div_le_div_of_nonneg_right (by exact_mod_cast (show 1≤c by omega)) ht0.le,
        div_le_div_of_nonneg_right hcR' ht0.le,div_le_div_of_nonneg_right hcS' ht0.le⟩
  · exact hLC
  · exact hLI
  · exact hEC
  · exact hEI

#print axioms qutrit_core_multiplier_bridge_of_controls
end QuantumFormalizations.HammingBound
