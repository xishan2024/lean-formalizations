module

public import QuantumFormalizations.HammingBound.QutritEarlyGapSparseCertificate
public import QuantumFormalizations.HammingBound.QutritCoreCharts

@[expose] public section

namespace QuantumFormalizations.HammingBound
open scoped Matrix

/-- The early interior certificate in the normalized physical coordinates
of the comparison between (S271) and (S276). -/
theorem coreHalfGap_early_domain (x u w : ℝ)
    (hx : 0<x) (hx' : x≤1/10) (hu : 1≤u) (hs : u≤2-2*x)
    (hw : x≤w) (hws : w≤2-u) :
    halfGapChargeBound x u w≤halfGapThreshold x u := by
  have hu0 : (29/200:ℝ)≤u := by linarith
  have hwu : w≤u := by linarith
  apply halfGap_charge_le_threshold x u w hx hx' hu0 hs (Or.inr ⟨hw,hwu,hws⟩)
  obtain ⟨X,Y,P,hX,hX',hY,hY',hP,hP',eX,eS,eW⟩ :=
    qutrit_core_early_half_gap_chart x (2-u) w hx.le hx' (by linarith) (by linarith) hw hws
  let r : Fin 3 → ℝ := ![X,Y,P]
  have hBox : InUnitCube r := by
    intro j
    rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl
    · exact ⟨hX,hX'⟩
    · exact ⟨hY,hY'⟩
    · exact ⟨hP,hP'⟩
  have h := coreHalfGap_early_interior_nonneg r hBox
  change 0≤coreHalfGapNumerator (X/10) (2-(2*(X/10)+Y*(1-2*(X/10))))
    (X/10+P*(2-(2-(2*(X/10)+Y*(1-2*(X/10))))-X/10)) at h
  rw [←eX,←eS] at h
  have hU : (2:ℝ)-(2-u)=u := by ring
  rw [hU,←eW] at h
  exact h

#print axioms coreHalfGap_early_domain
end QuantumFormalizations.HammingBound
