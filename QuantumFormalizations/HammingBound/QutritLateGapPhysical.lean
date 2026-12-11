module

public import QuantumFormalizations.HammingBound.QutritHalfGapLateInterior
public import QuantumFormalizations.HammingBound.QutritCoreCharts

@[expose] public section

namespace QuantumFormalizations.HammingBound
open scoped Matrix

theorem coreHalfGap_late_domain (x u w : ℝ)
    (hx : 0<x) (hx' : x≤1/10) (hu : 29/200≤u) (hu' : u≤1)
    (hs : u≤2-2*x) (hw : x≤w) (hw' : w≤u) (hws : w≤2-u) :
    halfGapChargeBound x u w≤halfGapThreshold x u := by
  apply halfGap_charge_le_threshold x u w hx hx' hu hs (Or.inr ⟨hw,hw',hws⟩)
  obtain ⟨X,Y,P,L,hX,hX',hY,hY',hP,hP',_,_,eX,eU,eW,_⟩ :=
    qutrit_core_late_chart 10 x u w (72/17) (by norm_num) hx.le (by linarith)
      hu hu' hw hw' le_rfl (by linarith)
  let r : Fin 3 → ℝ := ![X,Y,P]
  have hr : InUnitCube r := by
    intro j
    rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl
    · exact ⟨hX,hX'⟩
    · exact ⟨hY,hY'⟩
    · exact ⟨hP,hP'⟩
  have h := coreHalfGap_late_interior_nonneg r hr
  change 0≤coreHalfGapNumerator (X/10) (29/200+(171/200)*Y)
    (X/10+P*(29/200+(171/200)*Y-X/10)) at h
  rw [←eX,←eU,←eW] at h
  exact h

#print axioms QuantumFormalizations.HammingBound.coreHalfGap_late_domain
end QuantumFormalizations.HammingBound
