module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace QuantumFormalizations.HammingBound

private theorem unit_segment_exists {a b z : ℝ} (ha : a≤z) (hb : z≤b) :
    ∃ p : ℝ, 0≤p ∧ p≤1 ∧ z=a+p*(b-a) := by
  by_cases h : a=b
  · refine ⟨0,le_rfl,zero_le_one,?_⟩
    simp only [zero_mul,add_zero]
    linarith
  have hd : 0<b-a := by linarith [lt_of_le_of_ne (ha.trans hb) h]
  refine ⟨(z-a)/(b-a),div_nonneg (sub_nonneg.mpr ha) hd.le,?_,?_⟩
  · exact (div_le_iff₀ hd).mpr (by linarith)
  · rw [div_mul_cancel₀ _ hd.ne']
    ring

/-- Late-core substitutions of the half-gap and multiplier certificates,
including the affine length variable (choose `m = 10` or `100`). -/
theorem qutrit_core_late_chart (m x u w lam : ℝ) (hm : 0<m)
    (hx : 0≤x) (hx' : m*x≤1) (hu : 29/200≤u) (hu' : u≤1)
    (hw : x≤w) (hw' : w≤u) (hl : 72/17≤lam) (hl' : lam≤373/84+x) :
    ∃ X Y P L : ℝ, 0≤X ∧ X≤1 ∧ 0≤Y ∧ Y≤1 ∧ 0≤P ∧ P≤1 ∧ 0≤L ∧ L≤1 ∧
      x=X/m ∧ u=29/200+(171/200)*Y ∧ w=x+P*(u-x) ∧
      lam=72/17+L*(373/84+x-72/17) := by
  obtain ⟨Y,hY,hY',hu0⟩ := unit_segment_exists hu hu'
  obtain ⟨P,hP,hP',hw0⟩ := unit_segment_exists hw hw'
  obtain ⟨L,hL,hL',hl0⟩ := unit_segment_exists hl hl'
  refine ⟨m*x,Y,P,L,mul_nonneg hm.le hx,hx',hY,hY',hP,hP',hL,hL',?_,?_,hw0,hl0⟩
  · rw [mul_comm, mul_div_cancel_right₀ _ hm.ne']
  · rw [hu0]
    ring

/-- Early-core half-gap chart, with endpoint faces obtained by
specializing `w` separately. -/
theorem qutrit_core_early_half_gap_chart (x sig w : ℝ)
    (hx : 0≤x) (hx' : x≤1/10) (hs : 2*x≤sig) (hs' : sig≤1)
    (hw : x≤w) (hw' : w≤sig) :
    ∃ X Y P : ℝ, 0≤X ∧ X≤1 ∧ 0≤Y ∧ Y≤1 ∧ 0≤P ∧ P≤1 ∧
      x=X/10 ∧ sig=2*x+Y*(1-2*x) ∧ w=x+P*(sig-x) := by
  obtain ⟨Y,hY,hY',hs0⟩ := unit_segment_exists hs hs'
  obtain ⟨P,hP,hP',hw0⟩ := unit_segment_exists hw hw'
  refine ⟨10*x,Y,P,by linarith,by linarith,hY,hY',hP,hP',?_,hs0,hw0⟩
  ring

/-- Early-core multiplier chart uses `q = 1/s` and
`sig = s/t`; hence `x=q*sig`. -/
theorem qutrit_core_early_multiplier_chart (q sig w lam : ℝ)
    (hq : 0≤q) (hq' : q≤1/2) (hs : 0≤sig) (hs' : sig≤1)
    (hw : q*sig≤w) (hw' : w≤sig) (hl : 72/17≤lam) (hl' : lam≤373/84+q*sig) :
    ∃ Q P L : ℝ, 0≤Q ∧ Q≤1 ∧ 0≤P ∧ P≤1 ∧ 0≤L ∧ L≤1 ∧
      q=Q/2 ∧ w=sig*(q+P*(1-q)) ∧ lam=72/17+L*(373/84+q*sig-72/17) := by
  obtain ⟨P,hP,hP',hw0⟩ := unit_segment_exists hw hw'
  obtain ⟨L,hL,hL',hl0⟩ := unit_segment_exists hl hl'
  refine ⟨2*q,P,L,by linarith,by linarith,hP,hP',hL,hL',?_,?_,hl0⟩
  · ring
  · rw [hw0]
    ring

#print axioms QuantumFormalizations.HammingBound.qutrit_core_late_chart
#print axioms QuantumFormalizations.HammingBound.qutrit_core_early_half_gap_chart
#print axioms QuantumFormalizations.HammingBound.qutrit_core_early_multiplier_chart
end QuantumFormalizations.HammingBound
