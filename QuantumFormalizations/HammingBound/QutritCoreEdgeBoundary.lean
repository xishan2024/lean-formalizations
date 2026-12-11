module

public import QuantumFormalizations.HammingBound.QutritCoreEdgeCoefficients

@[expose] public section

namespace QuantumFormalizations.HammingBound

/-- The absent edge to the left of node zero has no contribution. -/
theorem qutrit_core_mult_absent_edge (n s t : ℝ) :
    qutritPhysicalPMinus n s t (-1)=0 ∧ qutritPhysicalPPlus n s t (-1)=0 := by
  constructor <;> simp [qutritPhysicalPMinus,qutritPhysicalPPlus]

/-- The s−1 extra endpoint, after charging its only adjacent node. -/
theorem qutrit_core_mult_right_minus (n s t : ℝ) (hs : s≠0) (hn : n-s≠0)
    (h1 : 2*t-s+1≠0) (h2 : 2*t-s+2≠0) :
    let r := 2*t-s
    qutritPhysicalPMinus n s t (r+1)=7*(s-r)^2/(4*s*(r+1)) ∧
    qutritPhysicalPPlus n s t (r+1)=0 := by
  dsimp only
  have hρ : (2*t-s-(2*t-s+1)-1)/2 = -1 := by ring
  have ha : s-(2*t-s+1)+1 = s-(2*t-s) := by ring
  have he : 2*t-s+1+1=2*t-s+2 := by ring
  unfold qutritPhysicalPMinus qutritPhysicalPPlus qutritPhysicalEdgeDen
  dsimp only
  rw [hρ,ha,he]
  simp only [neg_add_cancel, mul_zero, add_zero, zero_mul,zero_div]
  rw [show n-s-1-(-1)=n-s by ring]
  constructor
  · field_simp [hs,hn,h1,h2]
    <;> ring
  · trivial

/-- The s+1 extra endpoint, after charging its only adjacent node. -/
theorem qutrit_core_mult_right_plus (n s t : ℝ)
    (hN : n-s-1≠0) (hν : n-t≠0) (h1 : s+1≠0) (h2 : s+2≠0) :
    qutritPhysicalPMinus n s t (s+1)=0 ∧
    qutritPhysicalPPlus n s t (s+1)=7*(t-s)/(8*(n-s-1)) := by
  have hρ : (2*t-s-(s+1)-1)/2 = t-s-1 := by ring
  have ha : s-(s+1)+1 = 0 := by ring
  have he : s+1+1=s+2 := by ring
  unfold qutritPhysicalPMinus qutritPhysicalPPlus qutritPhysicalEdgeDen
  dsimp only
  rw [hρ,ha,he]
  norm_num
  field_simp [hN,h1,h2,hν]
    <;> ring

#print axioms qutrit_core_mult_absent_edge
#print axioms qutrit_core_mult_right_minus
#print axioms qutrit_core_mult_right_plus
end QuantumFormalizations.HammingBound
