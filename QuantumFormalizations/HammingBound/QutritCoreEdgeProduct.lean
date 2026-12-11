module

public import QuantumFormalizations.HammingBound.QutritCoreEdgeBoundary

@[expose] public section

namespace QuantumFormalizations.HammingBound

noncomputable def qutritPhysicalEdgeZ (n s t e : ℝ) : ℝ :=
  let ρ := (2*t-s-e-1)/2
  14*(e+1)*(s-e+1)*(ρ+1)/qutritPhysicalEdgeDen n s t e

/-- Transfer to s−1 followed by proportional charging is exactly P_-. -/
theorem qutrit_core_mult_minus_charge_product (n s t e : ℝ)
    (hs : s≠0) (hr : (2*t-s-e-1)/2+1≠0)
    (hd : qutritPhysicalEdgeDen n s t e≠0) :
    let ρ := (2*t-s-e-1)/2
    (4*(s-e+1)*(n-s)/(s*(ρ+1)))*qutritPhysicalEdgeZ n s t e =
      qutritPhysicalPMinus n s t e := by
  dsimp only
  unfold qutritPhysicalEdgeZ qutritPhysicalPMinus
  dsimp only
  generalize (2*t-s-e-1)/2+1 = R at hr ⊢
  field_simp [hs,hr,hd]
  <;> ring

/-- Transfer to s+1 followed by proportional charging is exactly P_+. -/
theorem qutrit_core_mult_plus_charge_product (n s t e : ℝ)
    (hN : n-s-1≠0) (ha : s-e+1≠0)
    (hd : qutritPhysicalEdgeDen n s t e≠0) :
    let ρ := (2*t-s-e-1)/2
    (2*(s+1)*(n-s-1-ρ)/((n-s-1)*(s-e+1)))*qutritPhysicalEdgeZ n s t e =
      qutritPhysicalPPlus n s t e := by
  dsimp only
  unfold qutritPhysicalEdgeZ qutritPhysicalPPlus
  dsimp only
  field_simp [hN,ha,hd]
  <;> ring

/-- Formula at the one-sided odd left edge agrees with the general P formulas. -/
theorem qutrit_core_mult_left_edge_zero (n s t : ℝ) (hs : s+1≠0)
    (hr : (2*t-s-1)/2+1≠0) :
    qutritPhysicalEdgeZ n s t 0 = 2/(7*(s+1)) := by
  unfold qutritPhysicalEdgeZ qutritPhysicalEdgeDen
  dsimp only
  simp only [zero_add,sub_zero, mul_zero,zero_mul, zero_add]
  generalize (2*t-s-1)/2+1 = R at hr ⊢
  field_simp [hs,hr]
  <;> ring

#print axioms qutrit_core_mult_minus_charge_product
#print axioms qutrit_core_mult_plus_charge_product
#print axioms qutrit_core_mult_left_edge_zero
end QuantumFormalizations.HammingBound
