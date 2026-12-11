module

public import QuantumFormalizations.HammingBound.QutritCoreEdgeNormalize

@[expose] public section

namespace QuantumFormalizations.HammingBound

noncomputable def qutritPhysicalEdgeDen (n s t e : ℝ) : ℝ :=
  let N := n-s-1
  let ρ := (2*t-s-e-1)/2
  let a := s-e+1
  32*e*(e+1)*(N-ρ)+49*a^2*(ρ+1)

noncomputable def qutritPhysicalPMinus (n s t e : ℝ) : ℝ :=
  56*(e+1)*(s-e+1)^2*(n-s)/(s*qutritPhysicalEdgeDen n s t e)

noncomputable def qutritPhysicalPPlus (n s t e : ℝ) : ℝ :=
  let N := n-s-1
  let ρ := (2*t-s-e-1)/2
  28*(e+1)*(ρ+1)*(s+1)*(N-ρ)/(N*qutritPhysicalEdgeDen n s t e)

theorem qutrit_core_mult_pminus_physical (n s t e : ℝ) (ht : t≠0)
    (hs : s≠0) (hd : qutritPhysicalEdgeDen n s t e≠0) :
    let b := coreMultBase (1/t) ((2*t-s)/t) 0 (n/t)
    let E := coreMultEdge (1/t) ((2*t-s)/t) (n/t) (e/t)
    E.minusNum/(b.sig*E.den)=qutritPhysicalPMinus n s t e := by
  dsimp only
  let E := coreMultEdge (1/t) ((2*t-s)/t) (n/t) (e/t)
  have hD : E.den=qutritPhysicalEdgeDen n s t e/t^3 := by
    apply (eq_div_iff (pow_ne_zero _ ht)).2
    simpa only [qutritPhysicalEdgeDen, mul_comm E.den] using qutrit_core_mult_edge_den_scale n s t e ht
  have hP : E.minusNum=56*(e+1)*(s-e+1)^2*(n-s)/t^4 := by
    apply (eq_div_iff (pow_ne_zero _ ht)).2
    simpa only [mul_comm E.minusNum] using qutrit_core_mult_edge_minus_scale n s t e ht
  have hb : (coreMultBase (1/t) ((2*t-s)/t) 0 (n/t)).sig=s/t := by
    simp only [coreMultBase]
    field_simp [ht]
    <;> ring
  change E.minusNum/((coreMultBase (1/t) ((2*t-s)/t) 0 (n/t)).sig*E.den)=_
  rw [hP,hb,hD]
  unfold qutritPhysicalPMinus
  field_simp [ht,hs,hd]
  <;> ring

theorem qutrit_core_mult_pplus_physical (n s t e : ℝ) (ht : t≠0)
    (hn : n-s-1≠0) (hd : qutritPhysicalEdgeDen n s t e≠0) :
    let b := coreMultBase (1/t) ((2*t-s)/t) 0 (n/t)
    let E := coreMultEdge (1/t) ((2*t-s)/t) (n/t) (e/t)
    E.plusNum/(b.n0*E.den)=qutritPhysicalPPlus n s t e := by
  dsimp only
  let E := coreMultEdge (1/t) ((2*t-s)/t) (n/t) (e/t)
  let N := n-s-1
  let ρ := (2*t-s-e-1)/2
  have hD : E.den=qutritPhysicalEdgeDen n s t e/t^3 := by
    apply (eq_div_iff (pow_ne_zero _ ht)).2
    simpa only [qutritPhysicalEdgeDen, mul_comm E.den] using qutrit_core_mult_edge_den_scale n s t e ht
  have hP : E.plusNum=28*(e+1)*(ρ+1)*(s+1)*(N-ρ)/t^4 := by
    apply (eq_div_iff (pow_ne_zero _ ht)).2
    simpa only [mul_comm E.plusNum] using qutrit_core_mult_edge_plus_scale n s t e ht
  have hb : (coreMultBase (1/t) ((2*t-s)/t) 0 (n/t)).n0=N/t := by
    simp only [coreMultBase,N]
    field_simp [ht]
    <;> ring
  change E.plusNum/((coreMultBase (1/t) ((2*t-s)/t) 0 (n/t)).n0*E.den)=_
  rw [hP,hb,hD]
  change _=28*(e+1)*(ρ+1)*(s+1)*(N-ρ)/(N*qutritPhysicalEdgeDen n s t e)
  have hN : N≠0 := hn
  field_simp [ht,hN,hd]
  <;> ring

#print axioms qutrit_core_mult_pminus_physical
#print axioms qutrit_core_mult_pplus_physical
end QuantumFormalizations.HammingBound
