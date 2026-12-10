import QuantumFormalizations.HammingBound.QutritHalfGapMonotonic
import QuantumFormalizations.HammingBound.QutritCoreHalfGapAlgebra

namespace QuantumFormalizations.HammingBound

/-- Re-identify the numerator certificate's left-hand rational expression
with the A(q*) + B(q*) local shell-charge bound at the endpoint. -/
theorem halfGapChargeBound_eq_AB (x u w : ℝ) (hu : 0≤u) :
    let z₁ := coreHalfGapZ x u (w-x)
    let z₂ := coreHalfGapZ x u (w+x)
    let q := u/(8*(76/17+u))
    halfGapChargeBound x u w =
      realBridgeA q+realBridgeB q*(z₁.1/z₁.2+z₂.1/z₂.2) := by
  dsimp only
  let q : ℝ := u/(8*(76/17+u))
  let a : ℝ := 76/17
  have hq : q=u/(8*(a+u)) := rfl
  have ha : 0<a+u := by dsimp [a]; linarith
  have hq' : q<1 := by
    rw [hq]
    apply (div_lt_iff₀ (by linarith : 0<8*(a+u))).mpr
    dsimp [a]
    linarith
  have hD : 0<8*a+7*u := by dsimp [a]; linarith
  have hb : (8*a+9*u)/(8*(a+u)) = 1+q := by
    rw [hq]
    field_simp [ha.ne']
    ring
  have he : 1-q=(8*a+7*u)/(8*(a+u)) := by
    rw [hq]
    field_simp [ha.ne']
    ring
  have hp : 64*(a+2*u)*(a+u)/(8*a+7*u)^2 = (1+8*q)/(1-q)^2 := by
    rw [he,hq]
    field_simp [ha.ne',hD.ne']
    ring
  let z := (coreHalfGapZ x u (w-x)).1/(coreHalfGapZ x u (w-x)).2 +
    (coreHalfGapZ x u (w+x)).1/(coreHalfGapZ x u (w+x)).2
  change (64*(a+2*u)*(a+u)/(8*a+7*u)^2)*((8*a+9*u)/(8*(a+u))+2*z) =
    realBridgeA q+realBridgeB q*z
  rw [hb,hp]
  unfold realBridgeA realBridgeB
  ring

theorem coreEndpointQ_normalize (t s : ℝ) (ht : t≠0) :
    realBridgeQ ((72/17)*t) t (2*t-s) =
      ((2*t-s)/t)/(8*(76/17+(2*t-s)/t)) := by
  unfold realBridgeQ
  have h : (76/17:ℝ)+(2*t-s)/t =
      (2*((72/17:ℝ)*t)-4*t+(2*t-s))/t := by
    field_simp [ht]
    ring
  rw [h,←mul_div_assoc,div_div_div_cancel_right₀ ht]

#print axioms QuantumFormalizations.HammingBound.coreEndpointQ_normalize
#print axioms QuantumFormalizations.HammingBound.halfGapChargeBound_eq_AB
end QuantumFormalizations.HammingBound
