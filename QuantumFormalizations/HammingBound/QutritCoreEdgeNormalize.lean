module

public import QuantumFormalizations.HammingBound.QutritCoreMultiplierAlgebra

@[expose] public section

namespace QuantumFormalizations.HammingBound

/-- Clearing the physical scale in the edge denominator in (S-mult-D). -/
theorem qutrit_core_mult_edge_den_scale (n s t e : ℝ) (ht : t ≠ 0) :
    let N := n-s-1
    let ρ := (2*t-s-e-1)/2
    let a := s-e+1
    t^3*(coreMultEdge (1/t) ((2*t-s)/t) (n/t) (e/t)).den =
      32*e*(e+1)*(N-ρ)+49*a^2*(ρ+1) := by
  simp only [coreMultEdge]
  field_simp [ht]
  <;> ring

/-- The two numerators have the same cubic scale as the edge denominator
after factoring out the shell or radial denominator. -/
theorem qutrit_core_mult_edge_minus_scale (n s t e : ℝ) (ht : t ≠ 0) :
    t^4*(coreMultEdge (1/t) ((2*t-s)/t) (n/t) (e/t)).minusNum =
      56*(e+1)*(s-e+1)^2*(n-s) := by
  simp only [coreMultEdge]
  field_simp [ht]
  <;> ring

theorem qutrit_core_mult_edge_plus_scale (n s t e : ℝ) (ht : t ≠ 0) :
    let N := n-s-1
    let ρ := (2*t-s-e-1)/2
    t^4*(coreMultEdge (1/t) ((2*t-s)/t) (n/t) (e/t)).plusNum =
      28*(e+1)*(ρ+1)*(s+1)*(N-ρ) := by
  simp only [coreMultEdge]
  field_simp [ht]
  <;> ring

end QuantumFormalizations.HammingBound
