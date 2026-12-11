module

public import QuantumFormalizations.HammingBound.CriticalPropagation
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

/-! Scalar comparison used after the node-edge estimate, (S141)–(S145). -/
namespace QuantumFormalizations.HammingBound

noncomputable def jacobiA (z : ℝ) := (1+15*z)*(1+z)/(1-z)^2
noncomputable def jacobiB (z : ℝ) := 2*(1+15*z)/(1-z)^2
noncomputable def jacobiTheta (z : ℝ) := 9*(1+30*z)^2/((1-15*z)*(8+420*z))

/-- The exact tangent-line bound (S142), written using the equivalent
coefficient `3/4 * sqrt (2*z)`. -/
theorem jacobi_sqrt_affine (z : ℝ) (hz : 0 ≤ z) :
    3/4 * Real.sqrt (2*z) ≤ 15/2*z+3/80 := by
  have hs := Real.sq_sqrt (show 0 ≤ 2*z by positivity)
  nlinarith only [sq_nonneg (10*Real.sqrt (2*z)-1),hs]

/-- The quadratic in the numerator of (S143) is strictly positive. -/
theorem jacobi_quadratic_pos (z : ℝ) : 0 < 22440*z^2-575*z+4 := by
  nlinarith only [sq_nonneg (44880*z-575)]

/-- The scalar majorant dominates the Jacobi bound throughout the interval. -/
theorem jacobi_scalar_comparison (z : ℝ) (hz : 0 ≤ z) (hmax : z ≤ 1/45) :
    jacobiA z+jacobiB z*(3/4*Real.sqrt (2*z)) ≤ jacobiTheta z := by
  have h1 : 0 < 1-z := by linarith
  have h2 : 0 < 1-15*z := by linarith
  have h3 : 0 < 8+420*z := by linarith
  have h4 : 0 < 105*z+2 := by linarith
  have hb : 0 ≤ jacobiB z := by unfold jacobiB; positivity
  have hnum : 0 < 15201000*z^4+1147275*z^3+22440*z^2-575*z+4 := by
    have h : 0 ≤ 15201000*z^4+1147275*z^3 := by positivity
    linarith only [h,jacobi_quadratic_pos z]
  have hquot : 0 ≤ (15201000*z^4+1147275*z^3+22440*z^2-575*z+4) /
          (40*(1-z)^2*(1-15*z)*(105*z+2)) := div_nonneg hnum.le (by positivity)
  have hid : jacobiTheta z-jacobiA z-jacobiB z*(15/2*z+3/80) =
      (15201000*z^4+1147275*z^3+22440*z^2-575*z+4) /
        (40*(1-z)^2*(1-15*z)*(105*z+2)) := by
    unfold jacobiTheta jacobiA jacobiB
    field_simp (disch := first | positivity | linarith) [h1.ne',h2.ne',h3.ne',h4.ne']
    ring
  have hlin := mul_le_mul_of_nonneg_left (jacobi_sqrt_affine z hz) hb
  linarith only [hid,hquot,hlin]

#print axioms QuantumFormalizations.HammingBound.jacobi_scalar_comparison
end QuantumFormalizations.HammingBound
