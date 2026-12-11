module

public import QuantumFormalizations.HammingBound.RainsAntiPolynomial
public import QuantumFormalizations.HammingBound.RainsCoefficient

@[expose] public section

namespace QuantumFormalizations.HammingBound
open scoped BigOperators PowerSeries
open Polynomial

/-- Given the two equivalent forms of the shadow polynomial, the physical
boundary length is impossible: no caps on the high ordinary coefficients. -/
theorem rainsBoundary_antiinvariants_impossible (t k : ℕ) (e s scale : ℕ → ℝ)
    (ht : 1 ≤ t) (hk : 2*t ≤ k) (hS : ∀ j, 0 ≤ s j)
    (hx : ∀ j, 0<scale j)
    (h0 : 0 < PowerSeries.coeff (R := ℝ) 0 (rainsExpansion (6*t-2) k e))
    (hA : ∀ j ≤ 2*t, 0 ≤ PowerSeries.coeff (R := ℝ) j (rainsExpansion (6*t-2) k e))
    (hform : rainsReverse k s =
      ∑ j ∈ Finset.range (k+1), C (scale j * e j)*(1-X)^j) : False := by
  obtain ⟨ha1,ha2⟩ := rainsExpansion_boundary_A t k e ht hk h0 hA
  have hSO := rainsShadow_equality_of_forms k (2*t-1) (by omega) s _ hform
  have hSE := rainsShadow_equality_of_forms k (2*t) hk s _ hform
  change scale (2*t-1) * e (2*t-1) = (-1:ℝ)^(2*t-1) * rainsShadowSum k (2*t-1) s at hSO
  change scale (2*t) * e (2*t) = (-1:ℝ)^(2*t) * rainsShadowSum k (2*t) s at hSE
  have hpowE : (-1:ℝ)^(2*t) = 1 := by rw [pow_mul]; norm_num
  have hpowO : (-1:ℝ)^(2*t-1) = -1 := by
    have hh : ((-1:ℝ)^(2*t-1))*(-1) = 1 := by
      rw [←pow_succ,show 2*t-1+1=2*t by omega,hpowE]
    linarith
  rw [hpowO,neg_one_mul] at hSO
  rw [hpowE,one_mul] at hSE
  exact rainsShadowBoundary_contradiction t k e s ht hk hS ha1 ha2 _ _ (hx _) (hx _) hSO hSE

#print axioms rainsBoundary_antiinvariants_impossible
end QuantumFormalizations.HammingBound
