module

public import QuantumFormalizations.HammingBound.RainsBoundaryAssembly
public import QuantumFormalizations.HammingBound.RainsHomogeneous

@[expose] public section

namespace QuantumFormalizations.HammingBound
open scoped BigOperators PowerSeries
open Polynomial

private theorem rainsOrdinary_series (m : ℕ) (a : ℕ → ℝ)
    (ha : ∀ x y : ℝ, rainsForm (2*m) a ((x+3*y)/2) ((x-y)/2) =
      -rainsForm (2*m) a x y) (hm : 0 < m) :
    ((rainsFormAtOne (2*m) a : ℝ[X]) : ℝ⟦X⟧) =
      rainsExpansion (2*m) (m-1) (rainsBasisCoeff m a) := by
  have hp := congrArg (Polynomial.coeToPowerSeries.ringHom (R:=ℝ))
    (rainsOrdinary_forms m a ha)
  rw [map_sum] at hp
  simp only [Polynomial.coeToPowerSeries.ringHom_apply] at hp
  unfold rainsExpansion
  rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hm.ne')]
  convert hp using 1
  apply Finset.sum_congr rfl
  intro j _
  have h3 := map_natCast (Polynomial.coeToPowerSeries.ringHom (R:=ℝ)) 3
  change ((3:ℝ[X]):ℝ⟦X⟧) = 3 at h3
  simp [rainsBasisPoly, rainsBasis, Polynomial.coe_mul, Polynomial.coe_pow,
    Polynomial.coe_sub, Polynomial.coe_add, Polynomial.coe_C, Polynomial.coe_X,h3]

/-- Weight and shadow forms of an exact code are inconsistent at the
critical forbidden length n = 6t−2. -/
theorem rainsForms_critical_impossible (t : ℕ) (ht : 2 ≤ t) (a b : ℕ → ℝ)
    (h0 : 0 < a 0) (hA : ∀ i ≤ 2*t, 0 ≤ a i)
    (hB : ∀ i, 0 ≤ b i)
    (ha : ∀ x y : ℝ, rainsForm (6*t-2) a ((x+3*y)/2) ((x-y)/2) =
      -rainsForm (6*t-2) a x y)
    (hs : ∀ x y : ℝ, rainsForm (6*t-2) a ((x+3*y)/2) ((y-x)/2) =
      rainsForm (6*t-2) b x y - rainsForm (6*t-2) b (-x) y) : False := by
  let k := 3*t-2
  have hn : 2*(k+1)=6*t-2 := by dsimp [k]; omega
  have hAS : ∀ x y : ℝ, rainsForm (2*(k+1)) a ((x+3*y)/2) ((x-y)/2) =
      -rainsForm (2*(k+1)) a x y := by simpa only [hn] using ha
  have hSS : ∀ x y : ℝ, rainsForm (2*(k+1)) a ((x+3*y)/2) ((y-x)/2) =
      rainsForm (2*(k+1)) b x y - rainsForm (2*(k+1)) b (-x) y := by
    simpa only [hn] using hs
  have hord := rainsOrdinary_series (k+1) a hAS (by omega)
  simp only [Nat.add_sub_cancel_right,hn] at hord
  have hcoeff (i : ℕ) (hi : i ≤ 2*t) :
      PowerSeries.coeff (R := ℝ) i (rainsExpansion (6*t-2) k (rainsBasisCoeff (k+1) a)) =
        a i := by
    rw [←hord, Polynomial.coeff_coe, rainsFormAtOne_coeff]
    omega
  refine rainsBoundary_antiinvariants_impossible t k (rainsBasisCoeff (k+1) a)
    (fun j => 2*b (2*j+1)) (rainsBasisScale (k+1)) (by omega) (by dsimp [k]; omega)
    (fun j => mul_nonneg (by norm_num) (hB _))
    (rainsBasisScale_pos _) ?h0 ?hA (rainsShadow_forms k a b hAS hSS)
  · rwa [hcoeff 0 (by omega)]
  · intro i hi
    rw [hcoeff i hi]
    exact hA i hi

#print axioms rainsForms_critical_impossible
end QuantumFormalizations.HammingBound
