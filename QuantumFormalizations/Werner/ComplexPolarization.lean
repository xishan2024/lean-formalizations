module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Tactic

/-! Polarization for arbitrary complex matrices and entrywise integration. -/

@[expose] public section

noncomputable section
open MeasureTheory Matrix
open scoped BigOperators ComplexConjugate Matrix ComplexOrder
namespace WernerThreshold

variable {J : Type*} [Fintype J] [DecidableEq J]

def sesqMatrix (A : Matrix J J ℂ) (x y : J → ℂ) : ℂ :=
  dotProduct (star x) (A *ᵥ y)

theorem sesqMatrix_expand (A : Matrix J J ℂ) (x y : J → ℂ) :
    sesqMatrix A x y = ∑ i, ∑ j, conj (x i) * A i j * y j := by
  simp only [sesqMatrix, Matrix.mulVec, dotProduct, Pi.star_apply, Complex.star_def]
  simp_rw [Finset.mul_sum, mul_assoc]

theorem sesqMatrix_sub (A B : Matrix J J ℂ) (x y : J → ℂ) :
    sesqMatrix (A-B) x y = sesqMatrix A x y - sesqMatrix B x y := by
  simp only [sesqMatrix, sub_mulVec, dotProduct_sub]

theorem sesqMatrix_add_diag (A : Matrix J J ℂ) (x y : J → ℂ) :
    sesqMatrix A (x+y) (x+y) =
      sesqMatrix A x x + sesqMatrix A x y + (sesqMatrix A y x + sesqMatrix A y y) := by
  simp [sesqMatrix, star_add, mulVec_add, add_dotProduct, dotProduct_add]
  ring

theorem sesqMatrix_add_i_diag (A : Matrix J J ℂ) (x y : J → ℂ) :
    sesqMatrix A (x+Complex.I • y) (x+Complex.I • y) =
      sesqMatrix A x x + Complex.I * sesqMatrix A x y -
        Complex.I * sesqMatrix A y x + sesqMatrix A y y := by
  simp only [sesqMatrix, star_add, star_smul, mulVec_add, mulVec_smul,
    add_dotProduct, dotProduct_add, dotProduct_smul, smul_dotProduct, smul_eq_mul,
    Complex.star_def, Complex.conj_I]
  ring_nf
  simp [Complex.I_sq]
  <;> ring

theorem matrix_ext_of_complex_quadratic {A B : Matrix J J ℂ}
    (h : ∀ x, sesqMatrix A x x = sesqMatrix B x x) : A = B := by
  have hz (x : J → ℂ) : sesqMatrix (A-B) x x = 0 := by
    rw [sesqMatrix_sub, h x, sub_self]
  have he (x y : J → ℂ) : sesqMatrix (A-B) x y = 0 := by
    have hr := hz (x+y)
    rw [sesqMatrix_add_diag, hz x, hz y] at hr
    have hi := hz (x+Complex.I • y)
    rw [sesqMatrix_add_i_diag, hz x, hz y] at hi
    have hp : Complex.I * (sesqMatrix (A-B) x y - sesqMatrix (A-B) y x) = 0 := by
      linear_combination hi
    rcases mul_eq_zero.mp hp with hn | hy
    · exact (Complex.I_ne_zero hn).elim
    · linear_combination (hr + hy) / 2
  ext i j
  let ei : J → ℂ := Pi.single i 1
  let ej : J → ℂ := Pi.single j 1
  have h0 := he ei ej
  have hstar : star ei = ei := by
    ext k
    by_cases hk : k=i <;> simp [ei, hk, Pi.single_eq_of_ne]
  rw [sesqMatrix, hstar] at h0
  simpa [ei, ej, single_dotProduct, mulVec_single_one, sub_eq_zero] using h0

theorem integral_sesqMatrix {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (A : X → Matrix J J ℂ) (hA : ∀ i j, Integrable (fun x => A x i j) μ)
    (v w : J → ℂ) :
    (∫ x, sesqMatrix (A x) v w ∂μ) =
      sesqMatrix (fun i j => ∫ x, A x i j ∂μ) v w := by
  simp_rw [sesqMatrix_expand]
  have hi (i j : J) : Integrable (fun x => conj (v i) * A x i j * w j) μ :=
    ((hA i j).const_mul _).mul_const _
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => hi i j))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finset_sum _ (fun j _ => hi i j)]
  simp [integral_mul_const, integral_const_mul, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

theorem sesqMatrix_real_of_nonneg {A : Matrix J J ℂ} (hA : A.PosSemidef) (v : J → ℂ) :
    ((sesqMatrix A v v).re : ℂ) = sesqMatrix A v v := by
  have h := (RCLike.nonneg_iff (K:=ℂ)).mp (hA.dotProduct_mulVec_nonneg v)
  apply Complex.ext
  · simp
  · exact h.2.symm

#print axioms WernerThreshold.matrix_ext_of_complex_quadratic
#print axioms WernerThreshold.integral_sesqMatrix
end WernerThreshold
