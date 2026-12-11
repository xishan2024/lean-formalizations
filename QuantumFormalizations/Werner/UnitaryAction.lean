module

public import QuantumFormalizations.Werner.UnitaryHaar
public import QuantumFormalizations.Werner.GaussianUnitary

/-! The coordinate action of an actual complex unitary matrix preserves the
Euclidean norm and the product Gaussian law. -/

@[expose] public section

noncomputable section
open Matrix MeasureTheory
open scoped BigOperators Matrix
namespace WernerProjective
open WernerThreshold

theorem dot_gaussian_gram {d : ℕ} (z : Fin d → ℂ) :
    (star z ⬝ᵥ z).re = ∑ i, Complex.normSq (z i) := by
  simp only [dotProduct, Complex.re_sum, Pi.star_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [show star (z i) = (starRingEnd ℂ) (z i) from rfl,
    ← Complex.normSq_eq_conj_mul_self]
  simp

theorem unitary_preserves_normSq_sum {d : ℕ} (U : UnitaryMatrices d) (z : Fin d → ℂ) :
    (∑ i, Complex.normSq (((U : Matrix (Fin d) (Fin d) ℂ).mulVec z) i)) =
      ∑ i, Complex.normSq (z i) := by
  have hM : ((U : Matrix (Fin d) (Fin d) ℂ)ᴴ) * (U : Matrix (Fin d) (Fin d) ℂ) = 1 :=
    Matrix.UnitaryGroup.star_mul_self U
  rw [← dot_gaussian_gram, ← dot_gaussian_gram, Matrix.star_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hM, Matrix.vecMul_one]

def unitaryCartesian (d : ℕ) : CSpace d ≃ₗ[ℂ] (Fin d → ℂ) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin d => ℂ)).toLinearEquiv

def unitaryEuclideanIso {d : ℕ} (U : UnitaryMatrices d) : CSpace d ≃ₗᵢ[ℂ] CSpace d where
  toLinearEquiv := (unitaryCartesian d).trans
    ((Matrix.UnitaryGroup.toLinearEquiv U).trans (unitaryCartesian d).symm)
  norm_map' z := by
    let g := (unitaryCartesian d).trans
      ((Matrix.UnitaryGroup.toLinearEquiv U).trans (unitaryCartesian d).symm)
    change ‖g z‖ = ‖z‖
    have h1 := PiLp.norm_sq_eq_of_L2 (fun _ : Fin d => ℂ) (g z)
    have h2 := PiLp.norm_sq_eq_of_L2 (fun _ : Fin d => ℂ) z
    have h := unitary_preserves_normSq_sum U (unitaryCartesian d z)
    have he : (unitaryCartesian d) (g z) =
        (U : Matrix (Fin d) (Fin d) ℂ).mulVec (unitaryCartesian d z) := by
      dsimp only [g, LinearEquiv.trans_apply]
      rw [LinearEquiv.apply_symm_apply]
      rfl
    change ‖g z‖^2 = ∑ i, ‖(unitaryCartesian d (g z)) i‖^2 at h1
    change ‖z‖^2 = ∑ i, ‖(unitaryCartesian d z) i‖^2 at h2
    rw [he] at h1
    simp_rw [Complex.sq_norm] at h1 h2
    have hs : ‖g z‖^2 = ‖z‖^2 := h1.trans (h.trans h2.symm)
    nlinarith [norm_nonneg (g z), norm_nonneg z]

private def unitaryEuclideanIsoR {d : ℕ} (U : UnitaryMatrices d) : CSpace d ≃ₗᵢ[ℝ] CSpace d :=
  { (unitaryEuclideanIso U).toLinearEquiv.restrictScalars ℝ with
    norm_map' := (unitaryEuclideanIso U).norm_map }

theorem unitary_preserves_gaussian {d : ℕ} (U : UnitaryMatrices d) :
    (standardGaussian d).map (fun z =>
      (U : Matrix (Fin d) (Fin d) ℂ).mulVec z) = standardGaussian d := by
  have h := standardGaussian_isometry (unitaryEuclideanIsoR U)
  have he : gaussianIsometryMap (unitaryEuclideanIsoR U) =
        (fun z => (U : Matrix (Fin d) (Fin d) ℂ).mulVec z) := by
    funext z i
    rfl
  simpa only [he] using h

#print axioms WernerProjective.unitary_preserves_normSq_sum
#print axioms WernerProjective.unitary_preserves_gaussian
end WernerProjective
