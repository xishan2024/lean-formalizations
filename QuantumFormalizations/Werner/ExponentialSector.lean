module

public import Mathlib.Tactic
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
/-! Sum-preserving linear sector map for the minimum of independent
normalized exponentials. This avoids needing a nonlinear simplex Jacobian. -/

@[expose] public section

noncomputable section

open scoped BigOperators
open Matrix Set
namespace WernerProjective

def sectorMatrix (n : ℕ) (c t : ℝ) : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  fun i j => (if i=j then c else 0)+t

theorem sectorMatrix_det (n : ℕ) (c t : ℝ) (hc : c ≠ 0)
    (hs : c+((n:ℝ)+1)*t=1) :
    (sectorMatrix n c t).det = c^n := by
  let A : Matrix (Fin (n+1)) (Fin 1) ℝ := replicateCol (Fin 1) fun _ => t/c
  let B : Matrix (Fin 1) (Fin (n+1)) ℝ := replicateRow (Fin 1) fun _ => 1
  have he : sectorMatrix n c t = c • (1+A*B) := by
    ext i j
    simp [sectorMatrix, A, B, Matrix.mul_apply, Matrix.one_apply]
    split <;> field_simp [hc] <;> ring
  have hdet : (1+A*B).det =
      1 + (fun _ : Fin (n+1) => (1:ℝ)) ⬝ᵥ (fun _ : Fin (n+1) => t/c) :=
    Matrix.det_one_add_replicateCol_mul_replicateRow (ι := Fin 1)
      (fun _ : Fin (n+1) => t/c) (fun _ : Fin (n+1) => (1:ℝ))
  rw [he, Matrix.det_smul, hdet]
  simp only [Fintype.card_fin, dotProduct, one_mul, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_one, pow_succ, mul_assoc]
  have h : c*(1+((n:ℝ)+1)*(t/c))=1 := by
    calc
      _ = c+((n:ℝ)+1)*t := by field_simp [hc] <;> ring
      _ = 1 := hs
  rw [h, mul_one]

theorem sectorMatrix_mulVec (n : ℕ) (c t : ℝ) (x : Fin (n+1) → ℝ) (i : Fin (n+1)) :
    (sectorMatrix n c t).mulVec x i = c*x i+t*∑ j, x j := by
  classical
  simp [Matrix.mulVec, dotProduct, sectorMatrix, add_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, ite_mul]

def sectorMap (n : ℕ) (c t : ℝ) (x : Fin (n+1) → ℝ) : Fin (n+1) → ℝ :=
  fun i => c*x i+t*∑ j, x j

theorem sectorMap_sum (n : ℕ) (c t : ℝ) (hs : c+((n:ℝ)+1)*t=1)
    (x : Fin (n+1) → ℝ) :
    (∑ i, sectorMap n c t x i) = ∑ i, x i := by
  simp only [sectorMap, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  linear_combination (∑ i, x i) * hs

/-- The event `xᵢ ≥ t ∑ⱼ xⱼ` for all i is the image of the positive
    orthant, and the transformation preserves the total mass. -/
theorem sectorMap_image_orthant (n : ℕ) (c t : ℝ) (hc : 0<c)
    (hs : c+((n:ℝ)+1)*t=1) :
    sectorMap n c t '' {x | ∀ i, 0 ≤ x i} =
       {y | ∀ i, t*(∑ j, y j) ≤ y i} := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    change ∀ i, t*(∑ j, sectorMap n c t x j) ≤ sectorMap n c t x i
    rw [sectorMap_sum n c t hs]
    intro i
    unfold sectorMap
    exact le_add_of_nonneg_left (mul_nonneg hc.le (hx i))
  · intro hy
    change ∀ i, t*(∑ j, y j) ≤ y i at hy
    let x : Fin (n+1) → ℝ := fun i => (y i-t*∑ j, y j)/c
    have hxsum : (∑ i, x i) = ∑ i, y i := by
      dsimp [x]
      rw [← Finset.sum_div, Finset.sum_sub_distrib]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_add, Nat.cast_one]
      apply (div_eq_iff hc.ne').2
      linear_combination -(∑ i, y i)*hs
    refine ⟨x, fun i => div_nonneg (sub_nonneg.mpr (hy i)) hc.le, ?_⟩
    funext i
    dsimp [sectorMap]
    rw [hxsum]
    dsimp [x]
    field_simp [hc.ne'] <;> ring

open MeasureTheory
open scoped ENNReal

/-- For any measurable density depending only on the sum of the coordinates,
    the tail cone has exactly c^n times the weight of the positive orthant.
    Choosing w(s)=exp(-s) gives independent unit exponential weights. -/
theorem sector_weighted_tail (n : ℕ) (c t : ℝ) (hc : 0<c)
    (hs : c+((n:ℝ)+1)*t=1) (w : ℝ → ℝ≥0∞) (hw : Measurable w) :
    (∫⁻ y in {y : Fin (n+1) → ℝ | ∀ i, t*(∑ j, y j) ≤ y i},
      w (∑ j, y j)) =
    ENNReal.ofReal (c^n) *
      (∫⁻ x in {x : Fin (n+1) → ℝ | ∀ i, 0 ≤ x i}, w (∑ j, x j)) := by
  let V := Fin (n+1) → ℝ
  let F : V →ₗ[ℝ] V := Matrix.toLin' (sectorMatrix n c t)
  let T : Set V := {y | ∀ i, t*(∑ j, y j) ≤ y i}
  let S : Set V := {x | ∀ i, 0 ≤ x i}
  let f : V → ℝ≥0∞ := fun y => w (∑ j, y j)
  let a := ENNReal.ofReal (c^n)
  have hF (x : V) : F x = sectorMap n c t x := by
    funext i
    change (sectorMatrix n c t).mulVec x i = sectorMap n c t x i
    rw [sectorMatrix_mulVec]
    rfl
  have hdet : (sectorMatrix n c t).det ≠ 0 := by
    rw [sectorMatrix_det n c t hc.ne' hs]
    exact pow_ne_zero _ hc.ne'
  have hm := Real.map_matrix_volume_pi_eq_smul_volume_pi hdet
  rw [sectorMatrix_det n c t hc.ne' hs, abs_of_pos (inv_pos.mpr (pow_pos hc n)),
    ENNReal.ofReal_inv_of_pos (pow_pos hc n)] at hm
  change Measure.map F volume = a⁻¹ • volume at hm
  have hT : MeasurableSet T := by
    change MeasurableSet {y : V | ∀ i, t*(∑ j, y j) ≤ y i}
    rw [setOf_forall]
    exact MeasurableSet.iInter fun i =>
      ((continuous_const.mul (continuous_finset_sum _ fun j _ => continuous_apply j)).measurable)
        |> fun hl => measurableSet_le hl ((continuous_apply i).measurable)
  have hfm : Measurable f :=
    hw.comp ((continuous_finset_sum _ fun j _ => continuous_apply j).measurable)
  have hpre : F ⁻¹' T = S := by
    ext x
    change (∀ i, t*(∑ j, F x j) ≤ F x i) ↔ ∀ i, 0≤x i
    rw [hF, sectorMap_sum n c t hs]
    simp only [sectorMap]
    constructor
    · intro h i
      exact nonneg_of_mul_nonneg_right (by linarith [h i]) hc
    · intro h i
      linarith [mul_nonneg hc.le (h i)]
  have hcomp : (fun x => f (F x)) = f := by
    funext x
    change w (∑ j, F x j) = w (∑ j, x j)
    rw [hF, sectorMap_sum n c t hs]
  have h := setLIntegral_map (μ:=volume) hT hfm F.continuous_on_pi.measurable
  rw [hm, hpre, hcomp, Measure.restrict_smul, lintegral_smul_measure] at h
  simp only [smul_eq_mul] at h
  have ha0 : a ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr (pow_pos hc n))
  have hat : a ≠ ⊤ := ENNReal.ofReal_ne_top
  change (∫⁻ y in T, f y) = a * (∫⁻ x in S, f x)
  rw [← h, ← mul_assoc, ENNReal.mul_inv_cancel ha0 hat, one_mul]

#print axioms WernerProjective.sector_weighted_tail
#print axioms WernerProjective.sectorMatrix_det
#print axioms WernerProjective.sectorMap_image_orthant
end WernerProjective
