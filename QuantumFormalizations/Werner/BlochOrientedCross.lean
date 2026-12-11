module

public import QuantumFormalizations.Werner.QubitSignGap
public import Mathlib.LinearAlgebra.CrossProduct

@[expose] public section

open scoped Matrix

noncomputable section


namespace WernerThreshold
open scoped Matrix RealInnerProductSpace BigOperators

noncomputable def blochFrameVector (F : BlochFrame) (i : Fin 3) : Fin 3 → ℝ :=
  fun j => (F.val i) j

theorem blochFrameVector_dot (F : BlochFrame) (i j : Fin 3) :
    blochFrameVector F i ⬝ᵥ blochFrameVector F j = if i=j then 1 else 0 := by
  have H : ⟪F.val i,F.val j⟫ = if i=j then (1 : ℝ) else 0 :=
    orthonormal_iff_ite.mp F.val.orthonormal i j
  rw [PiLp.inner_apply] at H
  simp only [dotProduct, blochFrameVector]
  rw [← H]
  apply Finset.sum_congr rfl
  intro k _
  exact mul_comm _ _

private theorem blochFrame_triple (F : BlochFrame) :
    blochFrameVector F 0 ⬝ᵥ (blochFrameVector F 1 ⨯₃ blochFrameVector F 2) = 1 := by
  rw [triple_product_eq_det]
  have H : (![blochFrameVector F 0, blochFrameVector F 1, blochFrameVector F 2] :
        Matrix (Fin 3) (Fin 3) ℝ) = (blochStd.toBasis.toMatrix F.val)ᵀ := by
    ext i j
    rw [Matrix.transpose_apply, Module.Basis.toMatrix_apply,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
    simp only [blochStd, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left,
      RCLike.conj_to_real, one_mul]
    fin_cases i <;> rfl
  rw [H, Matrix.det_transpose, ← Module.Basis.det_apply]
  exact F.property

private theorem unitVector_eq_of_dot_one (x y : Fin 3 → ℝ)
    (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) (hxy : x ⬝ᵥ y = 1) : x=y := by
  have hz : (x-y) ⬝ᵥ (x-y) = 0 := by
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, hx, hy, hxy, dotProduct_comm y x, hxy]
    norm_num
  change (∑ i, (x i-y i)*(x i-y i)) = 0 at hz
  have H (i : Fin 3) : (x i-y i)*(x i-y i) ≤ 0 := by
    rw [← hz]
    exact Finset.single_le_sum (fun j _ => mul_self_nonneg (x j-y j)) (Finset.mem_univ i)
  funext i
  nlinarith [H i]

private theorem cyclic_cross_from_triple (F : BlochFrame) (i j k : Fin 3) (hij : i ≠ j)
    (hT : blochFrameVector F k ⬝ᵥ (blochFrameVector F i ⨯₃ blochFrameVector F j) = 1) :
    blochFrameVector F i ⨯₃ blochFrameVector F j = blochFrameVector F k := by
  apply unitVector_eq_of_dot_one
  · rw [cross_dot_cross, blochFrameVector_dot, blochFrameVector_dot, blochFrameVector_dot,
      blochFrameVector_dot]
    simp [hij,hij.symm]
  · simp [blochFrameVector_dot]
  · rwa [dotProduct_comm]

theorem blochFrame_cross01 (F : BlochFrame) :
    blochFrameVector F 0 ⨯₃ blochFrameVector F 1 = blochFrameVector F 2 := by
  apply cyclic_cross_from_triple F _ _ _ (by decide)
  rw [triple_product_permutation]
  exact blochFrame_triple F

theorem blochFrame_cross12 (F : BlochFrame) :
    blochFrameVector F 1 ⨯₃ blochFrameVector F 2 = blochFrameVector F 0 :=
  cyclic_cross_from_triple F _ _ _ (by decide) (blochFrame_triple F)

theorem blochFrame_cross20 (F : BlochFrame) :
    blochFrameVector F 2 ⨯₃ blochFrameVector F 0 = blochFrameVector F 1 := by
  apply cyclic_cross_from_triple F _ _ _ (by decide)
  rw [triple_product_permutation, triple_product_permutation]
  exact blochFrame_triple F

theorem blochFrame_cross10 (F : BlochFrame) :
    blochFrameVector F 1 ⨯₃ blochFrameVector F 0 = -blochFrameVector F 2 := by
  rw [← cross_anticomm, blochFrame_cross01]

theorem blochFrame_cross21 (F : BlochFrame) :
    blochFrameVector F 2 ⨯₃ blochFrameVector F 1 = -blochFrameVector F 0 := by
  rw [← cross_anticomm, blochFrame_cross12]

theorem blochFrame_cross02 (F : BlochFrame) :
    blochFrameVector F 0 ⨯₃ blochFrameVector F 2 = -blochFrameVector F 1 := by
  rw [← cross_anticomm, blochFrame_cross20]

theorem blochFrame_coordinate_dot (F : BlochFrame) (x : BlochSphere) (i : Fin 3) :
    blochCoordinate F x i = blochFrameVector F i ⬝ᵥ (fun j => x.val j) := by
  rw [blochCoordinate, PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro k _
  exact mul_comm _ _

end WernerThreshold
