module

public import Mathlib.Analysis.Matrix.Order

public import QuantumFormalizations.Werner.ProjectiveMatrices

/-! A joint density operator with a pure first marginal factors.
This uses positivity of a rectangular Gram matrix, not an assumption
about the ensemble decomposition of the joint density operator. -/

@[expose] public section

noncomputable section
open Matrix
open scoped BigOperators Matrix ComplexConjugate ComplexOrder
namespace WernerThreshold

variable {d : ℕ}
abbrev TwinLocal (d : ℕ) := Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ

def traceRight (A : TwinLocal d) : Local d := fun i j => ∑ k, A (i,k) (j,k)

theorem traceRight_posSemidef (A : TwinLocal d) (hA : A.PosSemidef) :
    (traceRight A).PosSemidef := by
  have he : traceRight A = ∑ k : Fin d, A.submatrix (fun i => (i,k)) (fun i => (i,k)) := by
    ext i j
    rw [traceRight, Matrix.sum_apply]
    rfl
  rw [he]
  classical
  generalize (Finset.univ : Finset (Fin d)) = s
  induction s using Finset.induction_on with
  | empty => simp [Matrix.PosSemidef.zero]
  | insert k s hk ih =>
    rw [Finset.sum_insert hk]
    exact (hA.submatrix (fun i => (i,k))).add ih

theorem trace_traceRight (A : TwinLocal d) : (traceRight A).trace = A.trace := by
  simp only [Matrix.trace, Matrix.diag, traceRight, Fintype.sum_prod_type]

theorem gram_matrix_mulVec_zero {J K : Type*} [Fintype J] [Fintype K]
    (B : Matrix J K ℂ) (x : K → ℂ) (h : (Bᴴ*B) *ᵥ x=0) : B *ᵥ x=0 := by
  apply dotProduct_star_self_eq_zero.mp
  have he := congrArg (dotProduct (star x)) h
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose,
    star_star, dotProduct_zero] at he
  exact he

open scoped MatrixOrder in
theorem pure_marginal_factors (A : TwinLocal d) (hA : A.PosSemidef)
    (v : Fin d → ℂ) (hv : (∑ i, Complex.normSq (v i))=1)
    (hm : traceRight A = outer v) :
    ∃ D : Local d, D.PosSemidef ∧ ∀ a b c e, A (a,b) (c,e)=outer v a c * D b e := by
  obtain ⟨B,hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  change A = Bᴴ * B at hB
  let C : Matrix (Fin d × (Fin d × Fin d)) (Fin d) ℂ := fun k i => B k.2 (i,k.1)
  have hC : Cᴴ*C = outer v := by
    rw [← hm, hB]
    ext i j
    change (Cᴴ*C) i j = ∑ k : Fin d, (Bᴴ*B) (i,k) (j,k)
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
      Fintype.sum_prod_type]
    rfl
  have hnorm : (∑ j, conj (v j)*v j)=1 := by
    simp_rw [mul_comm (conj _), Complex.mul_conj, ← Complex.ofReal_sum, hv, Complex.ofReal_one]
  let x (i : Fin d) : Fin d → ℂ := Pi.single i 1 - conj (v i) • v
  have hx (i : Fin d) : (outer v) *ᵥ x i = 0 := by
    have hvec : (outer v) *ᵥ v = v := by
      ext a
      change ∑ j, (v a * conj (v j)) * v j = v a
      simp_rw [mul_assoc, ← Finset.mul_sum, hnorm, mul_one]
    dsimp only [x]
    rw [Matrix.mulVec_sub, Matrix.mulVec_single_one, Matrix.mulVec_smul, hvec]
    ext a
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_eq_zero]
    exact mul_comm _ _
  have hCZ (i : Fin d) : C *ᵥ x i = 0 :=
    gram_matrix_mulVec_zero C _ (by rw [hC]; exact hx i)
  let E : Matrix (Fin d × Fin d) (Fin d) ℂ := fun r b => ∑ j, B r (j,b)*v j
  have hform (r : Fin d × Fin d) (i k : Fin d) :
      B r (i,k) = conj (v i) * E r k := by
    have hi := congrFun (hCZ i) (k,r)
    simp only [x, Matrix.mulVec_sub, Matrix.mulVec_single_one, Matrix.mulVec_smul,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_eq_zero] at hi
    exact hi
  refine ⟨Eᴴ * E, Matrix.posSemidef_conjTranspose_mul_self E, fun a b c e => ?_⟩
  rw [hB, Matrix.mul_apply, Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, Complex.star_def]
  simp_rw [hform, map_mul, Complex.conj_conj, outer, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by ring)

theorem trace_product_factor (A : TwinLocal d) (v : Fin d → ℂ)
    (hv : (∑ i, Complex.normSq (v i))=1) (D : Local d)
    (h : ∀ a b c e, A (a,b) (c,e)=outer v a c * D b e) :
    A.trace = D.trace := by
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, h, outer, Complex.mul_conj,
    ← Finset.mul_sum, ← Finset.sum_mul, ← Complex.ofReal_sum, hv, Complex.ofReal_one, one_mul]

#print axioms WernerThreshold.pure_marginal_factors
end WernerThreshold
