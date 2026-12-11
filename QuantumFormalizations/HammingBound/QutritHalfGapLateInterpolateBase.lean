module

public import QuantumFormalizations.HammingBound.QutritEarlyGapInterpolate
public import QuantumFormalizations.HammingBound.QutritHalfGapLateInteriorData
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Tactic.ComputeDegree

@[expose] public section
namespace QuantumFormalizations.HammingBound
open scoped BigOperators Matrix
open Polynomial

set_option maxHeartbeats 0
set_option maxRecDepth 16000

noncomputable def gapLateExpr (r : Fin 3 → ℝ) : ℝ :=
  let X := r 0
  let Y := r 1
  let P := r 2
  let x := X/10
  let u := 29/200+(171/200)*Y
  coreHalfGapNumerator x u (x+P*(u-x))

noncomputable def gapLateZRow (u v : ℕ) (P : ℝ) : ℝ :=
  ∑ w ∈ Finset.range (6+1), (gapLateCoeff ![u,v,w]:ℝ)*P^w

noncomputable def gapLateYRow (u : ℕ) (Y P : ℝ) : ℝ :=
  ∑ v ∈ Finset.range (13+1), Y^v*gapLateZRow u v P
noncomputable def lateGapPolynomial (y p : ℝ) : Polynomial ℝ :=
  let x : Polynomial ℝ := C (1/10)*X
  let u := C (29/200+(171/200)*y)
  let w := x+C p*(u-x)
  C (48573594213171200000000000000000000000000 : ℝ) * halfGapPolynomialNumerator x u w

noncomputable def lateGapCoefficientPolynomial (y p : ℝ) : Polynomial ℝ :=
  ∑ u ∈ Finset.range 11, C (gapLateYRow u y p) * X^u

private theorem lateHalfGapPolynomialZ_eval (x u v : Polynomial ℝ) (a : ℝ) :
    (eval a (halfGapPolynomialZ x u v).1,eval a (halfGapPolynomialZ x u v).2) =
      coreHalfGapZ (eval a x) (eval a u) (eval a v) := by
  unfold halfGapPolynomialZ coreHalfGapZ
  dsimp only
  simp only [eval_add,eval_sub,eval_mul,eval_pow,eval_C,eval_ofNat,eval_one]
  apply Prod.ext <;> dsimp only <;> ring

private theorem lateHalfGapPolynomialNumerator_eval (x u w : Polynomial ℝ) (a : ℝ) :
    eval a (halfGapPolynomialNumerator x u w) =
      coreHalfGapNumerator (eval a x) (eval a u) (eval a w) := by
  have hm := lateHalfGapPolynomialZ_eval x u (w-x) a
  have hp := lateHalfGapPolynomialZ_eval x u (w+x) a
  simp only [eval_sub,eval_add] at hm hp
  unfold halfGapPolynomialNumerator coreHalfGapNumerator
  dsimp only
  simp only [eval_add,eval_sub,eval_mul,eval_pow,eval_C,eval_ofNat,eval_one]
  have hm₁ := congrArg Prod.fst hm
  have hm₂ := congrArg Prod.snd hm
  have hp₁ := congrArg Prod.fst hp
  have hp₂ := congrArg Prod.snd hp
  dsimp only at hm₁ hm₂ hp₁ hp₂
  rw [hm₁,hm₂,hp₁,hp₂]

theorem lateGapPolynomial_eval (x y p : ℝ) :
    eval x (lateGapPolynomial y p) =
      (48573594213171200000000000000000000000000:ℝ)*gapLateExpr ![x,y,p] := by
  change eval x (lateGapPolynomial y p) =
    (48573594213171200000000000000000000000000:ℝ) *
      coreHalfGapNumerator (x/10) (29/200+(171/200)*y)
        ((x/10)+p*((29/200+(171/200)*y)-(x/10)))
  have hs : ((1:ℝ)/10)*x = x/10 := by ring
  simp only [lateGapPolynomial,eval_mul,eval_C,eval_X,eval_sub,eval_add,eval_ofNat,eval_one,
    lateHalfGapPolynomialNumerator_eval,hs]

theorem lateGapCoefficientPolynomial_eval (x y p : ℝ) :
    eval x (lateGapCoefficientPolynomial y p) =
      ∑ u ∈ Finset.range 11, x^u * gapLateYRow u y p := by
  unfold lateGapCoefficientPolynomial
  simp only [eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
  apply Finset.sum_congr rfl
  intro u _
  exact mul_comm _ _

theorem lateGapPolynomial_degree (y p : ℝ) : (lateGapPolynomial y p).natDegree ≤ 10 := by
  unfold lateGapPolynomial halfGapPolynomialNumerator halfGapPolynomialZ
  dsimp only
  compute_degree!

theorem lateGapCoefficientPolynomial_degree (y p : ℝ) :
    (lateGapCoefficientPolynomial y p).natDegree ≤ 10 := by
  unfold lateGapCoefficientPolynomial
  apply natDegree_sum_le_of_forall_le
  intro i hi
  exact (natDegree_C_mul_le _ _).trans <| by
    rw [natDegree_X_pow]
    exact Nat.le_of_lt_succ (Finset.mem_range.mp hi)

theorem lateGapPolynomial_eq_of_values (y p : ℝ)
    (hv : ∀ c : Fin 11, eval (c.val : ℝ) (lateGapPolynomial y p) =
      eval (c.val : ℝ) (lateGapCoefficientPolynomial y p)) :
    lateGapPolynomial y p = lateGapCoefficientPolynomial y p := by
  apply eq_of_natDegree_lt_card_of_eval_eq _ _ (f := fun c : Fin 11 => (c.val : ℝ))
  · intro i j h
    apply Fin.ext
    change (i.val : ℝ) = (j.val : ℝ) at h
    exact_mod_cast h
  · exact hv
  · rw [Fintype.card_fin]
    exact Nat.lt_succ_of_le (max_le (lateGapPolynomial_degree y p)
      (lateGapCoefficientPolynomial_degree y p))

#print axioms lateGapPolynomial_eq_of_values
end QuantumFormalizations.HammingBound
