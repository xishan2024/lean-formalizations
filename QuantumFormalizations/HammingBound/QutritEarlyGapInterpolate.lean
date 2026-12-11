module

public import QuantumFormalizations.HammingBound.QutritEarlyGapData
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Tactic.ComputeDegree

@[expose] public section
namespace QuantumFormalizations.HammingBound
open scoped BigOperators Matrix
open Polynomial

set_option maxHeartbeats 0
set_option maxRecDepth 16000

noncomputable def halfGapPolynomialZ (x u v : Polynomial ℝ) : Polynomial ℝ × Polynomial ℝ :=
  let A := v+x
  let M := 2-u-v+x
  let R := u-v+x
  let N := C (38/17) + C (1/2)*(u+v-x)
  (7*A*M*R,32*v*A*N+C (49/2)*M^2*R)

noncomputable def halfGapPolynomialNumerator (x u w : Polynomial ℝ) : Polynomial ℝ :=
  let a := C (76/17 : ℝ)
  let Z₁ := halfGapPolynomialZ x u (w-x)
  let Z₂ := halfGapPolynomialZ x u (w+x)
  let kd := C (151/17)+9*u+8*x
  let om := kd-2*(1-x)
  let dn := (C (576/17)-8*x)*om-9*(2-u-x)*kd
  let tn := dn^2
  let td := 9*om*(2*dn-9*om)
  let nc := 64*(a+2*u)*(a+u)
  let dc := (8*a+7*u)^2
  let nb := 8*a+9*u
  let db := 8*(a+u)
  let ln := nc*(nb*Z₁.2*Z₂.2+2*db*(Z₁.1*Z₂.2+Z₂.1*Z₁.2))
  let ld := dc*db*Z₁.2*Z₂.2
  tn*ld-ln*td

noncomputable def earlyGapPolynomial (y p : ℝ) : Polynomial ℝ :=
  let x : Polynomial ℝ := C (1/10)*X
  let u := 2-(2*x+C y*(1-2*x))
  let w := x+C p*(2-u-x)
  C (18529355702656250000000 : ℝ) * halfGapPolynomialNumerator x u w

noncomputable def earlyGapCoefficientPolynomial (y p : ℝ) : Polynomial ℝ :=
  ∑ u ∈ Finset.range 14, C (gapEarlyYRow u y p) * X^u

private theorem halfGapPolynomialZ_eval (x u v : Polynomial ℝ) (a : ℝ) :
    (eval a (halfGapPolynomialZ x u v).1,eval a (halfGapPolynomialZ x u v).2) =
      coreHalfGapZ (eval a x) (eval a u) (eval a v) := by
  unfold halfGapPolynomialZ coreHalfGapZ
  dsimp only
  simp only [eval_add,eval_sub,eval_mul,eval_pow,eval_C,eval_ofNat,eval_one]
  apply Prod.ext <;> dsimp only <;> ring

private theorem halfGapPolynomialNumerator_eval (x u w : Polynomial ℝ) (a : ℝ) :
    eval a (halfGapPolynomialNumerator x u w) =
      coreHalfGapNumerator (eval a x) (eval a u) (eval a w) := by
  have hm := halfGapPolynomialZ_eval x u (w-x) a
  have hp := halfGapPolynomialZ_eval x u (w+x) a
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

theorem earlyGapPolynomial_eval (x y p : ℝ) :
    eval x (earlyGapPolynomial y p) =
      (18529355702656250000000:ℝ)*gapEarlyExpr ![x,y,p] := by
  change eval x (earlyGapPolynomial y p) =
    (18529355702656250000000:ℝ) *
      coreHalfGapNumerator (x/10) (2-(2*(x/10)+y*(1-2*(x/10))))
        ((x/10)+p*(2-(2-(2*(x/10)+y*(1-2*(x/10))))-(x/10)))
  have hs : ((1:ℝ)/10)*x = x/10 := by ring
  simp only [earlyGapPolynomial,eval_mul,eval_C,eval_X,eval_sub,eval_add,eval_ofNat,eval_one,
    halfGapPolynomialNumerator_eval,hs]

theorem earlyGapCoefficientPolynomial_eval (x y p : ℝ) :
    eval x (earlyGapCoefficientPolynomial y p) =
      ∑ u ∈ Finset.range 14, x^u * gapEarlyYRow u y p := by
  unfold earlyGapCoefficientPolynomial
  simp only [eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
  apply Finset.sum_congr rfl
  intro u _
  exact mul_comm _ _

theorem earlyGapPolynomial_degree (y p : ℝ) : (earlyGapPolynomial y p).natDegree ≤ 13 := by
  unfold earlyGapPolynomial halfGapPolynomialNumerator halfGapPolynomialZ
  dsimp only
  compute_degree!

theorem earlyGapCoefficientPolynomial_degree (y p : ℝ) :
    (earlyGapCoefficientPolynomial y p).natDegree ≤ 13 := by
  unfold earlyGapCoefficientPolynomial
  apply natDegree_sum_le_of_forall_le
  intro i hi
  exact (natDegree_C_mul_le _ _).trans <| by
    rw [natDegree_X_pow]
    exact Nat.le_of_lt_succ (Finset.mem_range.mp hi)

theorem earlyGapPolynomial_eq_of_values (y p : ℝ)
    (hv : ∀ c : Fin 14, eval (c.val : ℝ) (earlyGapPolynomial y p) =
      eval (c.val : ℝ) (earlyGapCoefficientPolynomial y p)) :
    earlyGapPolynomial y p = earlyGapCoefficientPolynomial y p := by
  apply eq_of_natDegree_lt_card_of_eval_eq _ _ (f := fun c : Fin 14 => (c.val : ℝ))
  · intro i j h
    apply Fin.ext
    change (i.val : ℝ) = (j.val : ℝ) at h
    exact_mod_cast h
  · exact hv
  · rw [Fintype.card_fin]
    exact Nat.lt_succ_of_le (max_le (earlyGapPolynomial_degree y p)
      (earlyGapCoefficientPolynomial_degree y p))

#print axioms earlyGapPolynomial_eq_of_values
end QuantumFormalizations.HammingBound
