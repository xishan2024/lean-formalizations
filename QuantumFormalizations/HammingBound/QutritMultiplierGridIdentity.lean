module

public import QuantumFormalizations.HammingBound.QutritMultiplierInterpolate
public import Mathlib.Algebra.Polynomial.BigOperators

@[expose] public section
namespace QuantumFormalizations.HammingBound
open scoped BigOperators
open Polynomial

set_option maxHeartbeats 0
set_option maxRecDepth 16000

noncomputable def rectangularMultiplierPoly (F : ℕ → ℕ → ℝ) (w lam : ℝ) : ℝ :=
  ∑ i ∈ Finset.range 9, ∑ j ∈ Finset.range 7, F i j * w^i * lam^j

private noncomputable def polynomialFromCoefficients (n : ℕ) (a : ℕ → ℝ) :
    Polynomial ℝ := ∑ i ∈ Finset.range (n+1), C (a i) * X^i

private theorem polynomialFromCoefficients_degree (n : ℕ) (a : ℕ → ℝ) :
    (polynomialFromCoefficients n a).natDegree ≤ n := by
  unfold polynomialFromCoefficients
  apply natDegree_sum_le_of_forall_le
  intro i hi
  exact (natDegree_C_mul_le _ _).trans (by
    rw [natDegree_X_pow]
    exact Nat.le_of_lt_succ (Finset.mem_range.mp hi))

private theorem polynomialFromCoefficients_eval (n : ℕ) (a : ℕ → ℝ) (z : ℝ) :
    eval z (polynomialFromCoefficients n a) =
      ∑ i ∈ Finset.range (n+1), a i * z^i := by
  simp only [polynomialFromCoefficients,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]

private theorem rectW_eval (F : ℕ → ℕ → ℝ) (w lam : ℝ) :
    eval w (polynomialFromCoefficients 8 (fun i =>
      ∑ j ∈ Finset.range 7, F i j * lam^j)) = rectangularMultiplierPoly F w lam := by
  rw [polynomialFromCoefficients_eval]
  unfold rectangularMultiplierPoly
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem rectLam_eval (F : ℕ → ℕ → ℝ) (w lam : ℝ) :
    eval lam (polynomialFromCoefficients 6 (fun j =>
      ∑ i ∈ Finset.range 9, F i j * w^i)) = rectangularMultiplierPoly F w lam := by
  rw [polynomialFromCoefficients_eval]
  unfold rectangularMultiplierPoly
  simp only [Finset.sum_mul]
  exact Finset.sum_comm

private theorem evalLine (a b z : ℝ) : eval z (C a+C b*X) = a+b*z := by simp

private theorem exactPolynomial_eq_of_eval_grid (n : ℕ) (p q : Polynomial ℝ)
    (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n)
    (h : ∀ k : Fin (n+1), eval (k.val : ℝ) p = eval (k.val : ℝ) q) :
    p=q := by
  apply eq_of_natDegree_lt_card_of_eval_eq _ _ (f := fun k : Fin (n+1) => (k.val : ℝ))
  · intro i j e
    apply Fin.ext
    change (i.val : ℝ) = (j.val : ℝ) at e
    exact_mod_cast e
  · exact h
  · rw [Fintype.card_fin]
    exact Nat.lt_succ_of_le (max_le hp hq)

theorem coreMultiplier_identity_of_exact_grid
    (m x u w0 w1 lam0 lam1 : ℝ) (F : ℕ → ℕ → ℝ)
    (h : ∀ i : Fin 9, ∀ j : Fin 7,
      m * coreMultiplierNumerator x u (w0+w1*i.val) (lam0+lam1*j.val) =
        rectangularMultiplierPoly F i.val j.val) (w lam : ℝ) :
    m * coreMultiplierNumerator x u (w0+w1*w) (lam0+lam1*lam) =
      rectangularMultiplierPoly F w lam := by
  have hw (j : Fin 7) (v : ℝ) :
      m * coreMultiplierNumerator x u (w0+w1*v) (lam0+lam1*j.val) =
        rectangularMultiplierPoly F v j.val := by
    let p := C m * multiplierPolynomialNumerator (C x) (C u)
      (C w0+C w1*X) (C (lam0+lam1*j.val))
    let q := polynomialFromCoefficients 8 (fun i => ∑ k ∈ Finset.range 7, F i k * (j.val:ℝ)^k)
    have hp (a : ℝ) : eval a p =
      m*coreMultiplierNumerator x u (w0+w1*a) (lam0+lam1*j.val) := by
      simp only [p,eval_mul,eval_C,multiplierPolynomialNumerator_eval,evalLine]
    have hd : p.natDegree ≤ 8 :=
      (natDegree_C_mul_le _ _).trans (multiplierPolynomialDegree_w _ _ _ _ _)
    have he : p=q := by
      apply exactPolynomial_eq_of_eval_grid 8 _ _ hd (polynomialFromCoefficients_degree _ _)
      intro k
      rw [hp,rectW_eval]
      exact h k j
    calc
      _ = eval v p := (hp v).symm
      _ = eval v q := congrArg (eval v) he
      _ = _ := rectW_eval F v j.val
  let p := C m * multiplierPolynomialNumerator (C x) (C u) (C (w0+w1*w)) (C lam0+C lam1*X)
  let q := polynomialFromCoefficients 6 (fun j => ∑ i ∈ Finset.range 9, F i j * w^i)
  have hp (a : ℝ) : eval a p =
    m*coreMultiplierNumerator x u (w0+w1*w) (lam0+lam1*a) := by
    simp only [p,eval_mul,eval_C,multiplierPolynomialNumerator_eval,evalLine]
  have hd : p.natDegree ≤ 6 :=
    (natDegree_C_mul_le _ _).trans (multiplierPolynomialDegree_lam _ _ _ _ _)
  have he : p=q := by
    apply exactPolynomial_eq_of_eval_grid 6 _ _ hd (polynomialFromCoefficients_degree _ _)
    intro k
    rw [hp,rectLam_eval]
    exact hw k w
  calc
    _ = eval lam p := (hp lam).symm
    _ = eval lam q := congrArg (eval lam) he
    _ = _ := rectLam_eval F w lam

#print axioms coreMultiplier_identity_of_exact_grid
theorem coreMultiplier_lam_identity_of_exact_values
    (n : ℕ) (hn : n ≤ 6) (m x u w lam0 lam1 : ℝ) (F : ℕ → ℝ)
    (h : ∀ j : Fin 7, m * coreMultiplierNumerator x u w (lam0+lam1*j.val) =
      ∑ k ∈ Finset.range (n+1), F k * (j.val:ℝ)^k) (lam : ℝ) :
    m * coreMultiplierNumerator x u w (lam0+lam1*lam) =
      ∑ k ∈ Finset.range (n+1), F k * lam^k := by
  let p := C m * multiplierPolynomialNumerator (C x) (C u) (C w) (C lam0+C lam1*X)
  let q := polynomialFromCoefficients n F
  have hp (z : ℝ) : eval z p =
      m*coreMultiplierNumerator x u w (lam0+lam1*z) := by
    simp only [p,eval_mul,eval_C,multiplierPolynomialNumerator_eval,evalLine]
  have hd : p.natDegree ≤ 6 :=
    (natDegree_C_mul_le _ _).trans (multiplierPolynomialDegree_lam _ _ _ _ _)
  have he : p=q := by
    apply exactPolynomial_eq_of_eval_grid 6 _ _ hd
      ((polynomialFromCoefficients_degree n F).trans hn)
    intro k
    rw [hp,polynomialFromCoefficients_eval]
    exact h k
  calc
    _ = eval lam p := (hp lam).symm
    _ = eval lam q := congrArg (eval lam) he
    _ = _ := polynomialFromCoefficients_eval n F lam


end QuantumFormalizations.HammingBound
