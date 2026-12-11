module

public import QuantumFormalizations.HammingBound.QutritMultiplierGridIdentity

@[expose] public section
namespace QuantumFormalizations.HammingBound
open scoped BigOperators
open Polynomial

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem multiplierPolynomialDegree_affine (x0 x1 u0 u1 w0 w1 l0 l1 : ℝ) :
    (multiplierPolynomialNumerator (C x0+C x1*X) (C u0+C u1*X) (C w0+C w1*X)
      (C l0+C l1*X)).natDegree ≤ 12 := by
  unfold multiplierPolynomialNumerator multiplierPolynomialEdge
  dsimp only
  compute_degree!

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

private theorem gridIdentity_line {f g : ℝ → ℝ} (n : ℕ)
    (hf : ∃ p : Polynomial ℝ, p.natDegree ≤ n ∧ ∀ z, eval z p = f z)
    (hg : ∃ q : Polynomial ℝ, q.natDegree ≤ n ∧ ∀ z, eval z q = g z)
    (h : ∀ i : Fin (n+1), f i.val = g i.val) : ∀ z, f z = g z := by
  obtain ⟨p,hp,hp'⟩ := hf
  obtain ⟨q,hq,hq'⟩ := hg
  have eq : p=q := by
    apply exactPolynomial_eq_of_eval_grid n p q hp hq
    intro i
    rw [hp',hq']
    exact h i
  intro z
  rw [←hp', ← hq', eq]

theorem coreMultiplierGrid_bivariate_identity {f g : ℝ → ℝ → ℝ} (m n : ℕ)
    (hfx : ∀ y, ∃ p : Polynomial ℝ, p.natDegree ≤ m ∧ ∀ x, eval x p = f x y)
    (hgx : ∀ y, ∃ p : Polynomial ℝ, p.natDegree ≤ m ∧ ∀ x, eval x p = g x y)
    (hfy : ∀ x, ∃ p : Polynomial ℝ, p.natDegree ≤ n ∧ ∀ y, eval y p = f x y)
    (hgy : ∀ x, ∃ p : Polynomial ℝ, p.natDegree ≤ n ∧ ∀ y, eval y p = g x y)
    (h : ∀ (i : Fin (m+1)) (j : Fin (n+1)), f i.val j.val = g i.val j.val) :
    ∀ x y, f x y = g x y := by
  intro x y
  apply gridIdentity_line n (hfy x) (hgy x) _ y
  intro j
  exact gridIdentity_line m (hfx j.val) (hgx j.val) (fun i => h i j) x

theorem affineMultiplierPoly_line (s x0 x1 u0 u1 w0 w1 l0 l1 : ℝ) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ 12 ∧ ∀ z : ℝ,
      eval z p = s * coreMultiplierNumerator (x0+x1*z) (u0+u1*z) (w0+w1*z) (l0+l1*z) := by
  refine ⟨C s * multiplierPolynomialNumerator (C x0+C x1*X) (C u0+C u1*X) (C w0+C w1*X)
      (C l0+C l1*X), (natDegree_C_mul_le _ _).trans (multiplierPolynomialDegree_affine _ _ _ _ _ _ _ _), ?_⟩
  intro z
  simp only [eval_mul,eval_C,multiplierPolynomialNumerator_eval,eval_add,eval_X]

theorem exactPolySum_line (n : ℕ) (A : ℕ → ℝ) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ n ∧ ∀ z : ℝ,
      eval z p = ∑ i ∈ Finset.range (n+1), A i*z^i :=
  ⟨polynomialFromCoefficients n A,polynomialFromCoefficients_degree n A,polynomialFromCoefficients_eval n A⟩

#print axioms coreMultiplierGrid_bivariate_identity
end QuantumFormalizations.HammingBound
