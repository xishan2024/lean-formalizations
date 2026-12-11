module

public import QuantumFormalizations.HammingBound.JacobiScalars
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-! The finite-chain bounds (S81), (S88), scaled by sqrt 2.
A sum of two-coordinate squares avoids importing spectral theory. -/
namespace QuantumFormalizations.HammingBound

open scoped BigOperators

private theorem chain_edge (a b c x y : ℝ) (ha : 0 < a)
    (h : b^2 ≤ a*c) : 2*b*x*y ≤ a*x^2+c*y^2 := by
  have h₁ := mul_le_mul_of_nonneg_right h (sq_nonneg y)
  have h₂ := sq_nonneg (a*x-b*y)
  apply le_of_mul_le_mul_left _ ha
  nlinarith only [h₁,h₂]

private theorem chain_sum (T : ℝ) (a c b x : ℕ → ℝ) (n : ℕ)
    (ha : ∀ j, 0 < a j) (hab : ∀ j, (b j)^2 ≤ a j*c (j+1))
    (hrow : ∀ j, a j+c j=T) :
    c 0*(x 0)^2 + ∑ j ∈ Finset.range n, 2*b j*x j*x (j+1) ≤
      T*(∑ j ∈ Finset.range (n+1), (x j)^2) := by
  have hrec (m : ℕ) :
      c 0*(x 0)^2 + ∑ j ∈ Finset.range m, 2*b j*x j*x (j+1) ≤
        T*(∑ j ∈ Finset.range m, (x j)^2) + c m*(x m)^2 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ,Finset.sum_range_succ]
      have he := chain_edge (a m) (b m) (c (m+1)) (x m) (x (m+1)) (ha m) (hab m)
      have hr := congrArg (fun y : ℝ => y*(x m)^2) (hrow m)
      try dsimp at hr
      nlinarith only [ih,he,hr]
  rw [Finset.sum_range_succ]
  have h := mul_le_mul_of_nonneg_right (show c n ≤ T by linarith [hrow n, ha n]) (sq_nonneg (x n))
  nlinarith only [hrec n,h]

noncomputable def evenEdgeScaled (j : ℕ) : ℝ := Real.sqrt (2*(2*(j:ℝ)+2)/(2*(j:ℝ)+1))
noncomputable def oddEdgeScaled (j : ℕ) : ℝ := Real.sqrt (2*(2*(j:ℝ)+3)/(2*(j:ℝ)+2))

theorem jacobi_even_chain (x : ℕ → ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range n, 2*evenEdgeScaled j*x j*x (j+1)) ≤
      3*(∑ j ∈ Finset.range (n+1), (x j)^2) := by
  let a (j : ℕ) : ℝ := (2*(j:ℝ)+3)/(2*(j:ℝ)+1)
  let c (j : ℕ) : ℝ := (4*(j:ℝ))/(2*(j:ℝ)+1)
  have ha (j : ℕ) : 0 < a j := by dsimp [a]; positivity
  have hrow (j : ℕ) : a j+c j=3 := by
    dsimp [a,c]
    field_simp; ring
  have hedge (j : ℕ) : (evenEdgeScaled j)^2 ≤ a j*c (j+1) := by
    unfold evenEdgeScaled
    rw [Real.sq_sqrt (by positivity)]
    apply le_of_eq
    dsimp [a,c]
    push_cast
    field_simp
    ring
  simpa [c] using chain_sum 3 a c evenEdgeScaled x n ha hedge hrow

theorem jacobi_odd_chain (x : ℕ → ℝ) (n : ℕ) :
    (x 0)^2 + (∑ j ∈ Finset.range n, 2*oddEdgeScaled j*x j*x (j+1)) ≤
      3*(∑ j ∈ Finset.range (n+1), (x j)^2) := by
  let a (j : ℕ) : ℝ := ((j:ℝ)+2)/((j:ℝ)+1)
  let c (j : ℕ) : ℝ := (2*(j:ℝ)+1)/((j:ℝ)+1)
  have ha (j : ℕ) : 0 < a j := by dsimp [a]; positivity
  have hrow (j : ℕ) : a j+c j=3 := by
    dsimp [a,c]
    field_simp; ring
  have hedge (j : ℕ) : (oddEdgeScaled j)^2 ≤ a j*c (j+1) := by
    unfold oddEdgeScaled
    rw [Real.sq_sqrt (by positivity)]
    apply le_of_eq
    dsimp [a,c]
    push_cast
    field_simp
    ring
  simpa [c] using chain_sum 3 a c oddEdgeScaled x n ha hedge hrow

#print axioms QuantumFormalizations.HammingBound.jacobi_even_chain
#print axioms QuantumFormalizations.HammingBound.jacobi_odd_chain
end QuantumFormalizations.HammingBound
