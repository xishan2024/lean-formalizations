module

public import QuantumFormalizations.HammingBound.QutritMultiplierGridCompactInterpolation

@[expose] public section
namespace QuantumFormalizations.HammingBound
open scoped BigOperators
open Polynomial

noncomputable def compactEarlyGridChart (s k l x y : ℝ) : ℝ :=
  let q := y/2
  let a := q*x
  let b := 2-x
  let w := x*(q+k*(1-q))
  let lam := 72/17+l*(373/84+a-72/17)
  s*coreMultiplierNumerator a b w lam

theorem compactEarlyGridChart_column (s k l y : ℝ) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ 12 ∧ ∀ x, eval x p = compactEarlyGridChart s k l x y := by
  let q : ℝ := y/2
  let lam : ℝ := 72/17+l*(373/84-72/17)
  obtain ⟨p,hp,he⟩ := affineMultiplierPoly_line s 0 q 2 (-1) 0 (q+k*(1-q)) lam (l*q)
  refine ⟨p,hp,fun x => ?_⟩
  rw [he]
  unfold compactEarlyGridChart
  dsimp only
  have h1 : 0+q*x = y/2*x := by simp [q]
  have h2 : 2+(-1)*x = 2-x := by ring
  have h3 : 0+(q+k*(1-q))*x = x*(y/2+k*(1-y/2)) := by unfold q; ring
  have h4 : lam+l*q*x = 72/17+l*(373/84+y/2*x-72/17) := by unfold lam q; ring
  rw [h1,h2,h3,h4]

theorem compactEarlyGridChart_row (s k l x : ℝ) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ 12 ∧ ∀ y, eval y p = compactEarlyGridChart s k l x y := by
  let lam : ℝ := 72/17+l*(373/84-72/17)
  obtain ⟨p,hp,he⟩ := affineMultiplierPoly_line s 0 (x/2) (2-x) 0 (k*x) ((1-k)*x/2) lam (l*x/2)
  refine ⟨p,hp,fun y => ?_⟩
  rw [he]
  unfold compactEarlyGridChart
  dsimp only
  have h1 : 0+x/2*y=y/2*x := by ring
  have h2 : 2-x+0*y=2-x := by simp
  have h3 : k*x+(1-k)*x/2*y=x*(y/2+k*(1-y/2)) := by ring
  have h4 : lam+l*x/2*y=72/17+l*(373/84+y/2*x-72/17) := by unfold lam; ring
  rw [h1,h2,h3,h4]

theorem compactEarlyGridIdentity (s k l : ℝ) (A : ℕ → ℕ → ℝ)
    (h : ∀ i j : Fin 13,
      compactEarlyGridChart s k l i.val j.val = (i.val:ℝ)^5 *
      (∑ a ∈ Finset.range 8, ∑ b ∈ Finset.range 12, A a b*(i.val:ℝ)^a*(j.val:ℝ)^b)) :
    ∀ x y, compactEarlyGridChart s k l x y =
      x^5*(∑ a ∈ Finset.range 8, ∑ b ∈ Finset.range 12, A a b*x^a*y^b) := by
  apply coreMultiplierGrid_bivariate_identity 12 12
  · exact compactEarlyGridChart_column s k l
  · intro y
    obtain ⟨p,hp,he⟩ := exactPolySum_line 7 (fun a => ∑ b ∈ Finset.range 12, A a b*y^b)
    refine ⟨X^5*p,?_,fun x => ?_⟩
    · exact (natDegree_mul_le.trans (by simpa only [natDegree_X_pow] using Nat.add_le_add_left hp 5))
    · rw [eval_mul,eval_pow,eval_X,he]
      congr 1
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro b hb
      ring
  · exact compactEarlyGridChart_row s k l
  · intro x
    obtain ⟨p,hp,he⟩ := exactPolySum_line 11 (fun b => ∑ a ∈ Finset.range 8, A a b*x^a)
    refine ⟨C (x^5)*p, (natDegree_C_mul_le _ _).trans (hp.trans (by decide)),fun y => ?_⟩
    rw [eval_mul,eval_C,he]
    congr 1
    simp only [Finset.sum_mul]
    exact Finset.sum_comm
  · exact h

#print axioms compactEarlyGridIdentity
end QuantumFormalizations.HammingBound
