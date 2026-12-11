module

public import QuantumFormalizations.HammingBound.QutritMultiplierGridCompactInterpolation

@[expose] public section
namespace QuantumFormalizations.HammingBound
open scoped BigOperators
open Polynomial

noncomputable def compactLateGridChart (s k l x y : ℝ) : ℝ :=
  let a := x/100
  let b := 29/200+171/200*y
  let w := a+k*(b-a)
  let lam := 72/17+l*(373/84+a-72/17)
  s*coreMultiplierNumerator a b w lam

theorem compactLateGridChart_column (s k l y : ℝ) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ 12 ∧ ∀ x, eval x p = compactLateGridChart s k l x y := by
  let b : ℝ := 29/200+171/200*y
  let lam : ℝ := 72/17+l*(373/84-72/17)
  obtain ⟨p,hp,he⟩ := affineMultiplierPoly_line s 0 (1/100) b 0 (k*b) ((1-k)/100) lam (l/100)
  refine ⟨p,hp,fun x => ?_⟩
  rw [he]
  unfold compactLateGridChart
  dsimp only
  have h1 : 0+(1/100)*x = x/100 := by ring
  have h2 : b+0*x = 29/200+171/200*y := by simp [b]
  have h3 : k*b+(1-k)/100*x=x/100+k*(29/200+171/200*y-x/100) := by unfold b; ring
  have h4 : lam+l/100*x=72/17+l*(373/84+x/100-72/17) := by unfold lam; ring
  rw [h1,h2,h3,h4]

theorem compactLateGridChart_row (s k l x : ℝ) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ 12 ∧ ∀ y, eval y p = compactLateGridChart s k l x y := by
  let a : ℝ := x/100
  let lam : ℝ := 72/17+l*(373/84+a-72/17)
  obtain ⟨p,hp,he⟩ := affineMultiplierPoly_line s a 0 (29/200) (171/200)
    (a+k*(29/200-a)) (k*(171/200)) lam 0
  refine ⟨p,hp,fun y => ?_⟩
  rw [he]
  unfold compactLateGridChart
  dsimp only
  have h3 : a+k*(29/200-a)+k*(171/200)*y = x/100+k*(29/200+171/200*y-x/100) := by unfold a; ring
  simp only [zero_mul,add_zero,h3,a,lam]

theorem compactLateGridIdentity (s k l : ℝ) (A : ℕ → ℕ → ℝ)
    (h : ∀ i j : Fin 13,
      compactLateGridChart s k l i.val j.val =
      ∑ a ∈ Finset.range 12, ∑ b ∈ Finset.range 13, A a b*(i.val:ℝ)^a*(j.val:ℝ)^b) :
    ∀ x y, compactLateGridChart s k l x y =
      ∑ a ∈ Finset.range 12, ∑ b ∈ Finset.range 13, A a b*x^a*y^b := by
  apply coreMultiplierGrid_bivariate_identity 12 12
  · exact compactLateGridChart_column s k l
  · intro y
    obtain ⟨p,hp,he⟩ := exactPolySum_line 11 (fun a => ∑ b ∈ Finset.range 13, A a b*y^b)
    refine ⟨p,hp.trans (by decide),fun x => ?_⟩
    rw [he]
    apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro b hb
    ring
  · exact compactLateGridChart_row s k l
  · intro x
    obtain ⟨p,hp,he⟩ := exactPolySum_line 12 (fun b => ∑ a ∈ Finset.range 12, A a b*x^a)
    refine ⟨p,hp,fun y => ?_⟩
    rw [he]
    simp only [Finset.sum_mul]
    exact Finset.sum_comm
  · exact h

#print axioms compactLateGridIdentity
end QuantumFormalizations.HammingBound
