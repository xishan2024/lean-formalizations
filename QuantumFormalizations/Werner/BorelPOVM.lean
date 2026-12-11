module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Measure.MeasureSpace
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.Tactic

@[expose] public section

noncomputable section


namespace WernerThreshold
open MeasureTheory Set Function
open scoped ENNReal BigOperators ComplexConjugate ComplexOrder Matrix

/-- A finite-dimensional POVM on an arbitrary outcome measurable space.
Countable additivity is entrywise on measurable disjoint unions. -/
structure BorelPOVM (d : ℕ) (O : Type*) [MeasurableSpace O] where
  effect : Set O → Matrix (Fin d) (Fin d) ℂ
  effect_empty : effect ∅ = 0
  effect_univ : effect univ = 1
  positive : ∀ S, MeasurableSet S → (effect S).PosSemidef
  additive : ∀ (S : ℕ → Set O), (∀ k, MeasurableSet (S k)) →
    Pairwise (Disjoint on S) → ∀ i j : Fin d,
      HasSum (fun k => effect (S k) i j) (effect (⋃ k, S k) i j)

noncomputable def borelQuadratic {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (v : Fin d → ℂ) : ℝ :=
  (dotProduct (star v) (A *ᵥ v)).re

theorem borelQuadratic_nonneg {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosSemidef) (v : Fin d → ℂ) : 0 ≤ borelQuadratic A v :=
  hA.re_dotProduct_nonneg v

theorem borelQuadratic_additive {d : ℕ} {O : Type*} [MeasurableSpace O]
    (M : BorelPOVM d O) (v : Fin d → ℂ) (S : ℕ → Set O)
    (hS : ∀ k, MeasurableSet (S k)) (hd : Pairwise (Disjoint on S)) :
    HasSum (fun k => borelQuadratic (M.effect (S k)) v)
      (borelQuadratic (M.effect (⋃ k, S k)) v) := by
  have h (i : Fin d) :
      HasSum (fun k => ∑ j, M.effect (S k) i j * v j)
        (∑ j, M.effect (⋃ k, S k) i j * v j) :=
    hasSum_sum (fun j _ => (M.additive S hS hd i j).mul_right (v j))
  have H : HasSum (fun k => ∑ i, conj (v i) * ∑ j, M.effect (S k) i j * v j)
      (∑ i, conj (v i) * ∑ j, M.effect (⋃ k, S k) i j * v j) :=
    hasSum_sum (fun i _ => (h i).mul_left (conj (v i)))
  exact Complex.hasSum_re H

noncomputable def borelPOVM_quadraticMeasure {d : ℕ} {O : Type*} [MeasurableSpace O]
    (M : BorelPOVM d O) (v : Fin d → ℂ) : Measure O :=
  Measure.ofMeasurable (fun S _ => ENNReal.ofReal (borelQuadratic (M.effect S) v))
    (by rw [M.effect_empty]; simp [borelQuadratic])
    (by
      intro S hS hd
      have H := borelQuadratic_additive M v S hS hd
      rw [← H.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
        (fun k => borelQuadratic_nonneg (M.positive _ (hS k)) _) H.summable])

theorem borelPOVM_quadraticMeasure_apply {d : ℕ} {O : Type*} [MeasurableSpace O]
    (M : BorelPOVM d O) (v : Fin d → ℂ) (S : Set O) (hS : MeasurableSet S) :
    borelPOVM_quadraticMeasure M v S = ENNReal.ofReal (borelQuadratic (M.effect S) v) :=
  Measure.ofMeasurable_apply S hS

instance borelPOVM_quadraticMeasure_finite {d : ℕ} {O : Type*} [MeasurableSpace O]
    (M : BorelPOVM d O) (v : Fin d → ℂ) : IsFiniteMeasure (borelPOVM_quadraticMeasure M v) := by
  constructor
  rw [borelPOVM_quadraticMeasure_apply _ _ _ MeasurableSet.univ]
  exact ENNReal.ofReal_lt_top

theorem borelPOVM_union {d : ℕ} {O : Type*} [MeasurableSpace O] (M : BorelPOVM d O)
    {A B : Set O} (hA : MeasurableSet A) (hB : MeasurableSet B) (hd : Disjoint A B) :
    M.effect (A ∪ B) = M.effect A + M.effect B := by
  let S : ℕ → Set O := fun k => if k=0 then A else if k=1 then B else ∅
  have hS (k : ℕ) : MeasurableSet (S k) := by
    unfold S
    split_ifs
    · exact hA
    · exact hB
    · exact MeasurableSet.empty
  have hs₀ : S 0 = A := by simp [S]
  have hs₁ : S 1 = B := by simp [S]
  have hdS : Pairwise (Disjoint on S) := by
    intro k l hn
    simp only [Function.onFun, S]
    split_ifs <;> simp_all [disjoint_comm]
  have hu : (⋃ k, S k) = A ∪ B := by
    apply le_antisymm
    · apply iUnion_subset
      intro k
      unfold S
      split_ifs
      · exact subset_union_left
      · exact subset_union_right
      · exact empty_subset _
    · exact union_subset (hs₀ ▸ subset_iUnion S 0) (hs₁ ▸ subset_iUnion S 1)
  ext i j
  have H := (M.additive S hS hdS i j).tsum_eq
  rw [hu] at H
  rw [← H, tsum_eq_sum (s := Finset.range 2)]
  · simp [Finset.sum_range_succ, S]
  · intro k hk
    have h0 : k ≠ 0 := by intro h; subst k; simp at hk
    have h1 : k ≠ 1 := by intro h; subst k; simp at hk
    simp [S,h0,h1,M.effect_empty]

theorem borelPOVM_finite_sum {d : ℕ} {O J : Type*} [MeasurableSpace O]
    (M : BorelPOVM d O) (s : Finset J) (S : J → Set O)
    (hS : ∀ j ∈ s, MeasurableSet (S j)) (hdS : (s : Set J).PairwiseDisjoint S) :
    (∑ j ∈ s, M.effect (S j)) = M.effect (⋃ j ∈ s, S j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [M.effect_empty]
  | insert a s ha ih =>
    have hs : ∀ j ∈ s, MeasurableSet (S j) := fun j hj => hS j (Finset.mem_insert_of_mem hj)
    have hd : (s : Set J).PairwiseDisjoint S := by
      intro j hj k hk hne
      exact hdS (Finset.mem_insert_of_mem hj) (Finset.mem_insert_of_mem hk) hne
    rw [Finset.sum_insert ha, ih hs hd, Finset.set_biUnion_insert]
    symm
    apply borelPOVM_union M (hS a (Finset.mem_insert_self a s))
    · exact Finset.measurableSet_biUnion _ hs
    · rw [Set.disjoint_iUnion_right]
      intro b
      rw [Set.disjoint_iUnion_right]
      intro hb
      exact hdS (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hb)
        (fun H => ha (H.symm ▸ hb))

theorem borelPOVM_finite_partition_sum {d : ℕ} {O J : Type*} [MeasurableSpace O]
    [Fintype J] (M : BorelPOVM d O) (S : J → Set O) (hS : ∀ j, MeasurableSet (S j))
    (hd : Pairwise (Disjoint on S)) (hu : (⋃ j, S j) = univ) :
    (∑ j, M.effect (S j)) = 1 := by
  rw [borelPOVM_finite_sum M Finset.univ S (fun j _ => hS j) (fun _ _ _ _ hne => hd hne)]
  simp [hu, M.effect_univ]

end WernerThreshold
