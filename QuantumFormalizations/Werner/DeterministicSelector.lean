module

public import QuantumFormalizations.Werner.FiniteResponseWeights

/-! A finite response that concentrates on an outcome almost everywhere
admits a measurable deterministic selector. -/

@[expose] public section

noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators
namespace WernerLHS

theorem measurable_deterministic_selector {X L : Type*} [MeasurableSpace X] [Fintype L] [DecidableEq L]
    [MeasurableSpace L] [MeasurableSingletonClass L] [Nonempty L]
    (μ : Measure X) (p : X → L → ℝ) (hm : ∀ a, Measurable (fun x => p x a))
    (hp : ∀ x a, 0≤p x a) (hps : ∀ x, (∑ a,p x a)=1)
    (hdet : ∀ᵐ x ∂μ, ∃ a, p x a=1) :
    ∃ f : X → L, Measurable f ∧
      ∀ᵐ x ∂μ, ∀ a, (if f x=a then (1:ℝ) else 0)=p x a := by
  classical
  let d : L := Classical.choice inferInstance
  let f (x : X) : L := if hx : ∃ a, p x a=1 then Classical.choose hx else d
  have hone (a : L) : MeasurableSet {x | p x a=1} := (hm a) (measurableSet_singleton 1)
  have hgood : MeasurableSet {x | ∃ a, p x a=1} := by
    rw [show {x | ∃ a, p x a=1} = ⋃ a, {x | p x a=1} by ext; simp]
    exact MeasurableSet.iUnion hone
  have hpre (a : L) : MeasurableSet (f ⁻¹' {a}) := by
    have hsub : f ⁻¹' {a} = {x | p x a=1} ∪ {x | ¬(∃ b, p x b=1) ∧ d=a} := by
      ext x
      by_cases hx : ∃ b, p x b=1
      · simp only [mem_preimage,mem_singleton_iff,f,dif_pos hx,mem_union,mem_setOf_eq,
          hx,not_true_eq_false,false_and,or_false]
        constructor
        · intro h
          rw [← h]
          exact Classical.choose_spec hx
        · intro h
          exact unique_if_probabilityOne (p x) (hp x) (hps x) (Classical.choose_spec hx) h
      · have hr : p x a≠1 := fun h => hx ⟨a,h⟩
        simp only [mem_preimage,mem_singleton_iff,f,dif_neg hx,mem_union,mem_setOf_eq,
          hr,hx,not_false_eq_true,true_and,false_or]
        simp
    rw [hsub]
    exact (hone a).union (by
      by_cases h : d=a
      · simp only [h,and_true]
        exact hgood.compl
      · simp [h])
  have hfm : Measurable f := by
    intro S _
    have he : f ⁻¹' S = ⋃ a : S, f ⁻¹' {a.val} := by ext x; simp
    rw [he]
    exact MeasurableSet.iUnion fun a => hpre a.val
  refine ⟨f,hfm,?_⟩
  filter_upwards [hdet] with x hx
  have hP : p x (f x)=1 := by
    dsimp [f]
    rw [dif_pos hx]
    exact Classical.choose_spec hx
  intro a
  by_cases he : f x=a
  · simpa only [if_pos he, ← he, ite_true] using hP.symm
  · rw [if_neg he]
    exact (le_antisymm (le_of_not_gt fun h => by
      have hsum := Finset.sum_erase_add (Finset.univ : Finset L) (p x) (Finset.mem_univ (f x))
      rw [hP,hps x] at hsum
      have hz : p x a ≤ ∑ j ∈ Finset.univ.erase (f x), p x j :=
        Finset.single_le_sum (fun j _ => hp x j) (Finset.mem_erase.mpr ⟨Ne.symm he,Finset.mem_univ a⟩)
      linarith) (hp x a)).symm

#print axioms WernerLHS.measurable_deterministic_selector
end WernerLHS
