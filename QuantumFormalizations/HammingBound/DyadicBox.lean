module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace QuantumFormalizations.HammingBound

def InUnitCube {ι : Type*} (x : ι → ℝ) : Prop :=
  ∀ j, 0≤x j ∧ x j≤1

noncomputable def midBox {ι : Type*} [DecidableEq ι] (j : ι) (right : Bool) (x : ι → ℝ) : ι → ℝ :=
  Function.update x j ((x j+(if right then 1 else 0))/2)

theorem midBox_mem {ι : Type*} [DecidableEq ι] (j : ι) (right : Bool)
    (x : ι → ℝ) (hx : InUnitCube x) :
    InUnitCube (midBox j right x) := by
  intro i
  by_cases h : i=j
  · subst i
    have h := hx j
    cases right <;> simp only [midBox,Bool.false_eq_true,↓reduceIte,Function.update_self] <;>
      constructor <;> linarith
  · simp [midBox,Function.update_of_ne h,hx i]

/-- A midpoint split covers the parent exactly. This can be iterated on
any sequence of coordinate axes, without a numerical coverage assumption. -/
theorem unitCube_split_nonneg {ι : Type*} [DecidableEq ι] (j : ι)
    (f : (ι → ℝ) → ℝ)
    (left : ∀ x, InUnitCube x → 0≤f (midBox j false x))
    (right : ∀ x, InUnitCube x → 0≤f (midBox j true x)) :
    ∀ x, InUnitCube x → 0≤f x := by
  intro x hx
  have h := hx j
  by_cases hxj : x j≤1/2
  · let y := Function.update x j (2*x j)
    have hy : InUnitCube y := by
      intro i
      by_cases h : i=j
      · subst i
        change 0≤y j ∧ y j≤1
        rw [show y j=2*x j by simp [y]]
        constructor <;> linarith
      · simpa [y,Function.update_of_ne h] using hx i
    have he : midBox j false y=x := by
      funext i
      by_cases h : i=j
      · subst i
        simp [midBox,y]
        <;> ring
      · simp [midBox,y,Function.update_of_ne h]
    rw [←he]
    exact left y hy
  · let y := Function.update x j (2*x j-1)
    have hy : InUnitCube y := by
      intro i
      by_cases h : i=j
      · subst i
        change 0≤y j ∧ y j≤1
        rw [show y j=2*x j-1 by simp [y]]
        constructor <;> linarith
      · simpa [y,Function.update_of_ne h] using hx i
    have he : midBox j true y=x := by
      funext i
      by_cases h : i=j
      · subst i
        simp [midBox,y]
        <;> ring
      · simp [midBox,y,Function.update_of_ne h]
    rw [←he]
    exact right y hy

#print axioms QuantumFormalizations.HammingBound.unitCube_split_nonneg
end QuantumFormalizations.HammingBound
