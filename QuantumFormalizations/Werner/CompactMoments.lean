module

public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Tactic

/-! Weak-star compactness of positive normalized functional moment sets.
This is a compact moment argument independent of Prokhorov's theorem. -/

@[expose] public section

noncomputable section
open Set Filter Topology

namespace WernerLHS

variable {E I J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Positive functionals in the weak-star unit ball, with mass one and fixed
linear constraints (e.g. a specified marginal). -/
def probabilityFunctionals (unit : E) (positive : Set E) (test : J → E) (target : J → ℝ) :
    Set (WeakDual ℝ E) :=
  (WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 1) ∩
  ({l | l unit = 1} ∩
    (⋂ f : positive, {l | 0 ≤ l f.1}) ∩
    (⋂ i : J, {l | l (test i) = target i}))

theorem isCompact_probabilityFunctionals (unit : E) (positive : Set E)
    (test : J → E) (target : J → ℝ) :
    IsCompact (probabilityFunctionals unit positive test target) := by
  have hball : IsCompact
      (WeakDual.toStrongDual ⁻¹'
        Metric.closedBall (0 : StrongDual ℝ E) (1 : ℝ)) :=
    WeakDual.isCompact_closedBall (𝕜 := ℝ) 0 1
  have hu : IsClosed {l : WeakDual ℝ E | l unit = 1} :=
    isClosed_eq (WeakDual.eval_continuous unit) continuous_const
  have hp : IsClosed (⋂ f : positive, {l : WeakDual ℝ E | 0 ≤ l f.1}) :=
    isClosed_iInter fun f => isClosed_le continuous_const (WeakDual.eval_continuous f.1)
  have ht : IsClosed (⋂ i : J, {l : WeakDual ℝ E | l (test i) = target i}) :=
    isClosed_iInter fun i => isClosed_eq (WeakDual.eval_continuous (test i)) continuous_const
  exact hball.inter_right ((hu.inter hp).inter ht)

/-- Preserving all fixed tests still gives a closed set of attainable moments.
The observed family may be infinite. -/
theorem isClosed_attainable_moments (unit : E) (positive : Set E)
    (test : J → E) (target : J → ℝ) (observed : I → E) :
    IsClosed ((fun l : WeakDual ℝ E => fun i => l (observed i)) ''
      probabilityFunctionals unit positive test target) := by
  have hc : Continuous (fun l : WeakDual ℝ E => fun i => l (observed i)) :=
    continuous_pi fun i => WeakDual.eval_continuous (observed i)
  exact ((isCompact_probabilityFunctionals unit positive test target).image hc).isClosed

/-- Attainment of a limit moment vector without selecting a particular
subsequence of the underlying models. -/
theorem limit_moments_attained (unit : E) (positive : Set E)
    (test : J → E) (target : J → ℝ) (observed : I → E)
    (approx : ℕ → WeakDual ℝ E)
    (happrox : ∀ n, approx n ∈ probabilityFunctionals unit positive test target)
    (value : I → ℝ)
    (hl : ∀ i, Tendsto (fun n => approx n (observed i)) atTop (𝓝 (value i))) :
    ∃ l ∈ probabilityFunctionals unit positive test target, ∀ i, l (observed i) = value i := by
  have ht : Tendsto (fun n => fun i => approx n (observed i)) atTop (𝓝 value) :=
    tendsto_pi_nhds.mpr hl
  have he := (isClosed_attainable_moments unit positive test target observed).mem_of_tendsto ht
    (Eventually.of_forall fun n => ⟨approx n, happrox n, rfl⟩)
  obtain ⟨l, hlm, hle⟩ := he
  exact ⟨l, hlm, congrFun hle⟩

#print axioms WernerLHS.isCompact_probabilityFunctionals
#print axioms WernerLHS.limit_moments_attained
end WernerLHS
