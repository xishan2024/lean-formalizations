module

public import QuantumFormalizations.Werner.CompactRayMeasures
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import Mathlib.Probability.Kernel.Disintegration.Integral

/-! Compact-limit closure for a common hidden-state marginal. The observed
continuous tests can be finite label-matrix moments or all continuous
observable tests on a Borel outcome space represented in a compact interval. -/

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped MeasureTheory
namespace WernerLHS

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
  [CompactSpace X] [CompactSpace Y] [MeasurableSpace X] [MeasurableSpace Y]
  [BorelSpace X] [BorelSpace Y] [BorelSpace (X × Y)] [HasOuterApproxClosed X]

def firstRayTest (g : RayFn X) : RayFn (X × Y) :=
  g.compContinuous ⟨Prod.fst, continuous_fst⟩

theorem integral_firstRayTest (ρ : Measure (X × Y)) (g : RayFn X) :
    (∫ z, (firstRayTest (Y:=Y) g) z ∂ρ) = ∫ x, g x ∂ρ.fst := by
  symm
  exact integral_map measurable_fst.aemeasurable g.continuous.aestronglyMeasurable

/-- If compact joint laws with a fixed first marginal converge on the
requested family of continuous tests, a joint probability law with exactly
that marginal and the limiting moments exists. -/
theorem compact_joint_limit_with_marginal {I : Type*} (μ : Measure X) [IsProbabilityMeasure μ]
    (obs : I → RayFn (X × Y)) (target : I → ℝ)
    (ρ : ℕ → Measure (X × Y)) [∀ n, IsProbabilityMeasure (ρ n)]
    (hfst : ∀ n, (ρ n).fst = μ)
    (hlim : ∀ i, Tendsto (fun n => ∫ z, obs i z ∂ρ n) atTop (𝓝 (target i))) :
    ∃ ν : Measure (X × Y), IsProbabilityMeasure ν ∧ ν.fst=μ ∧
      ∀ i, (∫ z, obs i z ∂ν)=target i := by
  have hfix (n : ℕ) (g : RayFn X) :
      (∫ z, firstRayTest (Y:=Y) g z ∂ρ n) = ∫ x, g x ∂μ := by
    rw [integral_firstRayTest, hfst]
  obtain ⟨ν,hν,hνtest,hνobs⟩ :=
    compact_probability_limit_moments (firstRayTest (Y:=Y)) (fun g => ∫ x, g x ∂μ)
      obs target ρ hfix hlim
  letI := hν
  refine ⟨ν, hν, ?_, hνobs⟩
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro g
  rw [← integral_firstRayTest]
  exact hνtest g

/-- Disintegrate the limiting compact joint law into a Markov response
kernel without changing the prescribed hidden marginal. -/
theorem compact_response_limit {I : Type*} [StandardBorelSpace Y] [Nonempty Y]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (obs : I → RayFn (X × Y)) (target : I → ℝ)
    (ρ : ℕ → Measure (X × Y)) [∀ n, IsProbabilityMeasure (ρ n)]
    (hfst : ∀ n, (ρ n).fst = μ)
    (hlim : ∀ i, Tendsto (fun n => ∫ z, obs i z ∂ρ n) atTop (𝓝 (target i))) :
    ∃ κ : Kernel X Y, IsMarkovKernel κ ∧
      ∀ i, (∫ z, obs i z ∂(μ ⊗ₘ κ))=target i := by
  obtain ⟨ν,hν,hfstν,hobsν⟩ := compact_joint_limit_with_marginal μ obs target ρ hfst hlim
  letI := hν
  refine ⟨ν.condKernel, inferInstance, ?_⟩
  intro i
  rw [← hfstν, ν.disintegrate ν.condKernel]
  exact hobsν i

#print axioms WernerLHS.compact_joint_limit_with_marginal
#print axioms WernerLHS.compact_response_limit
end WernerLHS
