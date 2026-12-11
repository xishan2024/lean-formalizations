module

public import QuantumFormalizations.Werner.CompactMoments
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-! Every pointwise limit of bounded continuous moments of probability
measures on a compact metric space is attained by a probability measure.
A prescribed family of equalities (e.g. the common ray marginal) is retained. -/

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Topology
open scoped CompactlySupportedContinuousMap
namespace WernerLHS

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

abbrev RayFn (X : Type*) [TopologicalSpace X] := BoundedContinuousFunction X ℝ

def rayPositive (X : Type*) [TopologicalSpace X] : Set (RayFn X) :=
  {f | ∀ x, 0 ≤ f x}

theorem rayFn_integrable (ν : Measure X) [IsFiniteMeasure ν] (f : RayFn X) :
    Integrable (fun x => f x) ν :=
  ⟨f.continuous.aestronglyMeasurable,
    HasFiniteIntegral.of_bounded (Filter.Eventually.of_forall f.norm_coe_le_norm)⟩

def rayIntegralLinear (ν : Measure X) [IsFiniteMeasure ν] :
    RayFn X →ₗ[ℝ] ℝ where
  toFun f := ∫ x, f x ∂ν
  map_add' f g := integral_add (rayFn_integrable ν f) (rayFn_integrable ν g)
  map_smul' r f := integral_smul r (fun x => f x)

theorem rayIntegral_bound (ν : Measure X) [IsProbabilityMeasure ν] (f : RayFn X) :
    ‖rayIntegralLinear ν f‖ ≤ 1*‖f‖ := by
  change ‖∫ x, f x ∂ν‖ ≤ 1*‖f‖
  simpa only [one_mul, mul_one, integral_const, probReal_univ, one_smul] using
    norm_integral_le_of_norm_le_const (μ:=ν) (Filter.Eventually.of_forall f.norm_coe_le_norm)

def rayIntegralDual (ν : Measure X) [IsProbabilityMeasure ν] : WeakDual ℝ (RayFn X) :=
  StrongDual.toWeakDual ((rayIntegralLinear ν).mkContinuous 1 (rayIntegral_bound ν))

theorem rayIntegralDual_apply (ν : Measure X) [IsProbabilityMeasure ν] (f : RayFn X) :
    rayIntegralDual ν f = ∫ x, f x ∂ν := rfl

private def compactSupportToBCF : CompactlySupportedContinuousMap X ℝ →ₗ[ℝ] RayFn X where
  toFun f := ContinuousMap.linearIsometryBoundedOfCompact X ℝ ℝ f.toContinuousMap
  map_add' f g := by ext x; rfl
  map_smul' r f := by ext x; rfl

private theorem compactSupportToBCF_apply (f : CompactlySupportedContinuousMap X ℝ) (x : X) :
    compactSupportToBCF f x = f x := rfl

private def representedLinear (l : WeakDual ℝ (RayFn X)) : CompactlySupportedContinuousMap X ℝ →ₗ[ℝ] ℝ :=
  (WeakDual.toStrongDual l).toLinearMap.comp compactSupportToBCF

private theorem representedLinear_positive {l : WeakDual ℝ (RayFn X)}
    (h : ∀ f ∈ rayPositive X, 0 ≤ l f) :
    ∀ g : CompactlySupportedContinuousMap X ℝ, 0 ≤ g → 0 ≤ representedLinear l g := by
  intro g hg
  apply h
  intro x
  change 0 ≤ g x
  exact hg x

/-- Represent a positive normalized functional as a probability measure and
recover all of its bounded continuous moments. -/
theorem probability_realizes_positive_functional {l : WeakDual ℝ (RayFn X)}
    (hpos : ∀ f ∈ rayPositive X, 0 ≤ l f)
    (hone : l (1 : RayFn X) = 1) :
    ∃ ν : Measure X, IsProbabilityMeasure ν ∧ ∀ f : RayFn X, (∫ x, f x ∂ν)=l f := by
  let Rp : CompactlySupportedContinuousMap X ℝ →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀ (representedLinear l) (representedLinear_positive hpos)
  let ν := RealRMK.rieszMeasure Rp
  have hr (f : RayFn X) : (∫ x, f x ∂ν)=l f := by
    let g : CompactlySupportedContinuousMap X ℝ := ⟨f.toContinuousMap, HasCompactSupport.of_compactSpace f⟩
    have hfg : compactSupportToBCF g = f := by ext x; rfl
    change (∫ x, g x ∂ν) = l f
    rw [RealRMK.integral_rieszMeasure]
    change l (compactSupportToBCF g) = l f
    rw [hfg]
  have hm := hr (1 : RayFn X)
  change (∫ _x : X, (1 : ℝ) ∂ν) = l 1 at hm
  rw [hone, integral_const, smul_eq_mul, mul_one] at hm
  refine ⟨ν, ⟨?_⟩, hr⟩
  change (ν Set.univ).toReal = 1 at hm
  have hfinite : ν Set.univ ≠ ⊤ := by
    intro h
    rw [h] at hm
    norm_num at hm
  exact (ENNReal.ofReal_toReal hfinite).symm.trans (by rw [hm, ENNReal.ofReal_one])

theorem compact_probability_limit_moments {I J : Type*} (tests : J → RayFn X)
    (marginal : J → ℝ) (obs : I → RayFn X) (target : I → ℝ)
    (μ : ℕ → Measure X) [∀ n, IsProbabilityMeasure (μ n)]
    (hfix : ∀ n j, (∫ x, tests j x ∂μ n) = marginal j)
    (hlim : ∀ i, Tendsto (fun n => ∫ x, obs i x ∂μ n) atTop (𝓝 (target i))) :
    ∃ ν : Measure X, IsProbabilityMeasure ν ∧
      (∀ j, (∫ x, tests j x ∂ν) = marginal j) ∧
      (∀ i, (∫ x, obs i x ∂ν) = target i) := by
  have hp (n : ℕ) : rayIntegralDual (μ n) ∈
      probabilityFunctionals (1 : RayFn X) (rayPositive X) tests marginal := by
    refine ⟨?_, ⟨⟨?_, ?_⟩, ?_⟩⟩
    · change (rayIntegralLinear (μ n)).mkContinuous 1 (rayIntegral_bound (μ n)) ∈ Metric.closedBall 0 1
      exact mem_closedBall_zero_iff.mpr (LinearMap.mkContinuous_norm_le
        (rayIntegralLinear (μ n)) (by norm_num) (rayIntegral_bound (μ n)))
    · change (∫ _x : X, (1 : ℝ) ∂μ n) = 1
      simp
    · rw [mem_iInter]
      intro f
      change 0 ≤ ∫ x, f.1 x ∂μ n
      exact integral_nonneg_of_ae (Filter.Eventually.of_forall f.2)
    · rw [mem_iInter]
      exact hfix n
  obtain ⟨l,hl,ht⟩ := limit_moments_attained (1 : RayFn X) (rayPositive X) tests marginal
    obs (fun n => rayIntegralDual (μ n)) hp target hlim
  rcases hl with ⟨_, ⟨⟨hunit,hpositive⟩,hmarginal⟩⟩
  obtain ⟨ν,hν,hn⟩ := probability_realizes_positive_functional
    (fun f hf => (mem_iInter.mp hpositive ⟨f,hf⟩)) hunit
  refine ⟨ν,hν,fun j => (hn (tests j)).trans (mem_iInter.mp hmarginal j),
    fun i => (hn (obs i)).trans (ht i)⟩

#print axioms WernerLHS.probability_realizes_positive_functional
#print axioms WernerLHS.compact_probability_limit_moments
end WernerLHS
