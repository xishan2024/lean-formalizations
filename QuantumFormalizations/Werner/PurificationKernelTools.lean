module

public import Mathlib.MeasureTheory.Function.LocallyIntegrable

public import QuantumFormalizations.Werner.FiniteResponseWeights
public import QuantumFormalizations.Werner.JointMomentExtrema
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! Outcome test integrals and finite-kernel midpoint identities. -/

@[expose] public section

noncomputable section
open MeasureTheory Set ProbabilityTheory Filter
open scoped BigOperators ENNReal MeasureTheory
namespace WernerLHS

variable {X L : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [Fintype L] [TopologicalSpace L] [DiscreteTopology L] [CompactSpace L]
    [MeasurableSpace L] [MeasurableSingletonClass L] [BorelSpace (X × L)]

def outcomeRayTest (g : RayFn X) (a : L) : RayFn (X × L) :=
  BoundedContinuousFunction.mkOfCompact ⟨fun z => ({a}:Set L).indicator (fun _ => g z.1) z.2, by
    have he : (fun z : X × L => ({a}:Set L).indicator (fun _ => g z.1) z.2) =
        fun z => (({a}:Set L).indicator (fun _ => (1:ℝ)) z.2) * g z.1 := by
      funext z
      by_cases h : z.2=a <;> simp [h]
    rw [he]
    exact ((continuous_of_discreteTopology (f:=({a}:Set L).indicator (fun _ => (1:ℝ)))).comp
      (continuous_snd : Continuous (Prod.snd : X × L → L))).mul (g.continuous.comp continuous_fst)⟩

theorem outcomeRayTest_integral (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : Kernel X L) [IsMarkovKernel κ] (g : RayFn X) (a : L) :
    (∫ z, outcomeRayTest g a z ∂(μ ⊗ₘ κ)) =
    ∫ x, (κ x {a}).toReal * g x ∂μ := by
  have hi : Integrable (fun z => outcomeRayTest g a z) (μ ⊗ₘ κ) :=
    (outcomeRayTest g a).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [Measure.integral_compProd hi]
  apply integral_congr_ae
  filter_upwards [] with x
  change (∫ y, ({a}:Set L).indicator (fun _ => g x) y ∂κ x)=_
  rw [integral_indicator (measurableSet_singleton a),setIntegral_const]
  rfl

theorem compProd_moments_midpoint (μ : Measure X) [IsProbabilityMeasure μ]
    (κ κ₁ κ₂ : Kernel X L) [IsMarkovKernel κ] [IsMarkovKernel κ₁] [IsMarkovKernel κ₂]
    (he : κ₁ + κ₂ = κ+κ) (g : RayFn (X × L)) :
    (∫ z, g z ∂(μ ⊗ₘ κ)) =
      (1/2)*(∫ z, g z ∂(μ ⊗ₘ κ₁)) + (1/2)*(∫ z, g z ∂(μ ⊗ₘ κ₂)) := by
  have hi {k : Kernel X L} [IsMarkovKernel k] : Integrable (fun z => g z) (μ ⊗ₘ k) :=
    g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h : (μ ⊗ₘ κ₁)+(μ ⊗ₘ κ₂)=(μ ⊗ₘ κ)+(μ ⊗ₘ κ) := by
    rw [← Measure.compProd_add_right,he,Measure.compProd_add_right]
  have hh := congrArg (fun ν => ∫ z, g z ∂ν) h
  change (∫ z, g z ∂((μ ⊗ₘ κ₁)+(μ ⊗ₘ κ₂))) = ∫ z, g z ∂((μ ⊗ₘ κ)+(μ ⊗ₘ κ)) at hh
  rw [integral_add_measure (hi (k:=κ₁)) (hi (k:=κ₂)),
    integral_add_measure (hi (k:=κ)) (hi (k:=κ))] at hh
  linarith

theorem kernel_midpoint_from_probabilities (κ κ₁ κ₂ : Kernel X L)
    [IsMarkovKernel κ] [IsMarkovKernel κ₁] [IsMarkovKernel κ₂]
    (h : ∀ x a, (κ₁ x {a}).toReal + (κ₂ x {a}).toReal =
      (κ x {a}).toReal + (κ x {a}).toReal) : κ₁+κ₂=κ+κ := by
  ext x : 1
  apply Measure.ext_of_singleton
  intro a
  simpa only [Kernel.add_apply,Measure.add_apply,
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] using
    (ENNReal.toReal_eq_toReal_iff' (measure_ne_top (κ₁ x+κ₂ x) {a}) (measure_ne_top (κ x+κ x) {a})).mp (by
      simpa only [Measure.add_apply, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] using h x a)

#print axioms WernerLHS.outcomeRayTest_integral
end WernerLHS
