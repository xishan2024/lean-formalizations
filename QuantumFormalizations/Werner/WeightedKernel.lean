module

public import QuantumFormalizations.Werner.CompactWeightedOutcome

/-! Equality of outcome-measure weights and integral response moments. -/

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped MeasureTheory ENNReal
namespace WernerLHS

variable {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y]

theorem weightedOutcome_compProd_event (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : Kernel X Y) [IsMarkovKernel κ] (w : RayFn X) (hw : ∀ x, 0≤w x)
    (S : Set Y) (hS : MeasurableSet S) :
    (weightedOutcome (μ ⊗ₘ κ) w S).toReal =
      ∫ x, (κ x S).toReal * w x ∂μ := by
  rw [weightedOutcome, Measure.map_apply measurable_snd hS,
    withDensity_apply _ (measurable_snd hS)]
  have hm : Measurable (fun z : X × Y => ENNReal.ofReal (w z.1)) :=
    (w.continuous.measurable.comp measurable_fst).ennreal_ofReal
  have hM : Measurable (fun x => (κ x S).toReal * w x) :=
    (κ.measurable_coe hS).ennreal_toReal.mul w.continuous.measurable
  rw [← lintegral_indicator (measurable_snd hS), Measure.lintegral_compProd
    (hm.indicator (measurable_snd hS))]
  rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun x => mul_nonneg ENNReal.toReal_nonneg (hw x))
    hM.aestronglyMeasurable]
  congr 1
  apply lintegral_congr
  intro x
  have he : (fun y => (Prod.snd ⁻¹' S).indicator (fun z : X × Y => ENNReal.ofReal (w z.1)) (x,y)) =
    S.indicator (fun _ => ENNReal.ofReal (w x)) := by
    funext y
    by_cases hy : y∈S <;> simp [hy]
  rw [he, lintegral_indicator_const hS,
    ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (measure_ne_top _ _), mul_comm]

#print axioms WernerLHS.weightedOutcome_compProd_event
end WernerLHS
