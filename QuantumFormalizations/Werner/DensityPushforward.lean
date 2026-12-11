module

public import QuantumFormalizations.Werner.PortCompatibility

public import QuantumFormalizations.Werner.DensityFiniteSettings

/-! Replacing an arbitrary hidden-variable space by the space of its
density matrices does not change the assemblage. -/

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Matrix Set
open scoped MeasureTheory
namespace WernerThreshold

variable {Ω J Y : Type*} [MeasurableSpace Ω] [Fintype J] [DecidableEq J]
  [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y] [MeasurableSingletonClass Y]

theorem probability_pushforward_model (μ : Measure Ω) [IsProbabilityMeasure μ]
    (D : Ω → DensitySpace J) (hD : Measurable D)
    (κ : Kernel Ω Y) [IsMarkovKernel κ] :
    ∃ k : Kernel (DensitySpace J) Y, IsMarkovKernel k ∧
      ∀ a i j, (∫ x, (k x {a}).toReal • x.val i j ∂μ.map D) =
        ∫ x, (κ x {a}).toReal • (D x).val i j ∂μ := by
  let f : Ω × Y → DensitySpace J × Y := fun p => (D p.1,p.2)
  have hf : Measurable f := (hD.comp measurable_fst).prodMk measurable_snd
  let ν := (μ ⊗ₘ κ).map f
  letI : IsProbabilityMeasure ν := isProbabilityMeasure_map hf.aemeasurable
  have hν : ν.fst = μ.map D := by
    unfold ν Measure.fst
    rw [Measure.map_map measurable_fst hf]
    have he : Prod.fst ∘ f = D ∘ Prod.fst := rfl
    rw [he, ← Measure.map_map hD measurable_fst]
    exact congrArg (Measure.map D) (Measure.fst_compProd μ κ)
  let k := ν.condKernel
  refine ⟨k,inferInstance,fun a i j => ?_⟩
  let g (p : DensitySpace J × Y) := ({a}:Set Y).indicator (fun _ => p.1.val i j) p.2
  have hg : Measurable g := by
    have hn : Measurable (fun p : DensitySpace J × Y => p.1.val i j) :=
      (densityEntry_continuous i j).measurable.comp measurable_fst
    have h : g = (Prod.snd ⁻¹' ({a}:Set Y)).indicator (fun p => p.1.val i j) := by
      funext p
      by_cases hp : p.2=a <;> simp [g,hp]
    rw [h]
    exact hn.indicator (measurable_snd (measurableSet_singleton a))
  have hnorm (p : DensitySpace J × Y) : ‖g p‖≤1 := by
    by_cases hp : p.2=a
    · simp only [g, Set.indicator_of_mem (Set.mem_singleton_iff.mpr hp)]
      exact densitySet_entry_norm_bound _ p.1.property i j
    · simp [g,hp]
  have hgi : Integrable g ν :=
    ⟨hg.aestronglyMeasurable, HasFiniteIntegral.of_bounded (Filter.Eventually.of_forall hnorm)⟩
  have hDμ : IsProbabilityMeasure (μ.map D) := isProbabilityMeasure_map hD.aemeasurable
  letI := hDμ
  have hdis : μ.map D ⊗ₘ k = ν := by
    simpa only [hν,k] using ν.disintegrate ν.condKernel
  have he₁ : (∫ p, g p ∂(μ.map D ⊗ₘ k)) =
      ∫ x, (k x {a}).toReal • x.val i j ∂μ.map D := by
    rw [Measure.integral_compProd (hdis.symm ▸ hgi)]
    apply integral_congr_ae
    filter_upwards [] with x
    change (∫ y, ({a}:Set Y).indicator (fun _ => x.val i j) y ∂k x) = _
    rw [integral_indicator (measurableSet_singleton a), setIntegral_const]
    rfl
  have hfi : Integrable (g ∘ f) (μ ⊗ₘ κ) :=
    (integrable_map_measure hg.aestronglyMeasurable hf.aemeasurable).mp hgi
  change Integrable (fun p => g (f p)) (μ ⊗ₘ κ) at hfi
  have he₂ : (∫ p, g (f p) ∂(μ ⊗ₘ κ)) =
      ∫ x, (κ x {a}).toReal • (D x).val i j ∂μ := by
    rw [Measure.integral_compProd hfi]
    apply integral_congr_ae
    filter_upwards [] with x
    change (∫ y, ({a}:Set Y).indicator (fun _ => (D x).val i j) y ∂κ x) = _
    rw [integral_indicator (measurableSet_singleton a), setIntegral_const]
    rfl
  rw [← he₁, hdis, ← he₂]
  exact integral_map hf.aemeasurable hg.aestronglyMeasurable

#print axioms WernerThreshold.probability_pushforward_model
end WernerThreshold
