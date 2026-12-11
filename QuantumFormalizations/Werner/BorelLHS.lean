module

public import QuantumFormalizations.Werner.PortCompatibility

public import QuantumFormalizations.Werner.IntervalLHS
public import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-! Extend the compact interval construction to arbitrary standard Borel
outcomes by a measurable embedding and a globally defined measurable retraction. -/

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Set Topology
open scoped MeasureTheory
namespace WernerLHS

def embedRealInterval (r : ℝ) : OutcomeInterval :=
  ⟨Real.arctan r / Real.pi + 1/2, by
    have hlow := Real.neg_pi_div_two_lt_arctan r
    have hhigh := Real.arctan_lt_pi_div_two r
    have hpi := Real.pi_pos
    constructor
    · have h := (lt_div_iff₀ hpi).2 (show (-1/2:ℝ)*Real.pi < Real.arctan r by linarith)
      linarith
    · have h := (div_lt_iff₀ hpi).2 (show Real.arctan r < (1/2:ℝ)*Real.pi by linarith)
      linarith⟩

theorem embedRealInterval_embedding : MeasurableEmbedding embedRealInterval := by
  apply Continuous.measurableEmbedding
  · exact ((Real.continuous_arctan.div_const Real.pi).add continuous_const).subtype_mk _
  · intro a b h
    apply Real.arctan_injective
    have he := congrArg Subtype.val h
    change Real.arctan a / Real.pi + 1/2 = Real.arctan b / Real.pi + 1/2 at he
    exact (div_left_inj' Real.pi_ne_zero).1 (add_right_cancel he)

theorem exists_interval_retract (Y : Type*) [MeasurableSpace Y]
    [StandardBorelSpace Y] [Nonempty Y] :
    ∃ f : Y → OutcomeInterval, MeasurableEmbedding f ∧
      ∃ g : OutcomeInterval → Y, Measurable g ∧ g ∘ f = id := by
  obtain ⟨e,he⟩ := MeasureTheory.exists_measurableEmbedding_real Y
  let hf := embedRealInterval_embedding.comp he
  exact ⟨_, hf, hf.exists_measurable_extend measurable_id (fun _ => inferInstance)⟩

variable {X Y : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] [HasOuterApproxClosed X]
  [BorelSpace (X × OutcomeInterval)]
  [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]

/-- Finite partition models from any standard Borel outcome space give an
exact Markov response for the full outcome measure, with the same prior. -/
theorem borel_response_from_all_partitions {P : Type*}
    (μ : Measure X) [IsProbabilityMeasure μ]
    (w : P → RayFn X) (hw : ∀ i x, 0 ≤ w i x)
    (σ : P → Measure Y) [∀ i, IsFiniteMeasure (σ i)]
    (hparts : ∀ (n : ℕ) (f : Y → Fin (n+1)), Measurable f → ∃ η : Measure (X × Fin (n+1)),
      IsProbabilityMeasure η ∧ η.fst=μ ∧
      ∀ i, weightedOutcome η (w i) = (σ i).map f) :
    ∃ κ : Kernel X Y, IsMarkovKernel κ ∧
      ∀ i, weightedOutcome (μ ⊗ₘ κ) (w i) = σ i := by
  obtain ⟨f,hf,g,hg,hgf⟩ := exists_interval_retract Y
  have hbins (n : ℕ) : ∃ η : Measure (X × Fin (n+1)),
      IsProbabilityMeasure η ∧ η.fst=μ ∧
      ∀ i, weightedOutcome η (w i) = ((σ i).map f).map (outcomeBin n) := by
    obtain ⟨η,hη,hfst,hηw⟩ := hparts n _ ((outcomeBin_measurable n).comp hf.measurable)
    refine ⟨η,hη,hfst,fun i => ?_⟩
    rw [Measure.map_map (outcomeBin_measurable n) hf.measurable]
    exact hηw i
  obtain ⟨κ,hκ,hκw⟩ := interval_response_from_all_bins μ w hw (fun i => (σ i).map f) hbins
  letI := hκ
  let ν := (μ ⊗ₘ κ).map (secondMap g)
  letI : IsProbabilityMeasure ν := isProbabilityMeasure_map (secondMap_measurable hg).aemeasurable
  have hν : ν.fst=μ := (map_second_fst _ hg).trans (Measure.fst_compProd μ κ)
  refine ⟨ν.condKernel,inferInstance,fun i => ?_⟩
  have hd : μ ⊗ₘ ν.condKernel = ν := by simpa only [hν] using ν.disintegrate ν.condKernel
  rw [hd]
  dsimp only [ν]
  rw [weightedOutcome_map_second _ _ hg, hκw, Measure.map_map hg hf.measurable, hgf, Measure.map_id]

#print axioms WernerLHS.borel_response_from_all_partitions
end WernerLHS
