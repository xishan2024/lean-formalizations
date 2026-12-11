module

public import QuantumFormalizations.Werner.PortCompatibility

public import QuantumFormalizations.Werner.CompactWeightedOutcome
public import QuantumFormalizations.Werner.OutcomeBins
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-! If the effects of any finite interval binning have LHS realizations with
the same hidden marginal, the interval outcome measure has a single Markov
realization with exactly the required scalar state measures. -/

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped MeasureTheory ENNReal
namespace WernerLHS

variable {X Y Z : Type*} [TopologicalSpace X]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

def secondMap (f : Y → Z) (p : X × Y) : X × Z := (p.1, f p.2)

theorem secondMap_measurable {f : Y → Z} (hf : Measurable f) :
    Measurable (secondMap (X:=X) f) :=
  measurable_fst.prodMk (hf.comp measurable_snd)

theorem map_second_fst (ρ : Measure (X × Y)) {f : Y → Z} (hf : Measurable f) :
    (ρ.map (secondMap f)).fst = ρ.fst := by
  unfold Measure.fst
  rw [Measure.map_map measurable_fst (secondMap_measurable hf)]
  rfl

theorem weightedOutcome_map_second (ρ : Measure (X × Y)) (w : RayFn X)
    {f : Y → Z} (hf : Measurable f) :
    weightedOutcome (ρ.map (secondMap f)) w = (weightedOutcome ρ w).map f := by
  ext s hs
  rw [weightedOutcome, Measure.map_apply measurable_snd hs,
    withDensity_apply _ (measurable_snd hs)]
  have hmeas : Measurable (fun z : X × Z => ENNReal.ofReal (w z.1)) :=
    (w.continuous.measurable.comp measurable_fst).ennreal_ofReal
  rw [setLIntegral_map (measurable_snd hs) hmeas (secondMap_measurable hf)]
  rw [Measure.map_apply hf hs, weightedOutcome, Measure.map_apply measurable_snd (hf hs),
    withDensity_apply _ (measurable_snd (hf hs))]
  rfl

variable [T2Space X] [CompactSpace X] [HasOuterApproxClosed X]
  [BorelSpace (X × OutcomeInterval)] [StandardBorelSpace OutcomeInterval]

/-- Passage from the finite bins to arbitrary measurable interval outcomes.
Tests are the scalar quadratic forms of the matrix-valued assemblage in the
Werner application. No topology is imposed on the finite bin labels. -/
theorem interval_response_from_all_bins {P : Type*}
    (μ : Measure X) [IsProbabilityMeasure μ]
    (w : P → RayFn X) (hw : ∀ i x, 0 ≤ w i x)
    (σ : P → Measure OutcomeInterval) [∀ i, IsFiniteMeasure (σ i)]
    (hbins : ∀ n : ℕ, ∃ η : Measure (X × Fin (n+1)),
      IsProbabilityMeasure η ∧ η.fst=μ ∧
      ∀ i, weightedOutcome η (w i) = (σ i).map (outcomeBin n)) :
    ∃ κ : Kernel X OutcomeInterval, IsMarkovKernel κ ∧
      ∀ i, weightedOutcome (μ ⊗ₘ κ) (w i) = σ i := by
  classical
  choose η hprob hfst hweight using hbins
  let ρ (n : ℕ) := (η n).map (secondMap (X:=X) (binRepresentative n))
  have hr (n : ℕ) : Measurable (binRepresentative n) := measurable_of_countable _
  letI hρprob : ∀ n, IsProbabilityMeasure (ρ n) := fun n => by
    letI := hprob n
    exact isProbabilityMeasure_map (secondMap_measurable (hr n)).aemeasurable
  letI : Nonempty OutcomeInterval := ⟨⟨0,by norm_num⟩⟩
  have hρfst (n : ℕ) : (ρ n).fst = μ := (map_second_fst _ (hr n)).trans (hfst n)
  have he (n : ℕ) (i : P) : weightedOutcome (ρ n) (w i) = (σ i).map (outcomeQuantized n) := by
    dsimp [ρ]
    rw [weightedOutcome_map_second _ _ (hr n), hweight,
      Measure.map_map (hr n) (outcomeBin_measurable n)]
    rfl
  refine compact_response_exact_outcomes μ w hw σ ρ hρfst ?_
  intro i g
  simp_rw [← weightedOutcome_integral _ _ (hw i), he]
  exact outcomeQuantized_continuous_moments (σ i) g

#print axioms WernerLHS.weightedOutcome_map_second
#print axioms WernerLHS.interval_response_from_all_bins
end WernerLHS
