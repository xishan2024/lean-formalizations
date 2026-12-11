module

public import QuantumFormalizations.Werner.CompactLHS
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Upgrade the compact moment limit from continuous outcome tests to
equality on every measurable outcome event, for each positive scalar
observable of the hidden state. -/

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped MeasureTheory ENNReal
namespace WernerLHS

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
  [CompactSpace X] [CompactSpace Y] [MeasurableSpace X] [MeasurableSpace Y]
  [BorelSpace X] [BorelSpace Y] [BorelSpace (X × Y)]
  [HasOuterApproxClosed X] [HasOuterApproxClosed Y]

def secondRayTest (g : RayFn Y) : RayFn (X × Y) :=
  g.compContinuous ⟨Prod.snd, continuous_snd⟩

/-- Scalar outcome measure, obtained by weighting the joint law by one
nonnegative scalar observable of the hidden state before taking a marginal. -/
def weightedOutcome (ρ : Measure (X × Y)) (w : RayFn X) : Measure Y :=
  (ρ.withDensity (fun z => ENNReal.ofReal (w z.1))).map Prod.snd

private theorem ray_density_measurable (w : RayFn X) :
    Measurable (fun z : X × Y => ENNReal.ofReal (w z.1)) :=
  (w.continuous.measurable.comp measurable_fst).ennreal_ofReal

theorem weightedOutcome_finite (ρ : Measure (X × Y)) [IsFiniteMeasure ρ] (w : RayFn X) :
    IsFiniteMeasure (weightedOutcome ρ w) := by
  have hf : IsFiniteMeasure (ρ.withDensity (fun z => ENNReal.ofReal (w z.1))) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    calc
      _ ≤ ∫⁻ _z : X × Y, ENNReal.ofReal ‖w‖ ∂ρ :=
        lintegral_mono fun z => ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using w.norm_coe_le_norm z.1))
      _ < ∞ := by
        rw [lintegral_const]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  letI := hf
  unfold weightedOutcome
  infer_instance

theorem weightedOutcome_integral (ρ : Measure (X × Y)) (w : RayFn X)
    (hw : ∀ x, 0≤w x) (g : RayFn Y) :
    (∫ y, g y ∂weightedOutcome ρ w) =
      ∫ z, (firstRayTest (Y:=Y) w * secondRayTest (X:=X) g) z ∂ρ := by
  unfold weightedOutcome
  rw [integral_map measurable_snd.aemeasurable g.continuous.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (ray_density_measurable w)
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [] with z
  change (ENNReal.ofReal (w z.1)).toReal • g z.2 = w z.1 * g z.2
  rw [ENNReal.toReal_ofReal (hw _), smul_eq_mul]

/-- Compact LHS closure with exact scalar outcome measures for any family of
positive probes, rather than only integral identities for continuous tests. -/
theorem compact_response_exact_outcomes {P : Type*} [StandardBorelSpace Y] [Nonempty Y]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (w : P → RayFn X) (hw : ∀ i x, 0 ≤ w i x)
    (σ : P → Measure Y) [∀ i, IsFiniteMeasure (σ i)]
    (ρ : ℕ → Measure (X × Y)) [∀ n, IsProbabilityMeasure (ρ n)]
    (hfst : ∀ n, (ρ n).fst = μ)
    (hlim : ∀ i (g : RayFn Y),
      Tendsto (fun n => ∫ z, (firstRayTest (Y:=Y) (w i) * secondRayTest (X:=X) g) z ∂ρ n)
        atTop (𝓝 (∫ y, g y ∂σ i))) :
    ∃ κ : Kernel X Y, IsMarkovKernel κ ∧
      ∀ i, weightedOutcome (μ ⊗ₘ κ) (w i) = σ i := by
  let obs : (P × RayFn Y) → RayFn (X × Y) :=
    fun k => firstRayTest (Y:=Y) (w k.1) * secondRayTest (X:=X) k.2
  obtain ⟨κ,hκ,h⟩ := compact_response_limit μ obs
    (fun k => ∫ y, k.2 y ∂σ k.1) ρ hfst (fun k => hlim k.1 k.2)
  letI := hκ
  refine ⟨κ,hκ,?_⟩
  intro i
  letI := weightedOutcome_finite (μ ⊗ₘ κ) (w i)
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro g
  rw [weightedOutcome_integral _ _ (hw i)]
  exact h (i,g)

#print axioms WernerLHS.weightedOutcome_integral
#print axioms WernerLHS.compact_response_exact_outcomes
end WernerLHS
