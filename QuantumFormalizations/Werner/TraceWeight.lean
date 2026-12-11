module

public import Mathlib.Tactic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Abstract measure-change lemma for equations (9)–(10) of Zhang–Chen.
    In the application r(z)=||z||² and M(z)=zz†. -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal
namespace WernerLHS

variable {Ω E : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def traceWeighted (γ : Measure Ω) (r : Ω → ℝ) (d : ℝ) : Measure Ω :=
  γ.withDensity (fun x => ENNReal.ofReal (r x/d))

theorem traceWeighted_probability (γ : Measure Ω) (r : Ω → ℝ)
    (d : ℝ) (hd : 0<d) (hr : ∀ x, 0≤r x) (hi : Integrable r γ)
    (hmean : (∫ x, r x ∂γ) = d) : IsProbabilityMeasure (traceWeighted γ r d) := by
  refine ⟨?_⟩
  unfold traceWeighted
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hdiv : Integrable (fun x => r x/d) γ := hi.div_const d
  rw [← ofReal_integral_eq_lintegral_ofReal hdiv
      (Filter.Eventually.of_forall fun x => div_nonneg (hr x) hd.le),
    integral_div, hmean, div_self hd.ne', ENNReal.ofReal_one]

/-- With a trace-weighted hidden ensemble the scalar density cancels the
    reciprocal trace in each normalized state, including at trace zero. -/
theorem weighted_normalization_cancels (γ : Measure Ω) (r p : Ω → ℝ)
    (M : Ω → E) (d : ℝ) (hd : 0<d)
    (hr : ∀ x, 0≤r x) (hrm : Measurable r)
    (hzero : ∀ x, r x=0 → M x=0) :
    (∫ x, p x • ((r x)⁻¹ • M x) ∂traceWeighted γ r d) =
      d⁻¹ • (∫ x, p x • M x ∂γ) := by
  have hmeas : Measurable (fun x => ENNReal.ofReal (r x/d)) :=
    (hrm.div_const d).ennreal_ofReal
  unfold traceWeighted
  rw [integral_withDensity_eq_integral_toReal_smul hmeas
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)), ← integral_smul]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [ENNReal.toReal_ofReal (div_nonneg (hr x) hd.le)]
  by_cases h : r x=0
  · simp [h, hzero x h]
  · simp only [smul_smul]
    congr 1
    field_simp [h, hd.ne'] <;> ring

#print axioms WernerLHS.traceWeighted_probability
#print axioms WernerLHS.weighted_normalization_cancels

end WernerLHS
