module

public import Mathlib.Probability.Kernel.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic

@[expose] public section

noncomputable section


namespace WernerThreshold
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable def mixMarkovKernel {X O : Type*} [MeasurableSpace X] [MeasurableSpace O]
    (κ : Kernel X O) (p : Measure O) (θ : ℝ) : Kernel X O where
  toFun x := ENNReal.ofReal (1-θ) • p + ENNReal.ofReal θ • κ x
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro S hS
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
    exact measurable_const.add (measurable_const.mul (Kernel.measurable_coe κ hS))

theorem mixMarkovKernel_markov {X O : Type*} [MeasurableSpace X] [MeasurableSpace O]
    (κ : Kernel X O) [IsMarkovKernel κ] (p : Measure O) [IsProbabilityMeasure p]
    (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    IsMarkovKernel (mixMarkovKernel κ p θ) := by
  constructor
  intro x
  constructor
  change (ENNReal.ofReal (1-θ) • p + ENNReal.ofReal θ • κ x) univ = 1
  rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, measure_univ, measure_univ]
  simp only [smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr hθ1) hθ0, sub_add_cancel, ENNReal.ofReal_one]

theorem mixMarkovKernel_event {X O : Type*} [MeasurableSpace X] [MeasurableSpace O]
    (κ : Kernel X O) [IsMarkovKernel κ] (p : Measure O) [IsProbabilityMeasure p]
    (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (x : X) (S : Set O) :
    ((mixMarkovKernel κ p θ) x S).toReal = (1-θ)*(p S).toReal + θ*(κ x S).toReal := by
  change ((ENNReal.ofReal (1-θ) • p + ENNReal.ofReal θ • κ x) S).toReal = _
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hθ0,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hθ1)]

theorem mixMarkovKernel_integral {X O E : Type*} [MeasurableSpace X] [MeasurableSpace O]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (κ : Kernel X O) [IsMarkovKernel κ] (p : Measure O) [IsProbabilityMeasure p]
    (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (μ : Measure X) (g : X → E) (hg : Integrable g μ) (S : Set O)
    (hκg : Integrable (fun x => (κ x S).toReal • g x) μ) :
    (∫ x, ((mixMarkovKernel κ p θ) x S).toReal • g x ∂μ) =
      ((1-θ)*(p S).toReal) • (∫ x, g x ∂μ) +
      θ • (∫ x, (κ x S).toReal • g x ∂μ) := by
  simp_rw [mixMarkovKernel_event κ p θ hθ0 hθ1, add_smul, mul_smul θ]
  have H0 : Integrable (fun x => ((1-θ)*(p S).toReal) • g x) μ := hg.smul _
  have H1 : Integrable (fun x => θ • ((κ x S).toReal • g x)) μ := hκg.smul _
  rw [integral_add H0 H1, integral_smul, integral_smul]

end WernerThreshold
