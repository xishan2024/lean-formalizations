module

public import QuantumFormalizations.Werner.GaussianMoment

@[expose] public section

noncomputable section


namespace WernerThreshold
open MeasureTheory Set
open scoped ENNReal BigOperators ComplexConjugate

theorem signedKick_pos {d : ℕ} (h : ℝ) (u : Fin d → ℂ) :
    signedKick h 1 u = kickPlus h u := by
  funext z
  simp [signedKick, kickPlus]

theorem signedKick_neg {d : ℕ} (h : ℝ) (u : Fin d → ℂ) :
    signedKick h (-1) u = kickMinus h u := by
  funext z
  simp [signedKick, kickMinus, sub_eq_add_neg]

/-- Integrating the signed pointwise identity against a probability law
with finite moments gives the exact covariance increment. -/
theorem signedUpdate_covariance {d : ℕ} (h : ℝ) (hh : 0 ≤ h)
    (u : Fin d → ℂ) (μ : Measure (Fin d → ℂ)) [IsProbabilityMeasure μ] (i j : Fin d)
    (hf : Integrable (covarianceEntry i j) μ)
    (hp : Integrable (covarianceEntry i j) (μ.map (kickPlus h u)))
    (hm : Integrable (covarianceEntry i j) (μ.map (kickMinus h u)))
    (ha : ∀ᵐ z ∂μ, amplitude u z ≠ 0) :
    (∫ z, covarianceEntry i j z ∂signedUpdate (kickPlus h u) (kickMinus h u) μ) =
      (∫ z, covarianceEntry i j z ∂μ) + (h : ℂ) * (u i * conj (u j)) := by
  let f := covarianceEntry i j
  let c : ℂ := (h : ℂ)*(u i * conj (u j))
  have hmp := (measurable_kickPlus h u).aemeasurable (μ := μ)
  have hmm := (measurable_kickMinus h u).aemeasurable (μ := μ)
  have hfm : Measurable f := measurable_covarianceEntry i j
  have hp' : Integrable (f ∘ kickPlus h u) μ := hp.comp_aemeasurable hmp
  have hm' : Integrable (f ∘ kickMinus h u) μ := hm.comp_aemeasurable hmm
  simp only [signedUpdate, LinearMap.smul_apply, LinearMap.add_apply,
    Measure.mapₗ_apply_of_measurable (measurable_kickPlus h u),
    Measure.mapₗ_apply_of_measurable (measurable_kickMinus h u), integral_smul_measure]
  rw [integral_add_measure hp hm, integral_map hmp hfm.aestronglyMeasurable,
    integral_map hmm hfm.aestronglyMeasurable]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  change (2 : ℝ)⁻¹ • ((∫ z, (f ∘ kickPlus h u) z ∂μ) +
    ∫ z, (f ∘ kickMinus h u) z ∂μ) = (∫ z, f z ∂μ) + c
  rw [← integral_add hp' hm', ← integral_smul]
  have hpt : (fun z => (2:ℝ)⁻¹ • ((f ∘ kickPlus h u) z + (f ∘ kickMinus h u) z)) =ᵐ[μ]
      (fun z => f z + c) := by
    filter_upwards [ha] with z hz
    have hpoint := kick_pair_second_moment h hh u z hz i j
    change (2:ℝ)⁻¹ • (f (kickPlus h u z) + f (kickMinus h u z)) = _
    calc
      _ = (f (kickPlus h u z) + f (kickMinus h u z)) / 2 := by
        rw [Complex.real_smul]
        push_cast
        ring
      _ = _ := hpoint
  rw [integral_congr_ae hpt, integral_add hf (integrable_const c), integral_const]
  simp [f]

/-- The integrated tight-frame signed update adds h I/d to the covariance. -/
theorem gaussianFrame_covariance_drift {n : ℕ} {L : Type*} [Fintype L]
    (h : ℝ) (hh : 0 ≤ h) (w : L → ℝ≥0∞) (hw : ∑ a, w a = 1)
    (hfinite : ∀ a, w a ≠ ∞) (u : L → (Fin (n+1) → ℂ))
    (μ : Measure (Fin (n+1) → ℂ)) [IsProbabilityMeasure μ] (i j : Fin (n+1))
    (hf : Integrable (covarianceEntry i j) μ)
    (hp : ∀ a, Integrable (covarianceEntry i j) (μ.map (kickPlus h (u a))))
    (hm : ∀ a, Integrable (covarianceEntry i j) (μ.map (kickMinus h (u a))))
    (ha : ∀ a, ∀ᵐ z ∂μ, amplitude (u a) z ≠ 0)
    (htight : ∑ a, (w a).toReal * (u a i * conj (u a j)) =
      (if i=j then (1 : ℂ) else 0) / ((n+1 : ℕ) : ℂ)) :
    (∫ z, covarianceEntry i j z ∂gaussianFrameUpdate h w u μ) =
      (∫ z, covarianceEntry i j z ∂μ) +
      (h : ℂ) * ((if i=j then (1 : ℂ) else 0) / ((n+1 : ℕ) : ℂ)) := by
  let f := covarianceEntry i j
  have hin (a : L) :
      Integrable f (w a • signedUpdate (kickPlus h (u a)) (kickMinus h (u a)) μ) := by
    apply Integrable.smul_measure _ (hfinite a)
    simp only [signedUpdate, LinearMap.smul_apply, LinearMap.add_apply,
      Measure.mapₗ_apply_of_measurable (measurable_kickPlus h (u a)),
      Measure.mapₗ_apply_of_measurable (measurable_kickMinus h (u a))]
    exact ((hp a).add_measure (hm a)).smul_measure (by simp)
  simp only [gaussianFrameUpdate, frameUpdate, LinearMap.sum_apply, LinearMap.smul_apply,
    signedKick_pos, signedKick_neg]
  rw [integral_finset_sum_measure (fun a _ => hin a)]
  have hpairs (a : L) := signedUpdate_covariance h hh (u a) μ i j hf (hp a) (hm a) (ha a)
  simp_rw [f, integral_smul_measure, hpairs]
  simp only [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul]
  have hw' := congrArg ENNReal.toReal hw
  rw [ENNReal.toReal_sum (fun a _ => hfinite a), ENNReal.toReal_one] at hw'
  rw [hw', one_smul]
  congr 1
  rw [← htight, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun a _ => by rw [Complex.real_smul]; ring)

end WernerThreshold
