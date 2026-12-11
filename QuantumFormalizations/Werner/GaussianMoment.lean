module

public import QuantumFormalizations.Werner.FrameUpdate
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

noncomputable section


namespace WernerThreshold
open MeasureTheory Set
open scoped ENNReal BigOperators ComplexConjugate

theorem standardGaussian_coordinate {d : ℕ} (i : Fin d) :
    (standardGaussian d).map (fun z => z i) = complexGaussian := by
  classical
  ext s hs
  rw [Measure.map_apply (measurable_pi_apply i) hs, standardGaussian]
  have heq :
      (fun z : Fin d → ℂ => z i) ⁻¹' s = univ.pi (fun j => if j=i then s else univ) := by
    ext z
    simp only [mem_preimage, mem_univ_pi]
    constructor
    · intro hz j
      by_cases hj : j=i
      · subst j
        simpa using hz
      · simp [hj]
    · intro hz
      simpa using hz i
  rw [heq, Measure.pi_pi]
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [hj, complexGaussian_total_mass]
  · simp

private theorem measurable_energy : Measurable Complex.normSq := by
  have h : Measurable (fun z : ℂ => ‖z‖^2) := by fun_prop
  simpa [Complex.sq_norm] using h

theorem standardGaussian_energy {d : ℕ} (i : Fin d) :
    (standardGaussian d).map (fun z => Complex.normSq (z i)) = radialLaw := by
  change (standardGaussian d).map (Complex.normSq ∘ (fun z => z i)) = _
  rw [← Measure.map_map measurable_energy (measurable_pi_apply i), standardGaussian_coordinate,
    complexGaussian_squared_coordinate]

theorem standardGaussian_integrable_energy {d : ℕ} (i : Fin d) :
    Integrable (fun z : Fin d → ℂ => Complex.normSq (z i)) (standardGaussian d) := by
  let f (z : Fin d → ℂ) := Complex.normSq (z i)
  have hf : Measurable f := measurable_energy.comp (measurable_pi_apply i)
  refine ⟨hf.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simp_rw [Real.norm_eq_abs, abs_of_nonneg (Complex.normSq_nonneg _)]
  rw [← lintegral_map ENNReal.measurable_ofReal hf, standardGaussian_energy, radial_total_moment]
  exact ENNReal.one_lt_top

theorem standardGaussian_energy_mean {d : ℕ} (i : Fin d) :
    (∫ z : Fin d → ℂ, Complex.normSq (z i) ∂standardGaussian d) = 1 := by
  have h := ofReal_integral_eq_lintegral_ofReal (standardGaussian_integrable_energy i)
      (Filter.Eventually.of_forall (fun z : Fin d → ℂ => Complex.normSq_nonneg (z i)))
  let f (z : Fin d → ℂ) := Complex.normSq (z i)
  have hf : Measurable f := measurable_energy.comp (measurable_pi_apply i)
  change ENNReal.ofReal (∫ z, f z ∂standardGaussian d) =
    ∫⁻ z, ENNReal.ofReal (f z) ∂standardGaussian d at h
  rw [← lintegral_map ENNReal.measurable_ofReal hf, standardGaussian_energy, radial_total_moment] at h
  have hn : 0 ≤ ∫ z : Fin d → ℂ, Complex.normSq (z i) ∂standardGaussian d :=
    integral_nonneg (fun z => Complex.normSq_nonneg (z i))
  have hr := congrArg ENNReal.toReal h
  change 0 ≤ ∫ z, f z ∂standardGaussian d at hn
  rw [ENNReal.toReal_ofReal hn, ENNReal.toReal_one] at hr
  exact hr

noncomputable def covarianceEntry {d : ℕ} (i j : Fin d) (z : Fin d → ℂ) : ℂ :=
  z i * conj (z j)

theorem measurable_covarianceEntry {d : ℕ} (i j : Fin d) :
    Measurable (covarianceEntry i j) := by
  unfold covarianceEntry
  exact (measurable_pi_apply i).mul (Complex.continuous_conj.measurable.comp (measurable_pi_apply j))

theorem standardGaussian_integrable_covariance {d : ℕ} (i j : Fin d) :
    Integrable (covarianceEntry i j) (standardGaussian d) := by
  apply ((standardGaussian_integrable_energy i).add (standardGaussian_integrable_energy j)).mono'
    (measurable_covarianceEntry i j).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro z
  simp only [covarianceEntry, Pi.add_apply, norm_mul, Complex.norm_conj, ← Complex.sq_norm]
  nlinarith [sq_nonneg (‖z i‖ - ‖z j‖)]

noncomputable def signFlip {d : ℕ} (i : Fin d) (z : Fin d → ℂ) (j : Fin d) :=
  if j=i then -z j else z j

theorem measurable_signFlip {d : ℕ} (i : Fin d) : Measurable (signFlip i) := by
  apply measurable_pi_lambda
  intro j
  by_cases hj : j=i
  · subst j
    change Measurable (fun z : Fin d → ℂ => if i=i then -z i else z i)
    simp only [if_pos rfl]
    exact (measurable_pi_apply i).neg
  · simpa [signFlip, hj] using (show Measurable (fun z : Fin d → ℂ => z j) from measurable_pi_apply j)

theorem gaussian_signFlip {d : ℕ} (i : Fin d) :
    (standardGaussian d).map (signFlip i) = standardGaussian d := by
  let snd (j : Fin d) : ℂ → ℂ := if j=i then fun z => -z else id
  have hm (j : Fin d) : Measurable (snd j) := by
    unfold snd
    split
    · exact measurable_id.neg
    · exact measurable_id
  have he (j : Fin d) : complexGaussian.map (snd j) = complexGaussian := by
    unfold snd
    split
    · simpa using complexGaussian_rotate (-1) (by simp)
    · rw [Measure.map_id]
  unfold standardGaussian
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply (measurable_signFlip i) (MeasurableSet.univ_pi hs)]
  have hpre : signFlip i ⁻¹' (univ.pi s) = univ.pi (fun j => snd j ⁻¹' s j) := by
    ext z
    simp only [mem_preimage, mem_univ_pi]
    apply forall_congr'
    intro j
    by_cases hj : j=i <;> simp [snd, signFlip, hj]
  rw [hpre, Measure.pi_pi]
  apply Finset.prod_congr rfl
  intro j _
  rw [← Measure.map_apply (hm j) (hs j), he j]

/-- The actual standard complex Gaussian covariance is the identity coordinate matrix. -/
theorem standardGaussian_covariance {d : ℕ} (i j : Fin d) :
    (∫ z, covarianceEntry i j z ∂standardGaussian d) = (if i=j then 1 else 0) := by
  by_cases hij : i=j
  · subst j
    simp only [if_true, covarianceEntry, Complex.mul_conj]
    have hm := standardGaussian_energy_mean i
    calc
      _ = Complex.ofReal (∫ z : Fin d → ℂ, Complex.normSq (z i) ∂standardGaussian d) :=
        integral_ofReal (𝕜 := ℂ) (f := fun z : Fin d → ℂ => Complex.normSq (z i))
      _ = _ := by rw [hm]; simp
  · rw [if_neg hij]
    have hm : ∫ z, covarianceEntry i j (signFlip i z) ∂standardGaussian d =
        ∫ z, covarianceEntry i j z ∂standardGaussian d := by
      rw [← integral_map (measurable_signFlip i).aemeasurable
        (measurable_covarianceEntry i j).aestronglyMeasurable, gaussian_signFlip]
    have hj : j ≠ i := fun h => hij h.symm
    simp only [signFlip, covarianceEntry, if_true, if_neg hj, neg_mul, integral_neg] at hm
    unfold covarianceEntry
    linear_combination - (1/2 : ℂ) * hm

end WernerThreshold
