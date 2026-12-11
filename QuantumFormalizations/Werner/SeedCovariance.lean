module

public import QuantumFormalizations.Werner.RenewalDomination

@[expose] public section

noncomputable section


namespace WernerThreshold
open MeasureTheory Set
open scoped ENNReal BigOperators ComplexConjugate

noncomputable def axisSeed {n : ℕ} (h : ℝ) : Measure (Fin (n+1) → ℂ) :=
  normalizedSeed (ENNReal.ofReal (Real.exp (-h))) (standardGaussian (n+1))
    {z | Complex.normSq (z 0) < h}

private theorem energy0_measurable {n : ℕ} :
    Measurable (fun z : Fin (n+1) → ℂ => Complex.normSq (z 0)) := by
  have hm : Measurable (fun z : Fin (n+1) → ℂ => ‖z 0‖^2) := by fun_prop
  simpa [Complex.sq_norm] using hm

private theorem lowWeight (h : ℝ) :
    1 - ENNReal.ofReal (Real.exp (-h)) = ENNReal.ofReal (1 - Real.exp (-h)) := by
  rw [ENNReal.ofReal_sub _ (Real.exp_pos _).le, ENNReal.ofReal_one]

theorem axisSeed_energy_zero {n : ℕ} (h : ℝ) :
    (axisSeed (n := n) h).map (fun z => Complex.normSq (z 0)) = radialSeed h := by
  have hm := energy0_measurable (n := n)
  unfold axisSeed normalizedSeed radialSeed
  rw [Measure.map_smul _ hm.aemeasurable, lowWeight]
  congr 1
  change ((standardGaussian (n+1)).restrict ((fun z => Complex.normSq (z 0)) ⁻¹' Iio h)).map
      (fun z => Complex.normSq (z 0)) = _
  rw [← Measure.restrict_map hm measurableSet_Iio, standardGaussian_energy]

theorem axisSeed_mass {n : ℕ} {h : ℝ} (hh : 0 < h) : axisSeed (n := n) h univ = 1 := by
  have H := congrArg (fun μ : Measure ℝ => μ univ) (axisSeed_energy_zero (n := n) h)
  change ((axisSeed (n := n) h).map (fun z => Complex.normSq (z 0))) univ = radialSeed h univ at H
  rw [Measure.map_apply (energy0_measurable (n := n)) MeasurableSet.univ, preimage_univ,
    radialSeed_total_mass hh] at H
  exact H

theorem axisSeed_integrable_covariance {n : ℕ} (h : ℝ) (hh : 0 < h) (i j : Fin (n+1)) :
    Integrable (covarianceEntry i j) (axisSeed h) := by
  unfold axisSeed normalizedSeed
  apply Integrable.smul_measure
  · exact (standardGaussian_integrable_covariance i j).restrict
  · have h' : Real.exp (-h) < 1 := by simpa using Real.exp_lt_exp.mpr (neg_neg_of_pos hh)
    rw [lowWeight, ENNReal.inv_ne_top]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (sub_pos.mpr h'))

theorem axisSeed_linenergy_zero {n : ℕ} (h : ℝ) (hh : 0 < h) :
    (∫⁻ z : Fin (n+1) → ℂ, ENNReal.ofReal (Complex.normSq (z 0)) ∂axisSeed h).toReal =
      1-h/(Real.exp h-1) := by
  rw [← lintegral_map ENNReal.measurable_ofReal (energy0_measurable (n := n)),
    axisSeed_energy_zero, radialSeed, lintegral_smul_measure, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_inv]
  have h : ((radialLaw (Iio h)).toReal)⁻¹ *
      (∫⁻ x in Iio h, ENNReal.ofReal x ∂radialLaw).toReal =
      1-h/(Real.exp h-1) := by
    rw [mul_comm, ← div_eq_mul_inv, radial_seed_conditional_mean hh]
  rwa [radial_low_mass hh.le] at h

private noncomputable def scalarSeed (h : ℝ) : Measure ℂ :=
  normalizedSeed (ENNReal.ofReal (Real.exp (-h))) complexGaussian {z | Complex.normSq z < h}

private theorem scalarSeed_mass (h : ℝ) (hh : 0 < h) : scalarSeed h univ = 1 := by
  unfold scalarSeed normalizedSeed
  rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
  have hnorm : Measurable Complex.normSq := by
    have hm : Measurable (fun z : ℂ => ‖z‖^2) := by fun_prop
    simpa [Complex.sq_norm] using hm
  have he : complexGaussian {z | Complex.normSq z < h} = radialLaw (Iio h) := by
    change complexGaussian (Complex.normSq ⁻¹' Iio h) = _
    rw [← Measure.map_apply hnorm measurableSet_Iio, complexGaussian_squared_coordinate]
  rw [he, radial_low_mass hh.le, lowWeight, mul_comm]
  have h' : Real.exp (-h) < 1 := by simpa using Real.exp_lt_exp.mpr (neg_neg_of_pos hh)
  exact ENNReal.mul_inv_cancel (ne_of_gt (ENNReal.ofReal_pos.mpr (sub_pos.mpr h'))) ENNReal.ofReal_ne_top

private theorem axisSeed_axis_split {n : ℕ} (h : ℝ) :
    (axisSeed (n := n) h).map (axisCoordinates n) = (scalarSeed h).prod (standardGaussian n) := by
  let e := axisCoordinates n
  have hs := (gaussian_axis_split n).map_eq
  have hnorm : Measurable Complex.normSq := by
    have hm : Measurable (fun z : ℂ => ‖z‖^2) := by fun_prop
    simpa [Complex.sq_norm] using hm
  have hcut : MeasurableSet {z : ℂ | Complex.normSq z < h} :=
    measurableSet_Iio.preimage hnorm
  have hpre :
      e ⁻¹' ({z : ℂ | Complex.normSq z < h} ×ˢ (univ : Set (Fin n → ℂ))) =
        {z | Complex.normSq (z 0) < h} := by
    ext z
    change ((axisCoordinates n z).1 ∈ {z : ℂ | Complex.normSq z < h} ∧
      (axisCoordinates n z).2 ∈ univ) ↔ _
    simp [axisCoordinates_apply_first]
  haveI : IsProbabilityMeasure (standardGaussian n) := by unfold standardGaussian; infer_instance
  unfold axisSeed scalarSeed normalizedSeed
  rw [Measure.map_smul _ e.measurable.aemeasurable, ← hpre, ← Measure.restrict_map e.measurable (hcut.prod MeasurableSet.univ),
    hs, ← Measure.restrict_prod_eq_prod_univ]
  ext s hS
  rw [Measure.smul_apply, Measure.prod_apply hS, Measure.prod_apply hS, lintegral_smul_measure]

theorem axisSeed_other_coordinate {n : ℕ} (h : ℝ) (hh : 0 < h) (j : Fin n) :
    (axisSeed (n := n) h).map (fun z => z j.succ) = complexGaussian := by
  let e := axisCoordinates n
  let P (p : ℂ × (Fin n → ℂ)) := p.2 j
  have hm : Measurable P := (measurable_pi_apply j).comp measurable_snd
  have hc : (fun z : Fin (n+1) → ℂ => z j.succ) = P ∘ e := rfl
  rw [hc, ← Measure.map_map hm e.measurable, axisSeed_axis_split]
  ext s hs
  rw [Measure.map_apply hm hs,
    show P ⁻¹' s = (univ : Set ℂ) ×ˢ ((fun z : Fin n → ℂ => z j) ⁻¹' s) by
      ext p; simp [P]]
  haveI : IsProbabilityMeasure (standardGaussian n) := by unfold standardGaussian; infer_instance
  rw [Measure.prod_prod, scalarSeed_mass h hh, one_mul,
    ← Measure.map_apply (measurable_pi_apply j) hs, standardGaussian_coordinate]

private theorem axisSeed_gaussian_flip {n : ℕ} (h : ℝ) (i : Fin (n+1)) :
    (axisSeed h).map (signFlip i) = axisSeed h := by
  let cut : Set (Fin (n+1) → ℂ) := {z | Complex.normSq (z 0) < h}
  have hS : MeasurableSet cut := by
    change MeasurableSet ((fun z : Fin (n+1) → ℂ => Complex.normSq (z 0)) ⁻¹' Iio h)
    exact measurableSet_Iio.preimage (energy0_measurable (n := n))
  have hpre : signFlip i ⁻¹' cut = cut := by
    ext z
    by_cases h0 : (0 : Fin (n+1)) = i <;> simp [signFlip, cut, h0, Complex.normSq_neg]
  unfold axisSeed normalizedSeed
  rw [Measure.map_smul _ (measurable_signFlip i).aemeasurable]
  congr 1
  change ((standardGaussian (n+1)).restrict cut).map (signFlip i) = _
  rw [← hpre, ← Measure.restrict_map (measurable_signFlip i) hS, gaussian_signFlip]

private theorem axisSeed_diag_integrable {n : ℕ} (h : ℝ) (hh : 0 < h) (i : Fin (n+1)) :
    Integrable (fun z : Fin (n+1) → ℂ => Complex.normSq (z i)) (axisSeed h) := by
  unfold axisSeed normalizedSeed
  apply Integrable.smul_measure
  · exact (standardGaussian_integrable_energy i).restrict
  · have h' : Real.exp (-h) < 1 := by simpa using Real.exp_lt_exp.mpr (neg_neg_of_pos hh)
    rw [lowWeight, ENNReal.inv_ne_top]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (sub_pos.mpr h'))

private theorem axisSeed_mean_zero {n : ℕ} (h : ℝ) (hh : 0 < h) :
    (∫ z : Fin (n+1) → ℂ, Complex.normSq (z 0) ∂axisSeed h) = 1-h/(Real.exp h-1) := by
  have hn : 0 ≤ ∫ z : Fin (n+1) → ℂ, Complex.normSq (z 0) ∂axisSeed h :=
    integral_nonneg (fun z => Complex.normSq_nonneg (z 0))
  have he := ofReal_integral_eq_lintegral_ofReal (axisSeed_diag_integrable h hh (0 : Fin (n+1)))
    (Filter.Eventually.of_forall (fun z => Complex.normSq_nonneg (z 0)))
  have hreal := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_ofReal hn, axisSeed_linenergy_zero h hh] at hreal
  exact hreal

private theorem axisSeed_mean_succ {n : ℕ} (h : ℝ) (hh : 0 < h) (i : Fin n) :
    (∫ z : Fin (n+1) → ℂ, Complex.normSq (z i.succ) ∂axisSeed h) = 1 := by
  have hnorm : Measurable Complex.normSq := by
    have hm : Measurable (fun z : ℂ => ‖z‖^2) := by fun_prop
    simpa [Complex.sq_norm] using hm
  have hf := integral_map ((measurable_pi_apply i.succ).aemeasurable
      (μ := axisSeed (n := n) h)) hnorm.aestronglyMeasurable
  rw [axisSeed_other_coordinate h hh i] at hf
  rw [← hf]
  have hG := integral_map ((measurable_pi_apply i.succ).aemeasurable
      (μ := standardGaussian (n+1))) hnorm.aestronglyMeasurable
  rw [standardGaussian_coordinate] at hG
  rw [hG, standardGaussian_energy_mean]

theorem axisSeed_covariance {n : ℕ} (h : ℝ) (hh : 0 < h) (i j : Fin (n+1)) :
    (∫ z, covarianceEntry i j z ∂axisSeed h) =
      (if i=j then 1 else 0) -
      (if i=0 ∧ j=0 then (h/(Real.exp h-1) : ℝ) else 0) := by
  by_cases hij : i=j
  · subst j
    simp only [if_true, and_self, covarianceEntry, Complex.mul_conj]
    calc
      _ = Complex.ofReal (∫ z : Fin (n+1) → ℂ, Complex.normSq (z i) ∂axisSeed h) :=
        integral_ofReal (𝕜 := ℂ) (f := fun z : Fin (n+1) → ℂ => Complex.normSq (z i))
      _ = _ := by
        refine Fin.cases ?_ (fun k => ?_) i
        · rw [axisSeed_mean_zero h hh]
          simp
        · rw [axisSeed_mean_succ h hh k]
          simp
  · have hnot : ¬(i=0 ∧ j=0) := fun H => hij (H.1.trans H.2.symm)
    rw [if_neg hij, if_neg hnot]
    have hm : ∫ z, covarianceEntry i j (signFlip i z) ∂axisSeed h =
        ∫ z, covarianceEntry i j z ∂axisSeed h := by
      rw [← integral_map (measurable_signFlip i).aemeasurable
        (measurable_covarianceEntry i j).aestronglyMeasurable, axisSeed_gaussian_flip]
    have hj : j ≠ i := fun h => hij h.symm
    simp only [signFlip, covarianceEntry, if_true, if_neg hj, neg_mul, integral_neg] at hm
    unfold covarianceEntry
    simp only [Complex.ofReal_zero, sub_zero]
    linear_combination - (1/2 : ℂ) * hm

end WernerThreshold
