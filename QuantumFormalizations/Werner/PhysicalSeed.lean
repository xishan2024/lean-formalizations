module

public import QuantumFormalizations.Werner.SeedCovariance

@[expose] public section

noncomputable section


namespace WernerThreshold
open MeasureTheory Set
open scoped ENNReal BigOperators ComplexConjugate

private theorem coordinates_symm_expansion {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℂ (CSpace d)) (z : Fin d → ℂ) (i : Fin d) :
    (basisCoordinates b).symm z i = ∑ k, z k * gaussianCartesian d (b k) i := by
  have hs := b.sum_repr_symm ((gaussianCartesian d).symm z)
  have ht := congrArg (gaussianCartesian d) hs
  change gaussianCartesian d (∑ k, z k • b k) = (basisCoordinates b).symm z at ht
  rw [← ht, map_sum]
  simp only [Finset.sum_apply]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rfl

private theorem covariance_change_coordinates {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℂ (CSpace d)) (z : Fin d → ℂ) (i j : Fin d) :
    covarianceEntry i j ((basisCoordinates b).symm z) =
      ∑ k, ∑ l, (gaussianCartesian d (b k) i * conj (gaussianCartesian d (b l) j)) *
        covarianceEntry k l z := by
  simp only [covarianceEntry, coordinates_symm_expansion, map_sum, map_mul]
  rw [Finset.sum_mul]
  congr 1
  funext k
  rw [Finset.mul_sum]
  congr 1
  funext l
  ring

private theorem integral_covariance_change_coordinates {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℂ (CSpace d)) (μ : Measure (Fin d → ℂ))
    (hint : ∀ k l, Integrable (covarianceEntry k l) μ) (i j : Fin d) :
    (∫ z, covarianceEntry i j ((basisCoordinates b).symm z) ∂μ) =
      ∑ k, ∑ l, (gaussianCartesian d (b k) i * conj (gaussianCartesian d (b l) j)) *
        (∫ z, covarianceEntry k l z ∂μ) := by
  simp_rw [covariance_change_coordinates]
  have hm (k l : Fin d) : Integrable
      (fun z => (gaussianCartesian d (b k) i * conj (gaussianCartesian d (b l) j)) *
        covarianceEntry k l z) μ := (hint k l).const_mul _
  rw [integral_finset_sum _ (fun k _ => integrable_finset_sum _ (fun l _ => hm k l))]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [integral_finset_sum _ (fun l _ => hm k l)]
  simp only [integral_const_mul]

private theorem basis_inverse_map {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℂ (CSpace d)) (μ ν : Measure (Fin d → ℂ))
    (H : μ.map (basisCoordinates b) = ν) :
    ν.map (basisCoordinates b).symm = μ := by
  rw [← H, Measure.map_map (basisCoordinates b).symm.continuous.measurable
    (basisCoordinates b).continuous.measurable]
  rw [show (basisCoordinates b).symm ∘ basisCoordinates b = id by
    funext z; exact (basisCoordinates b).symm_apply_apply z, Measure.map_id]

private theorem seed_map_axis {n : ℕ} (h : ℝ)
    (b : OrthonormalBasis (Fin (n+1)) ℂ (CSpace (n+1))) :
    (gaussianRenewalSeed h (gaussianCartesian (n+1) (b 0))).map (basisCoordinates b) =
      axisSeed h := by
  have hs : MeasurableSet {z : Fin (n+1) → ℂ | Complex.normSq (z 0) < h} := by
    have hm : Measurable (fun z : Fin (n+1) → ℂ => ‖z 0‖^2) := by fun_prop
    simp_rw [← Complex.sq_norm]
    exact hm measurableSet_Iio
  unfold gaussianRenewalSeed axisSeed normalizedSeed
  rw [Measure.map_smul _ (basisCoordinates b).continuous.measurable.aemeasurable]
  congr 1
  rw [show {z : Fin (n+1) → ℂ | Complex.normSq (amplitude (gaussianCartesian (n+1) (b 0)) z) < h} =
    basisCoordinates b ⁻¹' {z | Complex.normSq (z 0) < h} by
      ext z; simp [basisCoordinates_apply]]
  rw [← Measure.restrict_map (basisCoordinates b).continuous.measurable hs,
    basisCoordinates_gaussian]

private theorem unit_amplitude_basis {n : ℕ} (u : Fin (n+1) → ℂ)
    (hu : amplitude u u = 1) :
    ∃ b : OrthonormalBasis (Fin (n+1)) ℂ (CSpace (n+1)), gaussianCartesian (n+1) (b 0) = u := by
  let v := (gaussianCartesian (n+1)).symm u
  have hv₁ : @inner ℂ _ _ v v = amplitude u u := by
    rw [PiLp.inner_apply]
    unfold amplitude
    exact Finset.sum_congr rfl (fun i _ => by rw [RCLike.inner_apply]; change u i * conj (u i) = _; ring)
  have hv : ‖v‖ = 1 := by
    rw [hu, inner_self_eq_norm_sq_to_K] at hv₁
    have he := congrArg Complex.re hv₁
    change ((((‖v‖ : ℝ) : ℂ)^2).re) = 1 at he
    rw [← Complex.ofReal_pow, Complex.ofReal_re] at he
    nlinarith [norm_nonneg v]
  obtain ⟨b,hb⟩ := exists_basis_first v hv
  exact ⟨b, by rw [hb]; exact (gaussianCartesian _).apply_symm_apply u⟩

theorem gaussianRenewalSeed_covariance {n : ℕ} (h : ℝ) (hh : 0 < h)
    (u : Fin (n+1) → ℂ) (hu : amplitude u u = 1) (i j : Fin (n+1)) :
    (∫ z, covarianceEntry i j z ∂gaussianRenewalSeed h u) =
      (if i=j then (1 : ℂ) else 0) - (h/(Real.exp h-1) : ℝ) • covarianceEntry i j u := by
  obtain ⟨b,hb⟩ := unit_amplitude_basis u hu
  have hseed : (axisSeed h).map (basisCoordinates b).symm = gaussianRenewalSeed h u := by
    apply basis_inverse_map b
    rw [← hb, seed_map_axis]
  have hG := basis_inverse_map b _ _ (basisCoordinates_gaussian b)
  have ht (μ : Measure (Fin (n+1) → ℂ)) (hm : ∀ k l, Integrable (covarianceEntry k l) μ) :
      (∫ z, covarianceEntry i j z ∂μ.map (basisCoordinates b).symm) =
        ∑ k, ∑ l, (gaussianCartesian (n+1) (b k) i * conj (gaussianCartesian (n+1) (b l) j)) *
          (∫ z, covarianceEntry k l z ∂μ) := by
    rw [integral_map (basisCoordinates b).symm.continuous.measurable.aemeasurable
      (measurable_covarianceEntry i j).aestronglyMeasurable]
    exact integral_covariance_change_coordinates b μ hm i j
  have hS := ht (axisSeed h) (axisSeed_integrable_covariance h hh)
  have hN := ht (standardGaussian (n+1)) standardGaussian_integrable_covariance
  rw [hseed] at hS
  rw [hG] at hN
  simp_rw [standardGaussian_covariance] at hN
  simp_rw [axisSeed_covariance _ hh] at hS
  simp only [mul_sub] at hS
  simp_rw [Finset.sum_sub_distrib] at hS
  rw [← hN] at hS
  have hdrop :
      (∑ k : Fin (n+1), ∑ l : Fin (n+1),
        (gaussianCartesian (n+1) (b k) i * conj (gaussianCartesian (n+1) (b l) j)) *
        (((if k=0 ∧ l=0 then (h/(Real.exp h-1) : ℝ) else 0) : ℝ) : ℂ)) =
      (h/(Real.exp h-1) : ℝ) • covarianceEntry i j u := by
    rw [Finset.sum_eq_single (0 : Fin (n+1))]
    · rw [Finset.sum_eq_single (0 : Fin (n+1))]
      · simp only [eq_self_iff_true, and_self, if_true, hb, Complex.real_smul, covarianceEntry]
        ring
      · intro l _ hl
        simp [hl]
      · simp
    · intro k _ hk
      simp [hk]
    · simp
  rw [hdrop] at hS
  exact hS

/-- Actual stopped Gaussian covariance, equation (8) of Zhang–Chen. -/
theorem gaussianRenewal_covariance_eq8 {n : ℕ} {L : Type*} [Fintype L]
    (h : ℝ) (hh : 0 < h) (w : L → ℝ≥0∞) (hw : ∑ a, w a = 1)
    (hwpos : ∀ a, w a ≠ 0) (u : L → (Fin (n+1) → ℂ))
    (hu : ∀ a, amplitude (u a) (u a) = 1)
    (a : L) (i j : Fin (n+1))
    (htight : ∑ b, (w b).toReal * (u b i * conj (u b j)) =
      (if i=j then (1 : ℂ) else 0) / ((n+1 : ℕ) : ℂ)) :
    (∫ z, covarianceEntry i j z ∂
      stoppedLaw (gaussianFrameUpdate h w u) (ENNReal.ofReal (Real.exp (-h))) (gaussianRenewalSeed h (u a))) =
      (if i=j then (1 : ℂ) else 0) +
      (h / (Real.exp h - 1) : ℝ) •
        ((if i=j then (1 : ℂ) else 0) / ((n+1 : ℕ) : ℂ) - covarianceEntry i j (u a)) := by
  rw [gaussianRenewal_covariance_from_seed h hh w hw hwpos u hu a i j htight,
    gaussianRenewalSeed_covariance h hh (u a) (hu a) i j, smul_sub]
  abel

end WernerThreshold
