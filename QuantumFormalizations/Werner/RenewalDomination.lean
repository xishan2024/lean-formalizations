module

public import QuantumFormalizations.Werner.IntegratedKick
public import QuantumFormalizations.Werner.Renewal

@[expose] public section

noncomputable section


namespace WernerThreshold
open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal BigOperators ComplexConjugate

theorem standardGaussian_projected_energy {n : ℕ} (u : Fin (n+1) → ℂ)
    (hu : amplitude u u = 1) :
    (standardGaussian (n+1)).map (fun z => Complex.normSq (amplitude u z)) = radialLaw := by
  let v := (gaussianCartesian (n+1)).symm u
  have hv₁ : @inner ℂ _ _ v v = amplitude u u := by
    rw [PiLp.inner_apply]
    unfold amplitude
    exact Finset.sum_congr rfl (fun i _ => by rw [RCLike.inner_apply]; change u i * conj (u i) = _; ring)
  have hv : ‖v‖ = 1 := by
    rw [hu, inner_self_eq_norm_sq_to_K] at hv₁
    have h := congrArg Complex.re hv₁
    change ((((‖v‖ : ℝ) : ℂ)^2).re) = 1 at h
    rw [← Complex.ofReal_pow, Complex.ofReal_re] at h
    nlinarith [norm_nonneg v]
  obtain ⟨b,hb⟩ := exists_basis_first v hv
  let e := basisCoordinates b
  have hu' : gaussianCartesian (n+1) (b 0) = u := by rw [hb]; exact (gaussianCartesian _).apply_symm_apply u
  have hcoord (z : Fin (n+1) → ℂ) : e z 0 = amplitude u z := by
    simpa only [hu'] using basisCoordinates_apply b 0 z
  have hf : Measurable (fun z : Fin (n+1) → ℂ => Complex.normSq (z 0)) := by
    have h : Measurable (fun z : Fin (n+1) → ℂ => ‖z 0‖^2) := by fun_prop
    simpa [Complex.sq_norm] using h
  simp_rw [← hcoord]
  change (standardGaussian (n+1)).map ((fun z => Complex.normSq (z 0)) ∘ e) = _
  rw [← Measure.map_map hf e.continuous.measurable, basisCoordinates_gaussian,
    standardGaussian_energy]

private theorem measurable_projected_energy {d : ℕ} (u : Fin d → ℂ) :
    Measurable (fun z => Complex.normSq (amplitude u z)) := by
  have hm : Measurable (fun z : Fin d → ℂ => ‖amplitude u z‖^2) := by
    have := measurable_amplitude u
    fun_prop
  simpa [Complex.sq_norm] using hm

theorem projected_amplitude_ae_ne_zero {n : ℕ} (u : Fin (n+1) → ℂ)
    (hu : amplitude u u = 1) :
    ∀ᵐ z ∂standardGaussian (n+1), amplitude u z ≠ 0 := by
  rw [ae_iff]
  simp only [not_not]
  have hzero : radialLaw ({0} : Set ℝ) = 0 :=
    (withDensity_absolutelyContinuous volume radialDensity) (measure_singleton 0)
  rw [← standardGaussian_projected_energy u hu,
    Measure.map_apply (measurable_projected_energy u) (measurableSet_singleton 0)] at hzero
  rw [show (fun z : Fin (n+1) → ℂ => Complex.normSq (amplitude u z)) ⁻¹' ({0} : Set ℝ) =
      {z | amplitude u z = 0} by
    ext z; simp [Complex.normSq_eq_zero]] at hzero
  exact hzero

private theorem q_upper {h : ℝ} (hh : 0 < h) :
    ENNReal.ofReal (Real.exp (-h)) < 1 := by
  have hq : Real.exp (-h) < 1 := by simpa using Real.exp_lt_exp.mpr (neg_neg_of_pos hh)
  simpa only [ENNReal.ofReal_one] using
    (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ)<1)).mpr hq

theorem gaussianRenewalSeed_mass {n : ℕ} (h : ℝ) (hh : 0 < h) (u : Fin (n+1) → ℂ)
    (hu : amplitude u u = 1) :
    gaussianRenewalSeed h u univ = 1 := by
  let q := ENNReal.ofReal (Real.exp (-h))
  have hq : q < 1 := q_upper hh
  have hm : standardGaussian (n+1) {z | Complex.normSq (amplitude u z) < h} =
      radialLaw (Iio h) := by
    change standardGaussian (n+1) ((fun z => Complex.normSq (amplitude u z)) ⁻¹' Iio h) = _
    rw [← Measure.map_apply (measurable_projected_energy u) measurableSet_Iio,
      standardGaussian_projected_energy u hu]
  rw [gaussianRenewalSeed, normalizedSeed, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply_univ, hm, radial_low_mass hh.le]
  have he : ENNReal.ofReal (1 - Real.exp (-h)) = 1-q := by
    rw [ENNReal.ofReal_sub _ (Real.exp_pos _).le, ENNReal.ofReal_one]
  rw [he, mul_comm]
  exact ENNReal.mul_inv_cancel (ne_of_gt (tsub_pos_of_lt hq)) (ENNReal.sub_ne_top ENNReal.one_ne_top)

private theorem le_weighted_sum {α L : Type*} [MeasurableSpace α] [Fintype L]
    (w : L → ℝ≥0∞) (μ : L → Measure α) (a : L) :
    w a • μ a ≤ ∑ b, w b • μ b := by
  classical
  refine Measure.le_iff.mpr (fun s hs => ?_)
  rw [Measure.finset_sum_apply]
  exact Finset.single_le_sum (f := fun b => (w b • μ b) s) (fun b _ => bot_le) (Finset.mem_univ a)

private theorem smul_le_same {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} (h : μ ≤ ν) (c : ℝ≥0∞) : c • μ ≤ c • ν := by
  refine Measure.le_iff.mpr (fun s hs => ?_)
  simp only [Measure.smul_apply, smul_eq_mul]
  exact mul_le_mul_right (h s) _

/-- Every weighted term in a label's geometric series is bounded by the
common Gaussian marginal, uniformly in the number of updates. -/
theorem gaussianRenewal_term_dominated {n : ℕ} {L : Type*} [Fintype L]
    (h : ℝ) (hh : 0 < h) (w : L → ℝ≥0∞) (hw : ∑ a, w a = 1)
    (u : L → (Fin (n+1) → ℂ)) (hu : ∀ a, amplitude (u a) (u a) = 1)
    (a : L) (k : ℕ) :
    let q := ENNReal.ofReal (Real.exp (-h))
    (w a*((1-q)*q^k)) •
      ((gaussianFrameUpdate h w u)^k) (gaussianRenewalSeed h (u a)) ≤
        standardGaussian (n+1) := by

  let q := ENNReal.ofReal (Real.exp (-h))
  let R := gaussianFrameUpdate h w u
  change (w a*((1-q)*q^k)) • ((R^k) (gaussianRenewalSeed h (u a))) ≤ _
  rw [← smul_smul]
  calc
    _ ≤ w a • stoppedLaw R q (gaussianRenewalSeed h (u a)) :=
      smul_le_same (Measure.le_sum _ k) (w a)
    _ ≤ ∑ b, w b • stoppedLaw R q (gaussianRenewalSeed h (u b)) := le_weighted_sum w (fun b => stoppedLaw R q (gaussianRenewalSeed h (u b))) a
    _ = _ := gaussianRenewal_recovers_marginal h hh w hw u hu

private theorem frame_sign_dominated {n : ℕ} {L : Type*} [Fintype L]
    (h : ℝ) (w : L → ℝ≥0∞) (u : L → Fin (n+1) → ℂ)
    (a : L) (μ : Measure (Fin (n+1) → ℂ)) :
    ((w a)*(2 : ℝ≥0∞)⁻¹) • (μ.map (kickPlus h (u a))) ≤ gaussianFrameUpdate h w u μ ∧
    ((w a)*(2 : ℝ≥0∞)⁻¹) • (μ.map (kickMinus h (u a))) ≤ gaussianFrameUpdate h w u μ := by
  have hbase := le_weighted_sum w
    (fun b => signedUpdate (kickPlus h (u b)) (kickMinus h (u b)) μ) a
  have hsum : ∑ b, w b • signedUpdate (kickPlus h (u b)) (kickMinus h (u b)) μ =
      gaussianFrameUpdate h w u μ := by
    simp [gaussianFrameUpdate, frameUpdate, LinearMap.sum_apply, signedKick_pos, signedKick_neg]
  rw [hsum] at hbase
  simp only [signedUpdate, LinearMap.smul_apply, LinearMap.add_apply,
    Measure.mapₗ_apply_of_measurable (measurable_kickPlus h (u a)),
    Measure.mapₗ_apply_of_measurable (measurable_kickMinus h (u a)), smul_smul] at hbase
  have hl : μ.map (kickPlus h (u a)) ≤ μ.map (kickPlus h (u a)) + μ.map (kickMinus h (u a)) :=
    Measure.le_iff.mpr (fun s hs => by rw [Measure.add_apply]; exact le_self_add)
  have hr : μ.map (kickMinus h (u a)) ≤ μ.map (kickPlus h (u a)) + μ.map (kickMinus h (u a)) :=
    Measure.le_iff.mpr (fun s hs => by rw [Measure.add_apply]; exact le_add_self)
  exact ⟨(smul_le_same hl _).trans hbase, (smul_le_same hr _).trans hbase⟩

/-- The finite-step renewal covariance is the seed covariance plus the
scalar geometric drift. The common marginal gives the drift at each step. -/
theorem gaussianRenewal_covariance_from_seed {n : ℕ} {L : Type*} [Fintype L]
    (h : ℝ) (hh : 0 < h) (w : L → ℝ≥0∞) (hw : ∑ a, w a = 1)
    (hwpos : ∀ a, w a ≠ 0) (u : L → (Fin (n+1) → ℂ))
    (hu : ∀ a, amplitude (u a) (u a) = 1)
    (a : L) (i j : Fin (n+1))
    (htight : ∑ b, (w b).toReal * (u b i * conj (u b j)) =
      (if i=j then (1 : ℂ) else 0) / ((n+1 : ℕ) : ℂ)) :
    (∫ z, covarianceEntry i j z ∂
      stoppedLaw (gaussianFrameUpdate h w u) (ENNReal.ofReal (Real.exp (-h))) (gaussianRenewalSeed h (u a))) =
      (∫ z, covarianceEntry i j z ∂gaussianRenewalSeed h (u a)) +
      (h / (Real.exp h - 1)) • ((if i=j then (1 : ℂ) else 0) / ((n+1 : ℕ) : ℂ)) := by
  let q := ENNReal.ofReal (Real.exp (-h))
  let R := gaussianFrameUpdate h w u
  let seed := gaussianRenewalSeed h (u a)
  let μ (k : ℕ) := (R^k) seed
  let f := covarianceEntry i j
  let m (k : ℕ) := ∫ z, f z ∂μ k
  let I₀ := (if i=j then (1 : ℂ) else 0) / ((n+1 : ℕ) : ℂ)
  have hq : q < 1 := q_upper hh
  have hq0 : q ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr (Real.exp_pos _))
  have hpos : 1-q ≠ 0 := ne_of_gt (tsub_pos_of_lt hq)
  have hpTop : 1-q ≠ ∞ := ENNReal.sub_ne_top ENNReal.one_ne_top
  have hwTop (b : L) : w b ≠ ∞ := by
    classical
    have hle : w b ≤ 1 := by
      rw [← hw]
      exact Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ b)
    exact ne_of_lt (lt_of_le_of_lt hle ENNReal.one_lt_top)
  have hdom (k : ℕ) : (w a*((1-q)*q^k)) • μ k ≤ standardGaussian (n+1) :=
    gaussianRenewal_term_dominated h hh w hw u hu a k
  have hcoeff (k : ℕ) : w a*((1-q)*q^k) ≠ 0 :=
    mul_ne_zero (hwpos a) (mul_ne_zero hpos (pow_ne_zero _ hq0))
  have hint (k : ℕ) : Integrable f (μ k) :=
    (integrable_smul_measure (hcoeff k)
      (ENNReal.mul_ne_top (hwTop a)
        (ENNReal.mul_ne_top hpTop (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)))).mp
      ((standardGaussian_integrable_covariance i j).mono_measure (hdom k))
  have hmass : ∀ k, μ k univ = 1 := by
    intro k
    induction k with
    | zero => exact gaussianRenewalSeed_mass h hh (u a) (hu a)
    | succ k ih =>
      have hstep : μ (k+1) = R (μ k) := by
        simp [μ, pow_succ', Module.End.mul_apply]
      rw [hstep]
      exact (frameUpdate_mass w hw _ _
        (fun _ => measured_signedKick h 1 _) (fun _ => measured_signedKick h (-1) _) _).trans ih
  have mstep (k : ℕ) : m (k+1) = m k + h • I₀ := by
    letI : IsProbabilityMeasure (μ k) := ⟨hmass k⟩
    have hstep : μ (k+1) = R (μ k) := by simp [μ, pow_succ', Module.End.mul_apply]
    have hkac : μ k ≪ standardGaussian (n+1) :=
      (Measure.absolutelyContinuous_smul (hcoeff k)).trans ((hdom k).absolutelyContinuous)
    have hsign (b : L) :=
      frame_sign_dominated h w u b (μ k)
    have hp (b : L) : Integrable f ((μ k).map (kickPlus h (u b))) :=
      (integrable_smul_measure (c := w b * (2 : ℝ≥0∞)⁻¹) (mul_ne_zero (hwpos b) (by simp))
        (ENNReal.mul_ne_top (hwTop b) (by simp))).mp <|
        (hint (k+1)).mono_measure (by rw [hstep]; exact (hsign b).1)
    have hn (b : L) : Integrable f ((μ k).map (kickMinus h (u b))) :=
      (integrable_smul_measure (c := w b * (2 : ℝ≥0∞)⁻¹) (mul_ne_zero (hwpos b) (by simp))
        (ENNReal.mul_ne_top (hwTop b) (by simp))).mp <|
        (hint (k+1)).mono_measure (by rw [hstep]; exact (hsign b).2)
    unfold m
    rw [hstep, Complex.real_smul]
    exact gaussianFrame_covariance_drift h hh.le w hw hwTop u (μ k) i j
      (hint k) hp hn (fun b => hkac.ae_le (projected_amplitude_ae_ne_zero (u b) (hu b))) htight
  have hinout : Integrable f (stoppedLaw R q seed) :=
    (integrable_smul_measure (hwpos a) (hwTop a)).mp <|
      (standardGaussian_integrable_covariance i j).mono_measure <|
        (le_weighted_sum w (fun b => stoppedLaw R q (gaussianRenewalSeed h (u b))) a).trans
          (le_of_eq (gaussianRenewal_recovers_marginal h hh w hw u hu))
  have clock := stopped_matrix_moment Nat.succ m (m 0) (m 0) I₀ 0 0 hh mstep rfl (by simp)
  have hiterate (k : ℕ) : (Nat.succ^[k]) 0 = k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih]
  simp_rw [hiterate, sub_zero] at clock
  have hqr : Real.exp (-h) < 1 := by simpa using Real.exp_lt_exp.mpr (neg_neg_of_pos hh)
  have hqreal : q.toReal = Real.exp (-h) := ENNReal.toReal_ofReal (Real.exp_pos _).le
  have hpreal : (1-q).toReal = 1-Real.exp (-h) := by
    rw [show 1-q = ENNReal.ofReal (1-Real.exp (-h)) by
      unfold q; rw [ENNReal.ofReal_sub _ (Real.exp_pos _).le, ENNReal.ofReal_one]]
    exact ENNReal.toReal_ofReal (sub_nonneg.mpr hqr.le)
  change (∫ z, f z ∂stoppedLaw R q seed) = _
  unfold stoppedLaw at hinout ⊢
  rw [integral_sum_measure hinout]
  simp only [integral_smul_measure, ENNReal.toReal_mul, ENNReal.toReal_pow, hpreal, hqreal]
  exact clock.tsum_eq

end WernerThreshold
