module

public import QuantumFormalizations.Werner.MeasureRenewal
public import QuantumFormalizations.Werner.FrameKickTail

@[expose] public section

noncomputable section


namespace WernerThreshold
open MeasureTheory Set
open scoped ENNReal BigOperators

/-- A fair mixture of two deterministic signed updates. -/
noncomputable def signedUpdate {α : Type*} [MeasurableSpace α]
    (plus minus : α → α) : Module.End ℝ≥0∞ (Measure α) :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.mapₗ plus + Measure.mapₗ minus)

theorem signedUpdate_mass {α : Type*} [MeasurableSpace α]
    (plus minus : α → α) (hp : Measurable plus)
    (hm : Measurable minus) (μ : Measure α) :
    signedUpdate plus minus μ Set.univ = μ Set.univ := by
  simp only [signedUpdate, LinearMap.smul_apply, LinearMap.add_apply,
    Measure.smul_apply, smul_eq_mul, Measure.add_apply, Measure.mapₗ_apply_of_measurable hp,
    Measure.mapₗ_apply_of_measurable hm, Measure.map_apply hp MeasurableSet.univ,
    Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ]
  rw [← two_mul, ← mul_assoc, ENNReal.inv_mul_cancel]
  · exact one_mul _
  · norm_num
  · exact ENNReal.ofNat_ne_top

/-- Choose a direction independently, then choose its fair sign. -/
noncomputable def frameUpdate {α L : Type*} [MeasurableSpace α] [Fintype L]
    (w : L → ℝ≥0∞) (plus minus : L → α → α) : Module.End ℝ≥0∞ (Measure α) :=
  ∑ a, w a • signedUpdate (plus a) (minus a)

theorem frameUpdate_mass {α L : Type*} [MeasurableSpace α] [Fintype L]
    (w : L → ℝ≥0∞) (hw : ∑ a, w a = 1) (plus minus : L → α → α)
    (hp : ∀ a, Measurable (plus a)) (hm : ∀ a, Measurable (minus a))
    (μ : Measure α) : frameUpdate w plus minus μ Set.univ = μ Set.univ := by
  simp only [frameUpdate, LinearMap.sum_apply, LinearMap.smul_apply,
    Measure.finset_sum_apply, Measure.smul_apply, smul_eq_mul, signedUpdate_mass _ _ (hp _) (hm _)]
  rw [← Finset.sum_mul, hw, one_mul]

noncomputable def normalizedSeed {α : Type*} [MeasurableSpace α]
    (q : ℝ≥0∞) (g : Measure α) (low : Set α) : Measure α :=
  (1-q)⁻¹ • g.restrict low

theorem frame_renewal_split {α L : Type*} [MeasurableSpace α] [Fintype L]
    (w : L → ℝ≥0∞) (hw : ∑ a, w a = 1) (plus minus : L → α → α)
    (q : ℝ≥0∞) (hq : q < 1) (g : Measure α)
    (low : L → Set α) (hlo : ∀ a, MeasurableSet (low a))
    (tail : ∀ a, q • signedUpdate (plus a) (minus a) g = g.restrict (low a)ᶜ) :
    g = (1-q) • (∑ a, w a • normalizedSeed q g (low a)) + q • frameUpdate w plus minus g := by
  have hp0 : (1-q) ≠ 0 := ne_of_gt (tsub_pos_of_lt hq)
  have hpTop : (1-q) ≠ ∞ := ENNReal.sub_ne_top ENNReal.one_ne_top
  have hsplit (a : L) :
      (1-q) • normalizedSeed q g (low a) + q • signedUpdate (plus a) (minus a) g = g := by
    rw [normalizedSeed, smul_smul, ENNReal.mul_inv_cancel hp0 hpTop, one_smul, tail]
    exact Measure.restrict_add_restrict_compl (hlo a)
  simp only [frameUpdate, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum]
  calc
    g = (∑ a, w a) • g := by rw [hw, one_smul]
    _ = ∑ a, w a • g := Finset.sum_smul
    _ = ∑ a, w a • ((1-q) • normalizedSeed q g (low a) +
        q • signedUpdate (plus a) (minus a) g) := by simp only [hsplit]
    _ = _ := by simp only [smul_add, Finset.sum_add_distrib, smul_comm (w _) (1-q),
      smul_comm (w _) q]

private theorem gaussianSignedUpdate_tail {n : ℕ} (h : ℝ) (hh : 0 ≤ h)
    (u : Fin (n+1) → ℂ) (hu : amplitude u u = 1) :
    ENNReal.ofReal (Real.exp (-h)) •
      signedUpdate (signedKick h 1 u) (signedKick h (-1) u) (standardGaussian (n+1)) =
      (standardGaussian (n+1)).restrict {z | h ≤ Complex.normSq (amplitude u z)} := by
  simp only [signedUpdate, LinearMap.smul_apply, LinearMap.add_apply,
    Measure.mapₗ_apply_of_measurable (measured_signedKick h _ u)]
  rw [smul_comm, smul_add, signedKick_gaussian_tail h hh 1 (by norm_num) u hu,
    signedKick_gaussian_tail h hh (-1) (by norm_num) u hu]
  rw [← two_smul ℝ≥0∞, smul_smul, ENNReal.inv_mul_cancel]
  · exact one_smul _ _
  · norm_num
  · exact ENNReal.ofNat_ne_top

noncomputable def gaussianRenewalSeed {n : ℕ} (h : ℝ) (u : Fin (n+1) → ℂ) :
    Measure (Fin (n+1) → ℂ) :=
  normalizedSeed (ENNReal.ofReal (Real.exp (-h))) (standardGaussian (n+1))
    {z | Complex.normSq (amplitude u z) < h}

noncomputable def gaussianFrameUpdate {n : ℕ} {L : Type*} [Fintype L]
    (h : ℝ) (w : L → ℝ≥0∞) (u : L → (Fin (n+1) → ℂ)) :=
  frameUpdate w (fun a => signedKick h 1 (u a)) (fun a => signedKick h (-1) (u a))

/-- The full geometric Gaussian renewal, with its original fixed Gaussian
marginal, for any finite weighted family of unit directions. -/
theorem gaussianRenewal_recovers_marginal {n : ℕ} {L : Type*} [Fintype L]
    (h : ℝ) (hh : 0 < h) (w : L → ℝ≥0∞) (hw : ∑ a, w a = 1)
    (u : L → (Fin (n+1) → ℂ)) (hu : ∀ a, amplitude (u a) (u a) = 1) :
    (∑ a, w a • stoppedLaw (gaussianFrameUpdate h w u)
      (ENNReal.ofReal (Real.exp (-h))) (gaussianRenewalSeed h (u a))) =
      standardGaussian (n+1) := by
  let q := ENNReal.ofReal (Real.exp (-h))
  have hq' : Real.exp (-h) < 1 := by
    simpa using Real.exp_lt_exp.mpr (neg_neg_of_pos hh)
  have hq : q < 1 := by
    simpa only [q, ENNReal.ofReal_one] using ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ)<1) |>.mpr hq'
  haveI : IsProbabilityMeasure (standardGaussian (n+1)) := by unfold standardGaussian; infer_instance
  have hm : ∀ μ, frameUpdate w (fun a => signedKick h 1 (u a))
      (fun a => signedKick h (-1) (u a)) μ univ = μ univ :=
    frameUpdate_mass w hw _ _ (fun _ => measured_signedKick h 1 _)
      (fun _ => measured_signedKick h (-1) _)
  apply labeled_renewal_recovers_marginal _ q hq _ (by rw [measure_univ]; exact ENNReal.one_ne_top) _ _ hm
  apply frame_renewal_split w hw _ _ q hq _
    (fun a => {z | Complex.normSq (amplitude (u a) z) < h})
  · intro a
    have hg : Measurable (fun z : Fin (n+1) → ℂ => ‖amplitude (u a) z‖^2) := by
      have := measurable_amplitude (u a)
      fun_prop
    change MeasurableSet ((fun z : Fin (n+1) → ℂ => Complex.normSq (amplitude (u a) z)) ⁻¹' Iio h)
    exact measurableSet_Iio.preimage (by simpa [Complex.sq_norm] using hg)
  · intro a
    simp only [compl_setOf, not_lt]
    exact gaussianSignedUpdate_tail h hh.le (u a) (hu a)

end WernerThreshold

