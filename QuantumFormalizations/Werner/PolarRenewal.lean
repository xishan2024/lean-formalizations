module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic

/-! The exact exponential memorylessness identity needed for Gaussian renewal. -/

@[expose] public section

noncomputable section

namespace WernerThreshold
open MeasureTheory Set Filter
open scoped ENNReal Interval Topology

noncomputable def radialDensity (x : ℝ) : ℝ≥0∞ :=
  if 0 ≤ x then ENNReal.ofReal (Real.exp (-x)) else 0

noncomputable def radialLaw : Measure ℝ :=
  volume.withDensity radialDensity

theorem measurable_radialDensity : Measurable radialDensity := by
  change Measurable ((Ici (0 : ℝ)).indicator (fun x : ℝ => ENNReal.ofReal (Real.exp (-x))))
  exact (show Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (-x))) by fun_prop).indicator measurableSet_Ici

/-- The upper-tail exponential measure is a translated exponential law
scaled by its upper-tail weight. This is an equality on all measurable sets. -/
theorem radial_shift_tail (h : ℝ) (hh : 0 ≤ h) :
    ENNReal.ofReal (Real.exp (-h)) • (radialLaw.map (fun x => x+h)) =
      radialLaw.restrict (Ici h) := by
  have hm : Measurable (fun x : ℝ => x+h) := measurable_id.add_const h
  let q := ENNReal.ofReal (Real.exp (-h))
  ext s hs
  rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply hm hs, Measure.restrict_apply hs]
  rw [radialLaw, withDensity_apply _ (hm hs), withDensity_apply _ (hs.inter measurableSet_Ici)]
  rw [← lintegral_indicator (hm hs), ← lintegral_indicator (hs.inter measurableSet_Ici)]
  change q * (∫⁻ x, ((fun y : ℝ => y+h) ⁻¹' s).indicator radialDensity x) =
    ∫⁻ y, (s ∩ Ici h).indicator radialDensity y
  have hmeas : Measurable (((fun y : ℝ => y+h) ⁻¹' s).indicator radialDensity) :=
    measurable_radialDensity.indicator (hm hs)
  rw [← lintegral_const_mul _ hmeas]
  have htrans : MeasurePreserving (fun x : ℝ => x+h) volume volume :=
    measurePreserving_add_right volume h
  rw [← htrans.lintegral_comp (f := (s ∩ Ici h).indicator radialDensity)
    (measurable_radialDensity.indicator (hs.inter measurableSet_Ici))]
  apply lintegral_congr
  intro x
  by_cases hx : 0 ≤ x <;> by_cases H : x + h ∈ s
  · have hx' : 0 ≤ x+h := by linarith
    have hxh : x+h ∈ Ici h := by simpa only [mem_Ici] using (show h ≤ x+h by linarith)
    have hs' : x ∈ (fun y : ℝ => y+h) ⁻¹' s := H
    have hmem : x+h ∈ s ∩ Ici h := ⟨H,hxh⟩
    rw [indicator_of_mem hs', indicator_of_mem hmem]
    simp only [radialDensity, if_pos hx, if_pos hx', q]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    ring
  · have hs' : x ∉ (fun y : ℝ => y+h) ⁻¹' s := H
    simp [Set.indicator_of_notMem, hs', H]
  · have hs' : x ∈ (fun y : ℝ => y+h) ⁻¹' s := H
    have hxh : x+h ∉ Ici h := by simp only [mem_Ici]; linarith
    simp [Set.indicator_of_mem, hs', hxh, radialDensity, hx]
  · have hs' : x ∉ (fun y : ℝ => y+h) ⁻¹' s := H
    simp [Set.indicator_of_notMem, hs', H]

instance : SigmaFinite radialLaw := by
  unfold radialLaw
  apply SigmaFinite.withDensity_of_ne_top'
  intro x
  unfold radialDensity
  split <;> simp

/-- A phase rotation may depend on radius. If each phase map preserves the
angular law, then the triangular map preserves the product law. -/
theorem fiber_preserving {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) [SigmaFinite μ] (ν : Measure B) [SigmaFinite ν]
    (rot : A → B → B) (hm : Measurable (fun p : A × B => rot p.1 p.2))
    (hrot : ∀ a, MeasurePreserving (rot a) ν ν) :
    MeasurePreserving (fun p : A × B => (p.1, rot p.1 p.2)) (μ.prod ν) (μ.prod ν) := by
  have hm' : Measurable (fun p : A × B => (p.1, rot p.1 p.2)) :=
    measurable_fst.prodMk hm
  refine ⟨hm', (Measure.prod_eq fun s t hs ht => ?_).symm⟩
  rw [Measure.map_apply hm' (hs.prod ht), Measure.prod_apply (hm' (hs.prod ht))]
  have hslice (a : A) : ν (Prod.mk a ⁻¹' ((fun p : A × B => (p.1, rot p.1 p.2)) ⁻¹'
      (s ×ˢ t))) = s.indicator (fun _ => ν t) a := by
    by_cases ha : a ∈ s
    · rw [Set.indicator_of_mem ha]
      have he : Prod.mk a ⁻¹' ((fun p : A × B => (p.1, rot p.1 p.2)) ⁻¹' (s ×ˢ t)) =
          rot a ⁻¹' t := by ext b; simp [ha]
      rw [he, ← Measure.map_apply (hrot a).measurable ht, (hrot a).map_eq]
    · rw [Set.indicator_of_notMem ha]
      have he : Prod.mk a ⁻¹' ((fun p : A × B => (p.1, rot p.1 p.2)) ⁻¹' (s ×ˢ t)) =
          ∅ := by ext b; simp [ha]
      simp [he]
  simp_rw [hslice]
  rw [lintegral_indicator_const hs, mul_comm]

/-- Radius shift plus radius-dependent angular rotation takes the polar
product law to its upper tail at the level of whole measures. -/
theorem polar_product_shift_tail {B : Type*} [MeasurableSpace B]
    (ν : Measure B) [SigmaFinite ν] (h : ℝ) (hh : 0 ≤ h)
    (rot : ℝ → B → B) (hm : Measurable (fun p : ℝ × B => rot p.1 p.2))
    (hrot : ∀ a, MeasurePreserving (rot a) ν ν) :
    ENNReal.ofReal (Real.exp (-h)) •
      ((radialLaw.prod ν).map (fun p : ℝ × B => (p.1+h, rot p.1 p.2))) =
      (radialLaw.restrict (Ici h)).prod ν := by
  have hp := fiber_preserving radialLaw ν rot hm hrot
  have ha : Measurable (fun x : ℝ => x+h) := measurable_id.add_const h
  have hmap : (radialLaw.prod ν).map (fun p : ℝ × B => (p.1+h, rot p.1 p.2)) =
      (radialLaw.map (fun x : ℝ => x+h)).prod ν := by
    have hprod := Measure.map_prod_map radialLaw ν ha (measurable_id : Measurable (id : B → B))
    rw [Measure.map_id] at hprod
    rw [hprod]
    change _ = (radialLaw.prod ν).map (Prod.map (fun x : ℝ => x+h) (id : B → B))
    calc
      _ = ((radialLaw.prod ν).map (fun p : ℝ × B => (p.1, rot p.1 p.2))).map
          (Prod.map (fun x : ℝ => x+h) (id : B → B)) := by
            rw [Measure.map_map (ha.prodMap measurable_id) hp.measurable]
            rfl
      _ = _ := by rw [hp.map_eq]
  rw [hmap]
  refine (Measure.prod_eq fun s t hs ht => ?_).symm
  rw [Measure.smul_apply, smul_eq_mul, Measure.prod_prod, ← mul_assoc]
  congr 1
  exact congrArg (fun μ : Measure ℝ => μ s) (radial_shift_tail h hh)

theorem lintegral_radial_below {f : ℝ → ℝ≥0∞} (hf : Measurable f) (h : ℝ) :
    (∫⁻ x in Iio h, f x ∂radialLaw) =
      ∫⁻ x in Ioc 0 h, ENNReal.ofReal (Real.exp (-x))*f x := by
  rw [radialLaw, restrict_withDensity measurableSet_Iio,
    lintegral_withDensity_eq_lintegral_mul _ measurable_radialDensity hf]
  have heq : radialDensity * f =
      (Ici (0 : ℝ)).indicator (fun x : ℝ => ENNReal.ofReal (Real.exp (-x))*f x) := by
    funext x
    by_cases hx : 0 ≤ x <;> simp [radialDensity, hx]
  rw [heq, lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici]
  change ∫⁻ x in Ico 0 h, _ = _
  rw [Measure.restrict_congr_set Ico_ae_eq_Ioc]

private theorem low_mass_interval (h : ℝ) :
    (∫ x in (0 : ℝ)..h, Real.exp (-x)) = 1 - Real.exp (-h) := by
  have hder (x : ℝ) : HasDerivAt (fun x : ℝ => -(Real.exp (-x))) (Real.exp (-x)) x := by
    have he : HasDerivAt (fun y : ℝ => Real.exp (-y)) (Real.exp (-x) * (-1)) x :=
      (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg' x)
    convert he.neg using 1 <;> first | rfl | ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hder x)
    ((show Continuous (fun x : ℝ => Real.exp (-x)) by fun_prop).intervalIntegrable 0 h)]
  simp [sub_eq_add_neg, add_comm]

theorem radial_low_mass {h : ℝ} (hh : 0 ≤ h) :
    radialLaw (Iio h) = ENNReal.ofReal (1 - Real.exp (-h)) := by
  rw [← Measure.restrict_apply_univ, ← lintegral_one, lintegral_radial_below (f := fun _ => 1) measurable_const]
  simp only [mul_one]
  have hi : IntegrableOn (fun x : ℝ => Real.exp (-x)) (Ioc 0 h) volume :=
    ((show Continuous (fun x : ℝ => Real.exp (-x)) by fun_prop).intervalIntegrable 0 h).1
  rw [← ofReal_integral_eq_lintegral_ofReal hi
      (Filter.Eventually.of_forall fun x => (Real.exp_pos (-x)).le),
    ← intervalIntegral.integral_of_le hh, low_mass_interval h]

theorem radial_low_moment {h : ℝ} (hh : 0 ≤ h) :
    (∫⁻ x in Iio h, ENNReal.ofReal x ∂radialLaw) =
      ENNReal.ofReal (1 - (h+1)*Real.exp (-h)) := by
  rw [lintegral_radial_below (f := fun x : ℝ => ENNReal.ofReal x) (by fun_prop)]
  simp_rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  let f (x : ℝ) := Real.exp (-x)*x
  have hf : Continuous f := by unfold f; fun_prop
  have hi : IntegrableOn f (Ioc 0 h) volume := (hf.intervalIntegrable 0 h).1
  have hn : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) h)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact mul_nonneg (Real.exp_pos _).le hx.1.le
  change (∫⁻ x in Ioc 0 h, ENNReal.ofReal (f x)) = _
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn, ← intervalIntegral.integral_of_le hh]
  have hder (x : ℝ) : HasDerivAt (fun x : ℝ => -(x+1)*Real.exp (-x)) (f x) x := by
    convert ((hasDerivAt_id x).add_const 1).neg.mul
      ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).neg) using 1
    · funext y
      simp [Function.comp_def, Pi.mul_apply, Pi.neg_apply, id]
    · simp [f, Function.comp_def, id]
      ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hder x) (hf.intervalIntegrable 0 h)]
  congr 1
  simp
  ring

theorem radial_total_mass : radialLaw univ = 1 := by
  have hu : (⋃ h : ℝ, Iio h) = univ := by
    ext x
    simp only [mem_iUnion, mem_Iio, mem_univ, iff_true]
    exact ⟨x+1, by linarith⟩
  have hs : Monotone (fun h : ℝ => Iio h) := fun _ _ hab _ hx => lt_of_lt_of_le hx hab
  have hm := tendsto_measure_iUnion_atTop (μ := radialLaw) hs
  rw [hu] at hm
  have he : Tendsto (fun x : ℝ => Real.exp (-x)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have ht : Tendsto (fun x : ℝ => ENNReal.ofReal (1-Real.exp (-x))) atTop (𝓝 1) := by
    have hh : Tendsto (fun x : ℝ => 1-Real.exp (-x)) atTop (𝓝 (1:ℝ)) := by
      have hc : Tendsto (fun _ : ℝ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
      simpa using hc.sub he
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto (1 : ℝ)).comp hh
  have hEq : ∀ᶠ x : ℝ in atTop, ENNReal.ofReal (1-Real.exp (-x)) = radialLaw (Iio x) :=
    (eventually_ge_atTop 0).mono (fun _ hx => (radial_low_mass hx).symm)
  exact tendsto_nhds_unique hm (ht.congr' hEq)

theorem radial_seed_conditional_mean {h : ℝ} (hh : 0 < h) :
    ((∫⁻ x in Iio h, ENNReal.ofReal x ∂radialLaw).toReal / (radialLaw (Iio h)).toReal) =
      1 - h / (Real.exp h - 1) := by
  have hp : 1 < Real.exp h := by simpa using Real.exp_lt_exp.mpr hh
  have hq : Real.exp (-h) < 1 := by
    simpa using Real.exp_lt_exp.mpr (neg_neg_of_pos hh)
  have hnum : 0 ≤ 1 - (h+1)*Real.exp (-h) := by
    rw [sub_nonneg, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos h)]
    simpa [add_comm] using Real.add_one_le_exp h
  rw [radial_low_moment hh.le, radial_low_mass hh.le,
    ENNReal.toReal_ofReal hnum, ENNReal.toReal_ofReal (sub_nonneg.mpr hq.le), Real.exp_neg]
  rw [inv_eq_one_div]
  have h0 : Real.exp h ≠ 0 := Real.exp_ne_zero h
  have h1 : Real.exp h - 1 ≠ 0 := sub_ne_zero.mpr hp.ne.symm
  field_simp
  ring

private theorem univ_iUnion_Iio : (⋃ h : ℝ, Iio h) = univ := by
  ext x
  simp only [mem_iUnion, mem_Iio, mem_univ, iff_true]
  exact ⟨x+1, by linarith⟩

theorem radial_total_moment :
    (∫⁻ x, ENNReal.ofReal x ∂radialLaw) = 1 := by
  let μ : Measure ℝ := radialLaw.withDensity ENNReal.ofReal
  have hs : Monotone (fun h : ℝ => Iio h) := fun _ _ hab _ hx => lt_of_lt_of_le hx hab
  have hm := tendsto_measure_iUnion_atTop (μ := μ) hs
  rw [univ_iUnion_Iio] at hm
  have he : Tendsto (fun x : ℝ => Real.exp (-x)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hxe : Tendsto (fun x : ℝ => x*Real.exp (-x)) atTop (𝓝 0) := by
    simpa only [pow_one] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have ht : Tendsto (fun x : ℝ => ENNReal.ofReal (1-(x+1)*Real.exp (-x))) atTop (𝓝 1) := by
    have hsum : Tendsto (fun x : ℝ => (x+1)*Real.exp (-x)) atTop (𝓝 0) := by
      simpa only [add_mul, one_mul, add_zero] using hxe.add he
    have hc : Tendsto (fun _ : ℝ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have hreal : Tendsto (fun x : ℝ => 1-(x+1)*Real.exp (-x)) atTop (𝓝 (1:ℝ)) := by
      simpa only [sub_zero] using hc.sub hsum
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto (1 : ℝ)).comp hreal
  have hEq : ∀ᶠ x : ℝ in atTop, ENNReal.ofReal (1-(x+1)*Real.exp (-x)) = μ (Iio x) :=
    (eventually_ge_atTop 0).mono (fun x hx => by
      change _ = radialLaw.withDensity ENNReal.ofReal (Iio x)
      rw [withDensity_apply _ measurableSet_Iio, radial_low_moment hx])
  have heq := tendsto_nhds_unique hm (ht.congr' hEq)
  simpa [μ, withDensity_apply] using heq

noncomputable def radialSeed (h : ℝ) : Measure ℝ :=
  (ENNReal.ofReal (1 - Real.exp (-h)))⁻¹ • radialLaw.restrict (Iio h)

private theorem radial_low_weight_nonzero {h : ℝ} (hh : 0 < h) :
    ENNReal.ofReal (1 - Real.exp (-h)) ≠ 0 := by
  apply ne_of_gt
  rw [ENNReal.ofReal_pos, sub_pos]
  simpa using Real.exp_lt_exp.mpr (neg_neg_of_pos hh)

theorem radialSeed_total_mass {h : ℝ} (hh : 0 < h) : radialSeed h univ = 1 := by
  rw [radialSeed, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ, radial_low_mass hh.le,
    mul_comm]
  exact ENNReal.mul_inv_cancel (radial_low_weight_nonzero hh) ENNReal.ofReal_ne_top

theorem radial_renewal_split {h : ℝ} (hh : 0 < h) :
    radialLaw = ENNReal.ofReal (1 - Real.exp (-h)) • radialSeed h +
      ENNReal.ofReal (Real.exp (-h)) • (radialLaw.map (fun x => x+h)) := by
  rw [radial_shift_tail h hh.le, radialSeed, smul_smul,
    ENNReal.mul_inv_cancel (radial_low_weight_nonzero hh) ENNReal.ofReal_ne_top, one_smul]
  rw [← compl_Iio]
  exact (Measure.restrict_add_restrict_compl measurableSet_Iio).symm

end WernerThreshold

