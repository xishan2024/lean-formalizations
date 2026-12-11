module

public import QuantumFormalizations.Werner.PolarRenewal
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Tactic

/-! Exact polar factorization of a standard complex Gaussian coordinate. -/

@[expose] public section

noncomputable section

namespace WernerThreshold

open MeasureTheory Set
open scoped ENNReal

noncomputable def gaussianDensity (z : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (- ‖z‖^2) / Real.pi)

noncomputable def complexGaussian : Measure ℂ := volume.withDensity gaussianDensity

noncomputable def radiusDensity (r : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (2*r*Real.exp (-r^2))

noncomputable def radiusLaw : Measure ℝ :=
  (volume.restrict (Ioi (0:ℝ))).withDensity radiusDensity

noncomputable def angleNormalizer : ℝ≥0∞ := ENNReal.ofReal (1/(2*Real.pi))

noncomputable def angleLaw : Measure ℝ :=
  angleNormalizer • volume.restrict (Ioo (-Real.pi) Real.pi)

theorem measurable_radiusDensity : Measurable radiusDensity := by unfold radiusDensity; fun_prop

instance : SigmaFinite radiusLaw := by
  unfold radiusLaw radiusDensity
  infer_instance

instance : IsFiniteMeasure angleLaw := by
  constructor
  rw [angleLaw, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)

theorem measurable_polar : Measurable (Complex.polarCoord : ℂ → ℝ × ℝ) := by
  have heq : (Complex.polarCoord : ℂ → ℝ × ℝ) = fun z => (‖z‖, Complex.arg z) :=
    funext Complex.polarCoord_apply
  rw [heq]
  exact measurable_norm.prodMk Complex.measurable_arg

private theorem polar_density_factor (z : ℝ × ℝ) (hr : 0 ≤ z.1) :
    ENNReal.ofReal z.1 * gaussianDensity (Complex.polarCoord.symm z) =
      radiusDensity z.1 * angleNormalizer := by
  have hp := Real.pi_pos
  unfold gaussianDensity radiusDensity angleNormalizer
  rw [Complex.norm_polarCoord_symm, abs_of_nonneg hr]
  rw [← ENNReal.ofReal_mul hr, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp <;> ring

theorem complexGaussian_polar :
    complexGaussian.map (Complex.polarCoord : ℂ → ℝ × ℝ) = radiusLaw.prod angleLaw := by
  refine (Measure.prod_eq fun s t hs ht => ?_).symm
  rw [Measure.map_apply measurable_polar (hs.prod ht), complexGaussian,
    withDensity_apply _ (measurable_polar (hs.prod ht))]
  rw [← lintegral_indicator (measurable_polar (hs.prod ht)),
    ← Complex.lintegral_comp_polarCoord_symm]
  let D := Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi
  have hd : MeasurableSet D := measurableSet_Ioi.prod measurableSet_Ioo
  have hswap (p : ℝ × ℝ) (hp : p ∈ D) :
      ENNReal.ofReal p.1 •
        ((Complex.polarCoord : ℂ → ℝ × ℝ) ⁻¹' (s ×ˢ t)).indicator gaussianDensity
          (Complex.polarCoord.symm p) =
        (s ×ˢ t).indicator (fun z => radiusDensity z.1 * angleNormalizer) p := by
    have hp' : p ∈ Complex.polarCoord.target := by rwa [Complex.polarCoord_target]
    have hpi := Complex.polarCoord.right_inv hp'
    have heqmem : Complex.polarCoord.symm p ∈
        (Complex.polarCoord : ℂ → ℝ × ℝ) ⁻¹' (s ×ˢ t) ↔ p ∈ s ×ˢ t := by
      change Complex.polarCoord (Complex.polarCoord.symm p) ∈ s ×ˢ t ↔ _
      rw [hpi]
    by_cases hh : p ∈ s ×ˢ t
    · rw [Set.indicator_of_mem (heqmem.mpr hh), Set.indicator_of_mem hh]
      exact polar_density_factor p hp.1.le
    · rw [Set.indicator_of_notMem (fun h => hh (heqmem.mp h)), Set.indicator_of_notMem hh]
      simp
  have hcongr := setLIntegral_congr_fun (μ := (volume : Measure (ℝ × ℝ))) hd hswap
  rw [show polarCoord.target = D from rfl, hcongr, lintegral_indicator (hs.prod ht),
    Measure.restrict_restrict (hs.prod ht)]
  rw [show (s ×ˢ t) ∩ D = (s ∩ Ioi (0:ℝ)) ×ˢ (t ∩ Ioo (-Real.pi) Real.pi) by
    exact Set.prod_inter_prod]
  rw [Measure.volume_eq_prod]
  have hm : Measurable (fun a : ℝ × ℝ => radiusDensity a.1 * angleNormalizer) :=
    (measurable_radiusDensity.comp measurable_fst).mul measurable_const
  rw [setLIntegral_prod (fun a : ℝ × ℝ => radiusDensity a.1 * angleNormalizer) hm.aemeasurable]
  simp only [lintegral_const, Measure.restrict_apply_univ, mul_assoc, radiusLaw, angleLaw,
    withDensity_apply _ hs, Measure.restrict_restrict hs, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply ht]
  rw [lintegral_mul_const _ measurable_radiusDensity]

private theorem square_inj_pos : InjOn (fun r : ℝ => r^2) (Ioi 0) := by
  intro x hx y hy he
  have hx' : 0 < x := hx
  have hy' : 0 < y := hy
  change x^2 = y^2 at he
  have hm : (x-y)*(x+y) = 0 := by nlinarith
  rcases mul_eq_zero.mp hm with hn | hn
  · linarith
  · linarith

private theorem square_image_pos (s : Set ℝ) :
    (fun r : ℝ => r^2) '' ((fun r : ℝ => r^2) ⁻¹' s ∩ Ioi 0) = s ∩ Ioi 0 := by
  ext x
  constructor
  · rintro ⟨r, ⟨hr, hp⟩, rfl⟩
    exact ⟨hr, (show 0 < r^2 from pow_pos (show 0 < r from hp) 2)⟩
  · rintro ⟨hx, hp⟩
    have hp' : 0 < x := hp
    have hs := Real.sq_sqrt hp'.le
    exact ⟨Real.sqrt x, ⟨by change Real.sqrt x ^ 2 ∈ s; rwa [hs], Real.sqrt_pos.2 hp'⟩, hs⟩

/-- Squaring the Jacobian-weighted positive radius gives the exponential law. -/
theorem radiusLaw_square :
    radiusLaw.map (fun r : ℝ => r^2) = radialLaw := by
  have hm : Measurable (fun r : ℝ => r^2) := by fun_prop
  ext s hs
  rw [Measure.map_apply hm hs, radiusLaw, withDensity_apply _ (hm hs),
    Measure.restrict_restrict (hm hs), radialLaw, withDensity_apply _ hs]
  have heq : (∫⁻ x in s, radialDensity x) = ∫⁻ x in s ∩ Ioi (0:ℝ), ENNReal.ofReal (Real.exp (-x)) := by
    change ∫⁻ x in s, (Ici (0:ℝ)).indicator (fun x => ENNReal.ofReal (Real.exp (-x))) x = _
    rw [lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici, Set.inter_comm]
    have he : (s ∩ Ici (0:ℝ) : Set ℝ) =ᵐ[(volume : Measure ℝ)] (s ∩ Ioi (0:ℝ) : Set ℝ) :=
      Filter.EventuallyEqSet.inter (Filter.EventuallyEq.rfl : s =ᵐ[(volume : Measure ℝ)] s) Ioi_ae_eq_Ici.symm
    rw [Measure.restrict_congr_set he]
  rw [heq, ← square_image_pos s]
  let A := (fun r : ℝ => r^2) ⁻¹' s ∩ Ioi 0
  have hder (x : ℝ) : HasDerivAt (fun r : ℝ => r^2) (2*x) x := by
    convert (hasDerivAt_id x).pow 2 using 1 <;> simp [pow_two, Pi.mul_def, id]
  have hJ := lintegral_image_eq_lintegral_abs_det_fderiv_mul (μ := volume)
    (f := fun x : ℝ => x^2) (f' := fun x =>
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (2*x))) (s := A)
    ((hm hs).inter measurableSet_Ioi) (fun x _ => (hder x).hasFDerivAt.hasFDerivWithinAt)
    (square_inj_pos.mono Set.inter_subset_right) (fun x => ENNReal.ofReal (Real.exp (-x)))
  rw [hJ]
  refine setLIntegral_congr_fun ((hm hs).inter measurableSet_Ioi) ?_
  intro x hx
  have hx' : 0 ≤ 2*x := by have hh : 0 < x := hx.2; linarith
  change radiusDensity x = ENNReal.ofReal |(ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (2*x)).det| * ENNReal.ofReal (Real.exp (-(x^2)))
  rw [radiusDensity, ContinuousLinearMap.det_smulRight, ContinuousLinearMap.one_apply, one_mul, abs_of_nonneg hx',
    ← ENNReal.ofReal_mul hx']

/-- Squared norm and argument are independent; the squared norm has exact
unit-rate exponential law and the argument has normalized flat measure. -/
theorem complexGaussian_polar_squared :
    complexGaussian.map (fun z : ℂ => (Complex.normSq z, Complex.arg z)) =
      radialLaw.prod angleLaw := by
  have hm : Measurable (fun x : ℝ => x^2) := by fun_prop
  have hp := Measure.map_prod_map radiusLaw angleLaw hm (measurable_id : Measurable (id : ℝ → ℝ))
  rw [Measure.map_id, radiusLaw_square] at hp
  rw [hp, ← complexGaussian_polar, Measure.map_map (hm.prodMap measurable_id) measurable_polar]
  congr 1
  funext z
  rw [Function.comp_apply, Complex.polarCoord_apply]
  simp [Complex.sq_norm]

theorem angleLaw_total_mass : angleLaw univ = 1 := by
  rw [angleLaw, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Ioo,
    angleNormalizer, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
  congr 1
  have hp := Real.pi_pos
  field_simp
  ring

instance : IsProbabilityMeasure angleLaw := ⟨angleLaw_total_mass⟩

theorem complexGaussian_squared_coordinate :
    complexGaussian.map Complex.normSq = radialLaw := by
  have hm : Measurable (fun z : ℂ => (Complex.normSq z, Complex.arg z)) := by
    have hr : Measurable (fun z : ℂ => ‖z‖^2) := by fun_prop
    simpa [Complex.sq_norm] using hr.prodMk Complex.measurable_arg
  have hc : Complex.normSq = Prod.fst ∘ (fun z : ℂ => (Complex.normSq z, Complex.arg z)) := rfl
  rw [hc, ← Measure.map_map measurable_fst hm, complexGaussian_polar_squared]
  ext s hs
  rw [Measure.map_apply measurable_fst hs,
    show Prod.fst ⁻¹' s = s ×ˢ (univ : Set ℝ) by ext; simp]
  rw [Measure.prod_prod, angleLaw_total_mass, mul_one]

theorem complexGaussian_total_mass : complexGaussian univ = 1 := by
  have hm : Measurable Complex.normSq := by
    have hr : Measurable (fun z : ℂ => ‖z‖^2) := by fun_prop
    simpa [Complex.sq_norm] using hr
  have h := congrArg (fun μ : Measure ℝ => μ univ) complexGaussian_squared_coordinate
  change (complexGaussian.map Complex.normSq) univ = radialLaw univ at h
  rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ, radial_total_mass] at h
  exact h

instance : IsProbabilityMeasure complexGaussian := ⟨complexGaussian_total_mass⟩

/-- Measurable coordinatewise maps commute with finite independent products. -/
theorem map_pi_coordinatewise {L A B : Type*} [Fintype L]
    [MeasurableSpace A] [MeasurableSpace B] (μ : Measure A) [SigmaFinite μ]
    (ν : Measure B) [SigmaFinite ν] (f : A → B) (hf : Measurable f)
    (h : μ.map f = ν) :
    (Measure.pi (fun _ : L => μ)).map (fun x : L → A => fun a => f (x a)) =
      Measure.pi (fun _ : L => ν) := by
  have hm : Measurable (fun x : L → A => fun a => f (x a)) := by fun_prop
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have he :
      (fun x : L → A => fun a => f (x a)) ⁻¹' (univ.pi s) =
      univ.pi (fun a => f ⁻¹' s a) := by
    ext x
    simp [Set.mem_pi]
  rw [he, Measure.pi_pi]
  simp_rw [← h, Measure.map_apply hf (hs _)]

/-- Squared coordinates of the standard Gaussian vector are independent
unit-rate exponentials. No fixed local dimension is singled out. -/
theorem complexGaussian_product_squared {L : Type*} [Fintype L] :
    (Measure.pi (fun _ : L => complexGaussian)).map
      (fun z : L → ℂ => fun i => Complex.normSq (z i)) =
      Measure.pi (fun _ : L => radialLaw) := by
  have hm : Measurable Complex.normSq := by
    have hr : Measurable (fun z : ℂ => ‖z‖^2) := by fun_prop
    simpa [Complex.sq_norm] using hr
  exact map_pi_coordinatewise complexGaussian radialLaw _ hm complexGaussian_squared_coordinate

/-- Full finite product of polar coordinates, with independence across factors. -/
theorem complexGaussian_product_polar {L : Type*} [Fintype L] :
    (Measure.pi (fun _ : L => complexGaussian)).map
      (fun z : L → ℂ => fun i => (Complex.normSq (z i), Complex.arg (z i))) =
      Measure.pi (fun _ : L => radialLaw.prod angleLaw) := by
  have hr : Measurable (fun z : ℂ => ‖z‖^2) := by fun_prop
  have hm : Measurable (fun z : ℂ => (Complex.normSq z, Complex.arg z)) := by
    simpa [Complex.sq_norm] using hr.prodMk Complex.measurable_arg
  exact map_pi_coordinatewise complexGaussian (radialLaw.prod angleLaw) _
    hm complexGaussian_polar_squared

end WernerThreshold

