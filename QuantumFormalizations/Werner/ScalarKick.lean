module

public import QuantumFormalizations.Werner.JointPhase
public import QuantumFormalizations.Werner.GaussianKick

@[expose] public section

noncomputable section


namespace WernerThreshold

open MeasureTheory Set
open scoped ENNReal ComplexConjugate

noncomputable def scalarKick (h ε : ℝ) (z : ℂ) : ℂ :=
  z + (ε : ℂ) * kickCoefficient h z

theorem measurable_scalarKick (h ε : ℝ) : Measurable (scalarKick h ε) := by
  unfold scalarKick kickCoefficient
  fun_prop

noncomputable def rotorBase (h ε r : ℝ) : ℂ :=
  1 + Complex.I * ((ε * Real.sqrt h / Real.sqrt r : ℝ) : ℂ)

noncomputable def rotor (h ε r : ℝ) : ℂ := phase (rotorBase h ε r)

private theorem rotorBase_ne_zero (h ε r : ℝ) : rotorBase h ε r ≠ 0 := by
  intro hz
  have h := congrArg Complex.re hz
  simpa [rotorBase] using h

theorem rotor_norm (h ε r : ℝ) : ‖rotor h ε r‖ = 1 := by
  unfold rotor phase
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  exact div_self (norm_ne_zero_iff.mpr (rotorBase_ne_zero _ _ _))

private theorem measurable_rotor (h ε : ℝ) : Measurable (rotor h ε) := by
  unfold rotor rotorBase
  apply measurable_phase.comp
  fun_prop

private theorem phase_mul (u z : ℂ) : phase (u*z) = phase u * phase z := by
  simp [phase, norm_mul, div_mul_div_comm]

private theorem scalarKick_factor (h ε : ℝ) (z : ℂ) :
    scalarKick h ε z = rotorBase h ε (Complex.normSq z) * z := by
  simp only [scalarKick, rotorBase, kickCoefficient, ← Complex.sq_norm,
    Real.sqrt_sq (norm_nonneg z), Complex.ofReal_div, Complex.ofReal_mul]
  ring

private theorem scalarKick_energy (h : ℝ) (hh : 0 ≤ h) (ε : ℝ) (hε : ε^2 = 1)
    (z : ℂ) (hz : z ≠ 0) :
    Complex.normSq (scalarKick h ε z) = Complex.normSq z + h := by
  unfold scalarKick
  have hcross : (z * conj ((ε : ℂ)*kickCoefficient h z)).re = 0 := by
    simp only [map_mul, Complex.conj_ofReal,
      show z*((ε:ℂ)*conj (kickCoefficient h z)) =
        (ε:ℂ)*(z*conj (kickCoefficient h z)) by ring]
    rw [show (((ε:ℂ)*(z*conj (kickCoefficient h z))).re) =
      ε * (z*conj (kickCoefficient h z)).re by simp [Complex.mul_re],
      kickCoefficient_cross_re, mul_zero]
  rw [Complex.normSq_add, Complex.normSq_mul, Complex.normSq_ofReal,
    ← pow_two, hε, one_mul, kickCoefficient_normSq h hh z hz, hcross, mul_zero, add_zero]

private theorem joint_meas : Measurable (fun z : ℂ => (Complex.normSq z, phase z)) := by
  have hm : Measurable (fun z : ℂ => ‖z‖^2) := by fun_prop
  simpa [Complex.sq_norm] using hm.prodMk measurable_phase

private theorem recovered_tail (h : ℝ) :
    ((radialLaw.restrict (Ici h)).prod phaseLaw).map recover =
      complexGaussian.restrict {z | h ≤ Complex.normSq z} := by
  rw [Measure.restrict_prod_eq_prod_univ, ← complexGaussian_polar_phase,
    Measure.restrict_map joint_meas (measurableSet_Ici.prod MeasurableSet.univ),
    Measure.map_map measurable_recover joint_meas]
  have heq : recover ∘ (fun z : ℂ => (Complex.normSq z,phase z)) = id :=
    funext recover_norm_phase
  rw [heq, Measure.map_id]
  congr 1
  ext z
  simp

/-- The actual single complex-coordinate signed update gives the Gaussian
upper-tail measure, not just the correct radial or second moment. -/
theorem scalarKick_gaussian_tail (h : ℝ) (hh : 0 ≤ h) (ε : ℝ) (hε : ε^2 = 1) :
    ENNReal.ofReal (Real.exp (-h)) • complexGaussian.map (scalarKick h ε) =
      complexGaussian.restrict {z | h ≤ Complex.normSq z} := by
  let bump (p : ℝ × ℂ) := (p.1+h, rotor h ε p.1 * p.2)
  have hb : Measurable bump := by
    unfold bump
    exact (measurable_fst.add_const h).prodMk
      (((measurable_rotor h ε).comp measurable_fst).mul measurable_snd)
  have hp := polar_product_shift_tail phaseLaw h hh
    (fun r z => rotor h ε r * z)
    (((measurable_rotor h ε).comp measurable_fst).mul measurable_snd)
    (fun r => phaseLaw_rotate _ (rotor_norm h ε r))
  change ENNReal.ofReal (Real.exp (-h)) • (radialLaw.prod phaseLaw).map bump = _ at hp
  have hsign : scalarKick h ε =ᵐ[complexGaussian]
      ((recover ∘ bump) ∘ (fun z : ℂ => (Complex.normSq z,phase z))) := by
    filter_upwards [complexGaussian_ae_ne_zero] with z hz
    have he : (Complex.normSq (scalarKick h ε z), phase (scalarKick h ε z)) =
        bump (Complex.normSq z,phase z) := by
      apply Prod.ext
      · exact scalarKick_energy h hh ε hε z hz
      · change phase (scalarKick h ε z) = rotor h ε (Complex.normSq z) * phase z
        rw [scalarKick_factor, phase_mul, rotor]
    change scalarKick h ε z = recover (bump (Complex.normSq z, phase z))
    rw [← he, recover_norm_phase]
  rw [Measure.map_congr hsign, ← Measure.map_map (measurable_recover.comp hb) joint_meas,
    complexGaussian_polar_phase, ← Measure.map_map measurable_recover hb,
    ← Measure.map_smul _ measurable_recover.aemeasurable, hp, recovered_tail]

end WernerThreshold

