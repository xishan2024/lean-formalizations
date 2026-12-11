module

public import QuantumFormalizations.Werner.ComplexPhase
public import Mathlib.Tactic

@[expose] public section

noncomputable section


namespace WernerThreshold
open MeasureTheory Set
open scoped ENNReal

private theorem complexGaussian_zero : complexGaussian {0} = 0 :=
  (withDensity_absolutelyContinuous volume gaussianDensity) (measure_singleton 0)

theorem complexGaussian_ae_ne_zero : ∀ᵐ z ∂complexGaussian, z ≠ (0:ℂ) := by
  rw [ae_iff]
  simpa using complexGaussian_zero

private theorem phase_eq_angle {z : ℂ} (hz : z ≠ 0) :
    phase z = Complex.exp (z.arg * Complex.I) := by
  have hn : (↑‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
  apply (div_eq_iff hn).2
  simpa only [mul_comm (Complex.exp _) _] using (Complex.norm_mul_exp_arg_mul_I z).symm

noncomputable def anglePhase (θ : ℝ) : ℂ := Complex.exp (θ * Complex.I)

private theorem measurable_anglePhase : Measurable anglePhase := by unfold anglePhase; fun_prop

private theorem measurable_normSq : Measurable Complex.normSq := by
  have hm : Measurable (fun z : ℂ => ‖z‖^2) := by fun_prop
  simpa [Complex.sq_norm] using hm

private theorem phaseLaw_angle :
    phaseLaw = angleLaw.map anglePhase := by
  have hj := measurable_normSq.prodMk Complex.measurable_arg
  have hf : Measurable (anglePhase ∘ (Prod.snd : ℝ × ℝ → ℝ)) :=
    measurable_anglePhase.comp measurable_snd
  have heq : (phase : ℂ → ℂ) =ᵐ[complexGaussian]
      (fun z : ℂ => anglePhase ((Complex.normSq z, z.arg).2)) :=
    complexGaussian_ae_ne_zero.mono (fun _ hz => phase_eq_angle hz)
  rw [phaseLaw, Measure.map_congr heq]
  change complexGaussian.map ((anglePhase ∘ Prod.snd) ∘ (fun z : ℂ => (Complex.normSq z,z.arg))) = _
  rw [← Measure.map_map hf hj, complexGaussian_polar_squared,
    ← Measure.map_map measurable_anglePhase measurable_snd]
  congr 1
  ext s hs
  rw [Measure.map_apply measurable_snd hs,
    show Prod.snd ⁻¹' s = (univ : Set ℝ) ×ˢ s by ext; simp, Measure.prod_prod,
    radial_total_mass, one_mul]

instance : IsProbabilityMeasure phaseLaw := by
  constructor
  rw [phaseLaw, Measure.map_apply measurable_phase MeasurableSet.univ, preimage_univ, measure_univ]

theorem complexGaussian_polar_phase :
    complexGaussian.map (fun z : ℂ => (Complex.normSq z, phase z)) =
      radialLaw.prod phaseLaw := by
  have hj := measurable_normSq.prodMk Complex.measurable_arg
  have hmap := Measure.map_prod_map radialLaw angleLaw
    (measurable_id : Measurable (id : ℝ → ℝ)) measurable_anglePhase
  rw [Measure.map_id, ← phaseLaw_angle, ← complexGaussian_polar_squared,
    Measure.map_map (measurable_id.prodMap measurable_anglePhase) hj] at hmap
  rw [hmap]
  refine Measure.map_congr (complexGaussian_ae_ne_zero.mono (fun z hz => ?_))
  exact Prod.ext rfl (phase_eq_angle hz)

/-- Reconstruct a complex coordinate from squared radius and unit phase. -/
noncomputable def recover (p : ℝ × ℂ) : ℂ := (Real.sqrt p.1 : ℂ) * p.2

theorem measurable_recover : Measurable recover := by unfold recover; fun_prop

theorem recover_norm_phase (z : ℂ) : recover (Complex.normSq z, phase z) = z := by
  by_cases hz : z = 0
  · subst z
    simp [recover, phase]
  have hn : (↑‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
  simp only [recover, ← Complex.sq_norm, Real.sqrt_sq (norm_nonneg z), phase]
  field_simp

theorem recover_radial_phase :
    (radialLaw.prod phaseLaw).map recover = complexGaussian := by
  rw [← complexGaussian_polar_phase, Measure.map_map measurable_recover
    (measurable_normSq.prodMk measurable_phase)]
  have heq : recover ∘ (fun z : ℂ => (Complex.normSq z,phase z)) = id :=
    funext recover_norm_phase
  rw [heq, Measure.map_id]

end WernerThreshold

