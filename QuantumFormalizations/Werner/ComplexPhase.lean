module

public import QuantumFormalizations.Werner.ComplexPolar
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Tactic

@[expose] public section

noncomputable section


namespace WernerThreshold

open MeasureTheory Set
open scoped ENNReal

noncomputable def phase (z : ℂ) : ℂ := z / (‖z‖ : ℂ)

theorem measurable_phase : Measurable phase := by unfold phase; fun_prop

private theorem norm_rotate (u : ℂ) (hu : ‖u‖ = 1) (z : ℂ) : ‖u*z‖ = ‖z‖ := by
  rw [norm_mul, hu, one_mul]

private noncomputable def rotateIsometry (u : ℂ) (hu : ‖u‖ = 1) : ℂ ≃ₗᵢ[ℝ] ℂ where
  toFun z := u*z
  invFun z := u⁻¹*z
  left_inv z := by
    have h : u ≠ 0 := by intro hz; simpa [hz] using hu
    change u⁻¹*(u*z) = z
    rw [← mul_assoc, inv_mul_cancel₀ h, one_mul]
  right_inv z := by
    have h : u ≠ 0 := by intro hz; simpa [hz] using hu
    change u*(u⁻¹*z) = z
    rw [← mul_assoc, mul_inv_cancel₀ h, one_mul]
  map_add' := mul_add u
  map_smul' r z := by simp [Complex.real_smul]; ring
  norm_map' := norm_rotate u hu

theorem complexGaussian_rotate (u : ℂ) (hu : ‖u‖ = 1) :
    complexGaussian.map (fun z => u*z) = complexGaussian := by
  have hp : MeasurePreserving (fun z => u*z) (volume : Measure ℂ) volume :=
    (rotateIsometry u hu).measurePreserving
  ext s hs
  rw [Measure.map_apply hp.measurable hs, complexGaussian,
    withDensity_apply _ hs, withDensity_apply _ (hp.measurable hs),
    ← lintegral_indicator hs, ← lintegral_indicator (hp.measurable hs)]
  have hg : Measurable gaussianDensity := by unfold gaussianDensity; fun_prop
  rw [← hp.lintegral_comp (hg.indicator hs)]
  apply lintegral_congr
  intro z
  by_cases hz : u*z ∈ s
  · have hz' : z ∈ (fun z => u*z) ⁻¹' s := hz
    rw [indicator_of_mem hz', indicator_of_mem hz]
    simp only [gaussianDensity, norm_rotate u hu z]
  · have hz' : z ∉ (fun z => u*z) ⁻¹' s := hz
    rw [indicator_of_notMem hz', indicator_of_notMem hz]

noncomputable def phaseLaw : Measure ℂ := complexGaussian.map phase

theorem phaseLaw_rotate (u : ℂ) (hu : ‖u‖ = 1) :
    MeasurePreserving (fun z => u*z) phaseLaw phaseLaw := by
  have huM : Measurable (fun z : ℂ => u*z) := by fun_prop
  refine ⟨huM, ?_⟩
  unfold phaseLaw
  rw [Measure.map_map huM measurable_phase]
  have heq : (fun z : ℂ => u*z) ∘ phase = phase ∘ (fun z : ℂ => u*z) := by
    funext z
    simp only [Function.comp_def, phase, norm_rotate u hu, mul_div_assoc]
  rw [heq, ← Measure.map_map measurable_phase huM, complexGaussian_rotate u hu]

end WernerThreshold

