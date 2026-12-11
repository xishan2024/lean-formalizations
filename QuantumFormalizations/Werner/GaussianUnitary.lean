module

public import QuantumFormalizations.Werner.ComplexPolar
public import QuantumFormalizations.Werner.ProductDensity
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Tactic

@[expose] public section

noncomputable section


namespace WernerThreshold
open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal BigOperators

abbrev CSpace (d : ℕ) := EuclideanSpace ℂ (Fin d)

local instance (d : ℕ) : MeasurableSpace (CSpace d) := borel _
local instance (d : ℕ) : BorelSpace (CSpace d) := ⟨rfl⟩

private theorem real_isometry_preserves_haar {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsAddHaarMeasure μ]
    (f : E ≃ₗᵢ[ℝ] E) : μ.map f = μ := by
  let b := stdOrthonormalBasis ℝ E
  have hs : μ = μ b.toBasis.parallelepiped • (volume : Measure E) := by
    rw [← b.addHaar_eq_volume]
    rw [Module.Basis.addHaar_def]
    exact addHaarMeasure_unique μ b.toBasis.parallelepiped
  conv_lhs => rw [hs, Measure.map_smul _ f.continuous.measurable.aemeasurable, f.measurePreserving.map_eq]
  exact hs.symm

noncomputable def gaussianCartesian (d : ℕ) :
    CSpace d ≃L[ℝ] (Fin d → ℂ) := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℂ)

noncomputable def gaussianIsometryMap {d : ℕ} (f : CSpace d ≃ₗᵢ[ℝ] CSpace d) :
    (Fin d → ℂ) → (Fin d → ℂ) := gaussianCartesian d ∘ f ∘ (gaussianCartesian d).symm

theorem gaussianIsometryMap_measurable {d : ℕ} (f : CSpace d ≃ₗᵢ[ℝ] CSpace d) :
    Measurable (gaussianIsometryMap f) :=
  (gaussianCartesian d).continuous.measurable.comp (f.continuous.measurable.comp
    (gaussianCartesian d).symm.continuous.measurable)

private theorem cartesian_volume_preserving {d : ℕ} (f : CSpace d ≃ₗᵢ[ℝ] CSpace d) :
    MeasurePreserving (gaussianIsometryMap f) (volume : Measure (Fin d → ℂ)) volume := by
  let e := gaussianCartesian d
  let μ : Measure (CSpace d) := (volume : Measure (Fin d → ℂ)).map e.symm
  letI : IsAddHaarMeasure μ := e.symm.isAddHaarMeasure_map _
  have hμ := real_isometry_preserves_haar μ f
  refine ⟨gaussianIsometryMap_measurable f, ?_⟩
  change (volume : Measure (Fin d → ℂ)).map (e ∘ f ∘ e.symm) = _
  rw [← Measure.map_map e.continuous.measurable (f.continuous.measurable.comp e.symm.continuous.measurable),
    ← Measure.map_map f.continuous.measurable e.symm.continuous.measurable]
  change (μ.map f).map e = _
  rw [hμ]
  unfold μ
  rw [Measure.map_map e.continuous.measurable e.symm.continuous.measurable]
  have he : e ∘ e.symm = id := funext e.apply_symm_apply
  rw [he, Measure.map_id]

noncomputable def standardGaussian (d : ℕ) : Measure (Fin d → ℂ) :=
  Measure.pi (fun _ => complexGaussian)

noncomputable def vectorDensity {d : ℕ} (z : Fin d → ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-∑ i, ‖z i‖^2) / (Real.pi)^d)

private theorem gaussian_product_density {d : ℕ} (z : Fin d → ℂ) :
    (∏ i, gaussianDensity (z i)) = vectorDensity z := by
  unfold gaussianDensity vectorDensity
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => div_nonneg (Real.exp_nonneg _) Real.pi_pos.le)]
  congr 1
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← Real.exp_sum, ← Finset.sum_neg_distrib]

theorem standardGaussian_density {d : ℕ} :
    standardGaussian d = volume.withDensity vectorDensity := by
  have hm : Measurable gaussianDensity := by unfold gaussianDensity; fun_prop
  have hp := @pi_fin_withDensity ℂ _ _ d (fun _ => (volume : Measure ℂ))
    (fun _ => inferInstance) (fun _ => gaussianDensity)
    (fun _ => inferInstanceAs (SigmaFinite complexGaussian)) (fun _ => hm)
  change (volume : Measure (Fin d → ℂ)).withDensity
    (fun z => ∏ i, gaussianDensity (z i)) = standardGaussian d at hp
  simp_rw [gaussian_product_density] at hp
  exact hp.symm

theorem standardGaussian_isometry {d : ℕ} (f : CSpace d ≃ₗᵢ[ℝ] CSpace d) :
    (standardGaussian d).map (gaussianIsometryMap f) = standardGaussian d := by
  have hp := cartesian_volume_preserving f
  ext s hs
  rw [Measure.map_apply hp.measurable hs, standardGaussian_density, withDensity_apply _ hs,
    withDensity_apply _ (hp.measurable hs), ← lintegral_indicator hs,
    ← lintegral_indicator (hp.measurable hs)]
  have hm : Measurable (vectorDensity : (Fin d → ℂ) → ℝ≥0∞) := by
    unfold vectorDensity; fun_prop
  rw [← hp.lintegral_comp (hm.indicator hs)]
  apply lintegral_congr
  intro z
  by_cases hz : gaussianIsometryMap f z ∈ s
  · have hz' : z ∈ gaussianIsometryMap f ⁻¹' s := hz
    rw [indicator_of_mem hz', indicator_of_mem hz]
    have h1 := PiLp.norm_sq_eq_of_L2 (fun _ : Fin d => ℂ) ((gaussianCartesian d).symm z)
    have h2 := PiLp.norm_sq_eq_of_L2 (fun _ : Fin d => ℂ) (f ((gaussianCartesian d).symm z))
    rw [f.norm_map] at h2
    change ‖(gaussianCartesian d).symm z‖^2 = ∑ i, ‖z i‖^2 at h1
    change ‖(gaussianCartesian d).symm z‖^2 = ∑ i, ‖gaussianIsometryMap f z i‖^2 at h2
    rw [vectorDensity, vectorDensity, ← h1, ← h2]
  · have hz' : z ∉ gaussianIsometryMap f ⁻¹' s := hz
    rw [indicator_of_notMem hz', indicator_of_notMem hz]

end WernerThreshold

