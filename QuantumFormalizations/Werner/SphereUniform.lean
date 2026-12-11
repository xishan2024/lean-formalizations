module

public import QuantumFormalizations.Werner.SphereResponse
public import Mathlib.LinearAlgebra.Matrix.PosDef

@[expose] public section

noncomputable section


namespace WernerThreshold
open MeasureTheory Set
open scoped ENNReal BigOperators ComplexConjugate Matrix ComplexOrder

noncomputable def wernerSphereRotate {d : ℕ} (U : CSpace d ≃ₗᵢ[ℝ] CSpace d)
    (x : WernerSphere d) : WernerSphere d :=
  ⟨U x.val, by
    have hx := x.property
    simp only [WernerSphere, Metric.mem_sphere, dist_eq_norm, sub_zero] at hx ⊢
    rwa [U.norm_map]⟩

theorem measurable_wernerSphereRotate {d : ℕ} (U : CSpace d ≃ₗᵢ[ℝ] CSpace d) :
    Measurable (wernerSphereRotate U) :=
  (U.continuous.measurable.comp measurable_subtype_coe).subtype_mk

private theorem wernerEnergy_isometry {d : ℕ} (U : CSpace d ≃ₗᵢ[ℝ] CSpace d)
    (z : Fin d → ℂ) : wernerEnergy (gaussianIsometryMap U z) = wernerEnergy z := by
  simp [wernerEnergy, gaussianIsometryMap]

private theorem weighted_gaussian_isometry {d : ℕ} (U : CSpace d ≃ₗᵢ[ℝ] CSpace d) :
    (WernerLHS.traceWeighted (standardGaussian d) wernerEnergy (d : ℝ)).map
      (gaussianIsometryMap U) =
    WernerLHS.traceWeighted (standardGaussian d) wernerEnergy (d : ℝ) := by
  let f := gaussianIsometryMap U
  let ϕ := fun z : Fin d → ℂ => ENNReal.ofReal (wernerEnergy z / (d:ℝ))
  have hf : Measurable f := gaussianIsometryMap_measurable U
  have hϕ : Measurable ϕ := (measurable_wernerEnergy.div_const _).ennreal_ofReal
  have hpres := standardGaussian_isometry U
  ext s hs
  change (((standardGaussian d).withDensity ϕ).map f) s =
    ((standardGaussian d).withDensity ϕ) s
  rw [Measure.map_apply hf hs, withDensity_apply _ (hf hs), withDensity_apply _ hs,
    ← lintegral_indicator (hf hs), ← lintegral_indicator hs]
  conv_rhs => rw [← hpres, lintegral_map (hϕ.indicator hs) hf]
  apply lintegral_congr
  intro z
  by_cases hz : f z ∈ s
  · rw [Set.indicator_of_mem (show z ∈ f ⁻¹' s from hz), Set.indicator_of_mem hz]
    simp [ϕ, f, wernerEnergy_isometry]
  · rw [Set.indicator_of_notMem (show z ∉ f ⁻¹' s from hz), Set.indicator_of_notMem hz]

private theorem wernerDirection_rotate {n : ℕ} (U : CSpace (n+1) ≃ₗᵢ[ℝ] CSpace (n+1))
    (z : Fin (n+1) → ℂ) (hz : z ≠ 0) :
    wernerDirection (gaussianIsometryMap U z) = wernerSphereRotate U (wernerDirection z) := by
  let x := (gaussianCartesian (n+1)).symm z
  have hx : x ≠ 0 := fun h => hz ((gaussianCartesian (n+1)).symm.injective (h.trans (map_zero _).symm))
  have hUx : U x ≠ 0 := fun h => hx (U.injective (h.trans (map_zero _).symm))
  have hmap : (gaussianCartesian (n+1)).symm (gaussianIsometryMap U z) = U x := by simp [gaussianIsometryMap, x]
  apply Subtype.ext
  simp only [wernerDirection, wernerSphereRotate, hmap, dif_neg hUx,
    ← show x = (gaussianCartesian (n+1)).symm z from rfl, dif_neg hx, U.norm_map, map_smul]

theorem wernerSpherePrior_rotation_invariant {n : ℕ} (U : CSpace (n+1) ≃ₗᵢ[ℝ] CSpace (n+1)) :
    (wernerSpherePrior n).map (wernerSphereRotate U) = wernerSpherePrior n := by
  let μ := WernerLHS.traceWeighted (standardGaussian (n+1)) wernerEnergy ((n+1 : ℕ) : ℝ)
  have h₀ : μ ({0} : Set (Fin (n+1) → ℂ)) = 0 := by
    unfold μ WernerLHS.traceWeighted
    rw [withDensity_apply _ (measurableSet_singleton 0)]
    simp [wernerEnergy]
  have ha : ∀ᵐ z ∂μ, z ≠ 0 := by rw [ae_iff]; simpa using h₀
  change (μ.map wernerDirection).map (wernerSphereRotate U) = μ.map wernerDirection
  rw [Measure.map_map (measurable_wernerSphereRotate U) measurable_wernerDirection]
  have hc : (wernerSphereRotate U ∘ wernerDirection) =ᵐ[μ] (wernerDirection ∘ gaussianIsometryMap U) :=
    ha.mono (fun z hz => (wernerDirection_rotate U z hz).symm)
  rw [Measure.map_congr hc,
    ← Measure.map_map measurable_wernerDirection (gaussianIsometryMap_measurable U)]
  rw [weighted_gaussian_isometry]

noncomputable def sphereState {d : ℕ} (x : WernerSphere d) : Matrix (Fin d) (Fin d) ℂ :=
  fun i j => sphereEntry i j x

theorem sphereState_trace {d : ℕ} (x : WernerSphere d) : (sphereState x).trace = 1 := by
  have hx : ‖x.val‖ = 1 := by
    have h := x.property
    simpa only [WernerSphere, Metric.mem_sphere, dist_eq_norm, sub_zero] using h
  have hsum : (∑ i, Complex.normSq (gaussianCartesian d x.val i)) = 1 := by
    rw [← wernerEnergy_eq_sum]
    simp [wernerEnergy, hx]
  change (∑ i, gaussianCartesian d x.val i * conj (gaussianCartesian d x.val i)) = _
  simp only [Complex.mul_conj, ← Complex.ofReal_sum]
  rw [hsum, Complex.ofReal_one]

theorem sphereState_posSemidef {d : ℕ} (x : WernerSphere d) : (sphereState x).PosSemidef := by
  let M : Matrix (Fin d) (Fin 1) ℂ := fun i _ => gaussianCartesian d x.val i
  have he : sphereState x = M * M.conjTranspose := by
    ext i j
    change sphereState x i j = (M * Mᴴ) i j
    rw [Matrix.mul_apply, Fintype.sum_unique, Matrix.conjTranspose_apply]
    rfl
  rw [he]
  exact Matrix.posSemidef_self_mul_conjTranspose M

theorem sphereState_idempotent {d : ℕ} (x : WernerSphere d) :
    sphereState x * sphereState x = sphereState x := by
  let z := gaussianCartesian d x.val
  have H : (∑ k, z k * conj (z k)) = (1:ℂ) := by
    have ht := sphereState_trace x
    exact ht
  ext i j
  change (∑ k, (z i * conj (z k)) * (z k * conj (z j))) = (z i * conj (z j))
  calc
    _ = ∑ k, (z i * conj (z j)) * (z k * conj (z k)) :=
      Finset.sum_congr rfl (fun k _ => by ring)
    _ = _ := by rw [← Finset.mul_sum, H, mul_one]

theorem sphereState_mean {n : ℕ} (i j : Fin (n+1)) :
    (∫ x, sphereEntry i j x ∂wernerSpherePrior n) =
      (((n+1 : ℕ) : ℝ)⁻¹ : ℝ) • (if i=j then (1 : ℂ) else 0) := by
  unfold wernerSpherePrior
  rw [pushWeightedSphere_integral_entry, standardGaussian_covariance]

end WernerThreshold
