module

public import QuantumFormalizations.Werner.PortCompatibility

public import QuantumFormalizations.Werner.SphereAtomless
public import QuantumFormalizations.Werner.TwinFiniteFull
public import QuantumFormalizations.Werner.WernerBellLocality

/-! Push the invariant sphere ensemble to the actual pure density matrices,
so a deterministic partition uses the ray alone, not its phase. -/

@[expose] public section

noncomputable section
open MeasureTheory Set Function Matrix
open scoped ENNReal BigOperators ComplexConjugate ComplexOrder ComplexInnerProductSpace
namespace WernerThreshold

def densityOfSphere {d : ℕ} (x : WernerSphere d) : DensitySpace (Fin d) :=
  ⟨sphereState x, sphereState_posSemidef x, sphereState_trace x⟩

theorem densityOfSphere_continuous (d : ℕ) : Continuous (densityOfSphere (d:=d)) :=
  (continuous_matrix fun i j => continuous_sphereEntry i j).subtype_mk _

theorem densityOfSphere_measurable (d : ℕ) : Measurable (densityOfSphere (d:=d)) :=
  density_mk_measurable sphereState (fun x => ⟨sphereState_posSemidef x,sphereState_trace x⟩)
    (Measurable.of_eval fun i => Measurable.of_eval fun j =>
      (continuous_sphereEntry i j).measurable)

def wernerPureRayPrior (n : ℕ) : Measure (DensitySpace (Fin (n+1))) :=
  (wernerSpherePrior n).map densityOfSphere

instance wernerPureRayPrior_probability (n : ℕ) : IsProbabilityMeasure (wernerPureRayPrior n) :=
  isProbabilityMeasure_map (densityOfSphere_measurable (n+1)).aemeasurable

/-- This prior is supported entirely on rank-one density matrices. -/
theorem wernerPureRayPrior_supported (n : ℕ) :
    wernerPureRayPrior n (Set.range (densityOfSphere (d:=n+1)))ᶜ = 0 := by
  have hc : IsClosed (Set.range (densityOfSphere (d:=n+1))) :=
    (isCompact_range (densityOfSphere_continuous (n+1))).isClosed
  rw [wernerPureRayPrior,Measure.map_apply (densityOfSphere_measurable (n+1)) hc.measurableSet.compl]
  have he : densityOfSphere ⁻¹' (Set.range (densityOfSphere (d:=n+1)))ᶜ = ∅ := by
    ext x
    simp
  rw [he,measure_empty]

theorem sphereState_quadratic_overlap {d : ℕ} (x : WernerSphere d) (u : Fin d → ℂ) :
    sesqMatrix (sphereState x) u u =
      (Complex.normSq (amplitude u (gaussianCartesian d x.val)) : ℂ) := by
  rw [← outer_wernerSphereRay, sesqMatrix_expand, ← Complex.mul_conj]
  unfold amplitude wernerSphereRay
  rw [map_sum,Fintype.sum_mul_sum]
  simp_rw [map_mul, Complex.conj_conj]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by simp [outer]; ring))

theorem wernerPureRayPrior_singleton_null (n : ℕ) (hn : 0<n)
    (D : DensitySpace (Fin (n+1))) : wernerPureRayPrior n {D}=0 := by
  change (wernerSpherePrior n).map densityOfSphere {D}=0
  rw [Measure.map_apply (densityOfSphere_measurable (n+1)) (measurableSet_singleton D)]
  by_cases hD : ∃ y : WernerSphere (n+1), densityOfSphere y = D
  · obtain ⟨y,rfl⟩ := hD
    have hy : ‖y.val‖=1 := by simpa only [WernerSphere, Metric.mem_sphere,dist_eq_norm,sub_zero] using y.property
    obtain ⟨b,hb⟩ := exists_basis_first y.val hy
    let j : Fin (n+1) := ⟨1,by omega⟩
    have hj : j≠0 := by
      intro h
      have H := congrArg Fin.val h
      simp [j] at H
    let u := gaussianCartesian (n+1) (b j)
    have hu : amplitude u u = 1 := by
      rw [← basisCoordinates_apply b j u]
      change b.repr (b j) j = _
      simp
    have hyu : amplitude u (gaussianCartesian (n+1) y.val) = 0 := by
      rw [← basisCoordinates_apply b j]
      change b.repr y.val j = 0
      rw [← hb,b.repr_self]
      simp [PiLp.single_apply,hj]
    have hyQ : sesqMatrix (sphereState y) u u = 0 := by
      rw [sphereState_quadratic_overlap,hyu,Complex.normSq_zero,Complex.ofReal_zero]
    let μ := WernerLHS.traceWeighted (standardGaussian (n+1)) wernerEnergy (((n+1:ℕ):ℝ))
    have hAC : μ ≪ standardGaussian (n+1) := withDensity_absolutelyContinuous _ _
    have hAE : ∀ᵐ z ∂μ, amplitude u z ≠ 0 :=
      hAC.ae_le (projected_amplitude_ae_ne_zero u hu)
    have hnull : μ {z | amplitude u z = 0}=0 := by
      rw [ae_iff] at hAE
      simpa using hAE
    change μ.map wernerDirection (densityOfSphere ⁻¹' {densityOfSphere y}) = 0
    rw [Measure.map_apply measurable_wernerDirection
      ((densityOfSphere_measurable (n+1)) (measurableSet_singleton _))]
    refine measure_mono_null (fun z hz => ?_) hnull
    have he : sphereState (wernerDirection z)=sphereState y := congrArg Subtype.val hz
    have hq : sesqMatrix (sphereState (wernerDirection z)) u u=0 :=
      (congrArg (fun Q => sesqMatrix Q u u) he).trans hyQ
    rw [sphereState_quadratic_overlap,Complex.ofReal_eq_zero,Complex.normSq_eq_zero] at hq
    let v := (gaussianCartesian (n+1)).symm z
    by_cases hv : v=0
    · have hζ : z=0 := by
        rw [← (gaussianCartesian (n+1)).apply_symm_apply z]
        change gaussianCartesian (n+1) v = 0
        rw [hv,map_zero]
      simp [hζ,amplitude]
    · rw [← basisCoordinates_apply b j] at hq
      change b.repr (wernerDirection z).val j=0 at hq
      have hnorm : (wernerDirection z).val = (‖v‖:ℝ)⁻¹ • v := by
        unfold wernerDirection
        change (↑(dite (v=0) (fun _ => wernerSphereBase) (fun _ => ⟨(‖v‖:ℝ)⁻¹ • v,_⟩)) :
          CSpace (n+1)) = _
        simp [hv]
      rw [hnorm,RCLike.real_smul_eq_coe_smul (K:=ℂ),map_smul] at hq
      change (((‖v‖:ℝ)⁻¹:ℝ):ℂ) * b.repr v j=0 at hq
      have hnz : (((‖v‖:ℝ)⁻¹:ℝ):ℂ)≠0 :=
        Complex.ofReal_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr hv))
      change amplitude u z=0
      rw [← basisCoordinates_apply b j]
      exact (mul_eq_zero.mp hq).resolve_left hnz
  · have he : densityOfSphere ⁻¹' ({D}:Set (DensitySpace (Fin (n+1))))=∅ := by
      ext x
      simp only [mem_preimage,mem_singleton_iff,mem_empty_iff_false]
      exact iff_false_intro (fun h => hD ⟨x,h⟩)
    rw [he,measure_empty]

theorem wernerPureRayPrior_noAtoms (n : ℕ) (hn : 0<n) : NullSingletonClass (wernerPureRayPrior n) :=
  ⟨wernerPureRayPrior_singleton_null n hn⟩

#print axioms WernerThreshold.wernerPureRayPrior_noAtoms
end WernerThreshold
