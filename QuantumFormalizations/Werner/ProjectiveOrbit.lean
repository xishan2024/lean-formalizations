module

public import QuantumFormalizations.Werner.UnitaryAction
public import QuantumFormalizations.Werner.ExponentialMinimum
public import Mathlib.MeasureTheory.Group.Integral

@[expose] public section


noncomputable section
open Set Matrix MeasureTheory
open scoped BigOperators Matrix
namespace WernerProjective
open WernerThreshold

private theorem exists_basis_first {n : ℕ} (u : CSpace (n+1)) (hu : ‖u‖ = 1) :
    ∃ b : OrthonormalBasis (Fin (n+1)) ℂ (CSpace (n+1)), b 0 = u := by
  have H : Orthonormal ℂ (({(0 : Fin (n+1))} : Set (Fin (n+1))).restrict
      (fun _ : Fin (n+1) => u)) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hi : (i : Fin (n+1)) = 0 := i.property
    have hj : (j : Fin (n+1)) = 0 := j.property
    have he : i = j := Subtype.ext (hi.trans hj.symm)
    rw [if_pos he]
    change @inner ℂ _ _ u u = 1
    rw [inner_self_eq_norm_sq_to_K, hu]
    simp
  have hdim : Module.finrank ℂ (CSpace (n+1)) = Fintype.card (Fin (n+1)) := by simp [CSpace]
  obtain ⟨b, hb⟩ := H.exists_orthonormalBasis_extension_of_card_eq hdim
  exact ⟨b, hb 0 (Set.mem_singleton 0)⟩

theorem unitary_orbit_of_origin {n : ℕ} (u : CSpace (n+1)) (hu : ‖u‖=1) :
    ∃ U : UnitaryMatrices (n+1),
      (U : Matrix (Fin (n+1)) (Fin (n+1)) ℂ).mulVec (Pi.single 0 1) =
        (fun i => u i) := by
  obtain ⟨b, hb⟩ := exists_basis_first u hu
  let a := EuclideanSpace.basisFun (Fin (n+1)) ℂ
  let U : UnitaryMatrices (n+1) :=
    ⟨a.toBasis.toMatrix b, a.toMatrix_orthonormalBasis_mem_unitary b⟩
  refine ⟨U, ?_⟩
  rw [Matrix.mulVec_single_one]
  funext i
  change a.toBasis.toMatrix b i 0 = u i
  rw [Module.Basis.toMatrix_apply]
  change a.repr (b 0) i=u i
  rw [hb]
  rfl

theorem leastRawExp_positive_scale (n : ℕ) (c : ℝ) (hc : 0≤c)
    (x : Fin (n+1) → ℝ) :
    leastRawExp n (fun i => c*x i) = c*leastRawExp n x := by
  apply le_antisymm
  · obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty x
    have he' : leastRawExp n x = x i := he
    rw [he']
    exact Finset.inf'_le _ hi
  · apply Finset.le_inf'
    intro i hi
    exact mul_le_mul_of_nonneg_left (Finset.inf'_le _ hi) hc

theorem expMinNormalized_positive_scale (n : ℕ) (c : ℝ) (hc : 0<c)
    (x : Fin (n+1) → ℝ) :
    expMinNormalized n (fun i => c*x i) = expMinNormalized n x := by
  unfold expMinNormalized
  rw [leastRawExp_positive_scale n c hc.le, ← Finset.mul_sum, mul_div_mul_left _ _ hc.ne']

def overlapMin (n : ℕ) (z : Fin (n+1) → ℂ) : ℝ :=
  expMinNormalized n (fun i => Complex.normSq (z i))

theorem overlapMin_measurable (n : ℕ) : Measurable (overlapMin n) := by
  have hm : Measurable Complex.normSq := by
    have h : Measurable (fun z : ℂ => ‖z‖^2) := by fun_prop
    simpa [Complex.sq_norm] using h
  exact (expMinNormalized_measurable n).comp
    (Measurable.of_eval fun i => hm.comp (measurable_pi_apply i))

theorem overlapMin_nonzero_scale (n : ℕ) (c : ℂ) (hc : c ≠ 0) (z : Fin (n+1) → ℂ) :
    overlapMin n (c • z) = overlapMin n z := by
  have h : 0 < Complex.normSq c := Complex.normSq_pos.mpr hc
  unfold overlapMin
  simp only [Pi.smul_apply, smul_eq_mul, Complex.normSq_mul]
  exact expMinNormalized_positive_scale n (Complex.normSq c) h _

theorem overlapMin_bounds (n : ℕ) (z : Fin (n+1) → ℂ) :
    0 ≤ overlapMin n z ∧ overlapMin n z ≤ 1 := by
  let x : Fin (n+1) → ℝ := fun i => Complex.normSq (z i)
  have hx : x ∈ expOrthant n := fun i => Complex.normSq_nonneg _
  by_cases h : 0<∑ i,x i
  · obtain ⟨ha,hb⟩ := expMinNormalized_bounds n x hx h
    refine ⟨ha,hb.trans ?_⟩
    rw [div_le_iff₀ (by positivity : 0<(n:ℝ)+1)]
    linarith
  · have hs : (∑ i, x i)=0 := le_antisymm (le_of_not_gt h)
        (Finset.sum_nonneg fun i _ => hx i)
    change 0 ≤ expMinNormalized n x ∧ expMinNormalized n x ≤ 1
    simp [expMinNormalized, hs]

def zeroColumn (n : ℕ) : Fin (n+1) → ℂ := Pi.single 0 1

private def asEuclidean {d : ℕ} (z : Fin d → ℂ) : CSpace d :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin d => ℂ)).symm z

private theorem orbit_up_to_scale {n : ℕ} (z : Fin (n+1) → ℂ) (hz : z≠0) :
    ∃ (r : ℂ) (V : UnitaryMatrices (n+1)), r ≠ 0 ∧
      z = r • (V : Matrix (Fin (n+1)) (Fin (n+1)) ℂ).mulVec (zeroColumn n) := by
  let y := asEuclidean z
  have hy : y ≠ 0 := by
    intro h
    exact hz ((PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin (n+1) => ℂ)).symm.map_eq_zero_iff.mp h)
  have hp : 0 < ‖y‖ := norm_pos_iff.mpr hy
  let r : ℂ := ‖y‖
  have hr : r ≠ 0 := by
    change ((‖y‖ : ℝ) : ℂ) ≠ 0
    exact Complex.ofReal_ne_zero.mpr hp.ne'
  let u := r⁻¹ • y
  have hu : ‖u‖=1 := by
    dsimp [u,r]
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hp.le, inv_mul_cancel₀ hp.ne']
  obtain ⟨V,hV⟩ := unitary_orbit_of_origin u hu
  refine ⟨r,V,hr,?_⟩
  change z = r • ((V : Matrix (Fin (n+1)) (Fin (n+1)) ℂ).mulVec (Pi.single 0 1))
  rw [hV]
  funext i
  change z i = r*(r⁻¹*z i)
  rw [← mul_assoc, mul_inv_cancel₀ hr, one_mul]

def basisOverlapMin (n : ℕ) (U : UnitaryMatrices (n+1)) (z : Fin (n+1) → ℂ) : ℝ :=
  overlapMin n ((↑U⁻¹ : Matrix (Fin (n+1)) (Fin (n+1)) ℂ).mulVec z)

theorem basisOverlapMin_measurable (n : ℕ) :
    Measurable (Function.uncurry (basisOverlapMin n)) := by
  apply (overlapMin_measurable n).comp
  exact (((continuous_subtype_val.comp continuous_inv).comp continuous_fst).matrix_mulVec
    continuous_snd).measurable

theorem basisOverlapMin_origin_mean {n : ℕ} (z : Fin (n+1) → ℂ) (hz : z ≠ 0) :
    ∫ U, basisOverlapMin n U z ∂unitaryHaar (n+1) =
      ∫ U, basisOverlapMin n U (zeroColumn n) ∂unitaryHaar (n+1) := by
  obtain ⟨r,V,hr,he⟩ := orbit_up_to_scale z hz
  rw [he]
  have hf (U : UnitaryMatrices (n+1)) :
      basisOverlapMin n U (r • ((V : Matrix (Fin (n+1)) (Fin (n+1)) ℂ).mulVec (zeroColumn n))) =
        basisOverlapMin n (V⁻¹*U) (zeroColumn n) := by
    unfold basisOverlapMin
    rw [Matrix.mulVec_smul, overlapMin_nonzero_scale n r hr, Matrix.mulVec_mulVec]
    simp
  simp_rw [hf]
  exact integral_mul_left_eq_self (μ:=unitaryHaar (n+1))
    (fun U => basisOverlapMin n U (zeroColumn n)) V⁻¹

theorem basisOverlapMin_gaussian_mean (n : ℕ) (U : UnitaryMatrices (n+1)) :
    (∫ z, basisOverlapMin n U z ∂standardGaussian (n+1)) = 1/(((n:ℝ)+1)^2) := by
  unfold basisOverlapMin
  have hm : Measurable ((↑U⁻¹ : Matrix (Fin (n+1)) (Fin (n+1)) ℂ).mulVec) :=
    (continuous_const.matrix_mulVec continuous_id).measurable
  rw [← integral_map hm.aemeasurable (overlapMin_measurable n).aestronglyMeasurable,
    unitary_preserves_gaussian]
  exact complexGaussian_direction_min_expected n

/-- For each nonzero vector, the expected least overlap over the genuine
    Haar basis law is exactly 1/d². -/
theorem haar_basis_expected_min {n : ℕ} (z : Fin (n+1) → ℂ) (hz : z≠0) :
    (∫ U, basisOverlapMin n U z ∂unitaryHaar (n+1)) = 1/(((n:ℝ)+1)^2) := by
  let H := unitaryHaar (n+1)
  let G := standardGaussian (n+1)
  letI : IsProbabilityMeasure complexGaussian := ⟨complexGaussian_total_mass⟩
  letI : IsProbabilityMeasure G := by dsimp [G, standardGaussian]; infer_instance
  have hbound (U : UnitaryMatrices (n+1)) (x : Fin (n+1) → ℂ) :
      ‖basisOverlapMin n U x‖≤1 := by
    obtain ⟨ha,hb⟩ := overlapMin_bounds n ((↑U⁻¹ : Matrix (Fin (n+1)) (Fin (n+1)) ℂ).mulVec x)
    simpa only [basisOverlapMin, Real.norm_eq_abs, abs_of_nonneg ha] using hb
  have hi : Integrable (Function.uncurry (basisOverlapMin n)) (H.prod G) := by
    exact ⟨(basisOverlapMin_measurable n).aestronglyMeasurable,
      HasFiniteIntegral.of_bounded (Filter.Eventually.of_forall fun p => hbound p.1 p.2)⟩
  have hn : ∀ᵐ x ∂G, x≠0 := by
    have hzero : G {0} = 0 := by
      change standardGaussian (n+1) {0} = 0
      rw [standardGaussian_density]
      exact withDensity_absolutelyContinuous _ _ (measure_singleton _)
    rw [ae_iff]
    simpa using hzero
  change (∫ U, basisOverlapMin n U z ∂H) = _
  calc
    _ = ∫ x, (∫ U, basisOverlapMin n U (zeroColumn n) ∂H) ∂G := by
      change (∫ U, basisOverlapMin n U z ∂unitaryHaar (n+1)) =
        ∫ _x, (∫ U, basisOverlapMin n U (zeroColumn n) ∂unitaryHaar (n+1)) ∂G
      rw [basisOverlapMin_origin_mean z hz]
      simp
    _ = ∫ x, ∫ U, basisOverlapMin n U x ∂H ∂G := by
      apply integral_congr_ae
      filter_upwards [hn] with x hx using (basisOverlapMin_origin_mean x hx).symm
    _ = ∫ U, ∫ x, basisOverlapMin n U x ∂G ∂H := (integral_integral_swap hi).symm
    _ = _ := by
      change (∫ U, ∫ x, basisOverlapMin n U x ∂standardGaussian (n+1) ∂H) = _
      simp_rw [basisOverlapMin_gaussian_mean]
      simp

#print axioms WernerProjective.haar_basis_expected_min
#print axioms WernerProjective.unitary_orbit_of_origin
#print axioms WernerProjective.overlapMin_bounds

end WernerProjective
