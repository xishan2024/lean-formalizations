module

public import Mathlib.MeasureTheory.Function.LocallyIntegrable

public import QuantumFormalizations.Werner.PortCompatibility

public import QuantumFormalizations.Werner.SpinCap
public import QuantumFormalizations.Werner.RotatedBell

/-! Two copies of the critical two-qubit Werner state are projectively
steerable. Independent rotations of the Bell PVM avoid a uniqueness
assumption on the hidden-state prior. -/

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Matrix Filter Set
open scoped BigOperators Matrix ComplexOrder MeasureTheory ENNReal
namespace WernerThreshold
open WernerProjective

def blochAsVec (A : Local 2) : BlochVec :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm (blochCoord A)

theorem blochAsVec_outer_mem (v : Fin 2 → ℂ) (hv : (∑ i, Complex.normSq (v i))=1) :
    blochAsVec (outer v) ∈ (BlochSphere : Set BlochVec) := by
  have hn := PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) (blochAsVec (outer v))
  have he : ‖blochAsVec (outer v)‖^2 = 1 := by
    rw [hn]
    change (∑ j, ‖blochCoord (outer v) j‖^2) = 1
    simp_rw [Real.norm_eq_abs, sq_abs]
    simpa only [pow_two, dotProduct] using blochCoord_outer_unit v hv
  exact Metric.mem_sphere.mpr (by rw [dist_zero_right]; nlinarith [norm_nonneg (blochAsVec (outer v))])

theorem blochAsVec_measurable {Ω : Type*} [MeasurableSpace Ω] (A : Ω → Local 2)
    (hm : @Measurable Ω (Fin 2 → Fin 2 → ℂ) _ _ A) :
    Measurable (blochAsVec ∘ A) := by
  have h (i j : Fin 2) : Measurable (fun x => A x i j) :=
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hm)
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.continuous.measurable.comp
  apply measurable_pi_lambda
  intro i
  fin_cases i
  · exact measurable_const.mul (Complex.continuous_re.measurable.comp (h 0 1))
  · exact measurable_const.mul (Complex.continuous_im.measurable.comp (h 0 1))
  · exact (Complex.continuous_re.measurable.comp (h 0 0)).sub
      (Complex.continuous_re.measurable.comp (h 1 1))

def defaultBlochSphere : BlochSphere :=
  ⟨blochAsVec (outer (Pi.single 0 1)), blochAsVec_outer_mem _ (by simp [Fin.sum_univ_two])⟩

def asSphereIf (u : BlochVec) : BlochSphere := by
  classical
  exact if h : u ∈ (BlochSphere : Set BlochVec) then ⟨u,h⟩ else defaultBlochSphere

theorem asSphereIf_val (u : BlochVec) (h : u ∈ (BlochSphere : Set BlochVec)) :
    (asSphereIf u).val = u := by
  unfold asSphereIf
  rw [dif_pos h]

theorem asSphereIf_measurable : Measurable asSphereIf := by
  classical
  apply Measurable.subtype_mk
  change Measurable (fun u => (asSphereIf u).val)
  have h : (fun u => (asSphereIf u).val) =
      (BlochSphere : Set BlochVec).piecewise id (fun _ => defaultBlochSphere.val) := by
    funext u
    by_cases hu : u ∈ (BlochSphere : Set BlochVec)
    · simp only [asSphereIf,Set.piecewise,dif_pos hu,if_pos hu,id_eq]
    · simp only [asSphereIf,Set.piecewise,dif_neg hu,if_neg hu]
  rw [h]
  exact measurable_id.piecewise (Metric.isClosed_sphere.measurableSet) measurable_const

/-- The indicated family of physical projective measurements cannot have
one common hidden-state model for two critical Werner qubit pairs. -/
theorem twin_qubit_critical_impossible {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (τ : Ω → Bipartite 2)
    (hm : @Measurable Ω (Twin 2 → Twin 2 → ℂ) _ _ τ)
    (hτ : ∀ x, (τ x).PosSemidef) (htr : ∀ x, (τ x).trace=1)
    (hfirst : ∀ U : UnitaryMatrices 2, ∃ κ : Kernel Ω (Fin 2), IsMarkovKernel κ ∧
      ∀ a i j, (∫ x, (κ x {a}).toReal • τ x i j ∂μ) =
        twinConditional (localTensor (basisProjector U a) 1)
          (twinState (state 2 (critical 2))) i j)
    (hsecond : ∀ U : UnitaryMatrices 2, ∃ κ : Kernel Ω (Fin 2), IsMarkovKernel κ ∧
      ∀ a i j, (∫ x, (κ x {a}).toReal • τ x i j ∂μ) =
        twinConditional (localTensor 1 (basisProjector U a))
          (twinState (state 2 (critical 2))) i j)
    (hprod : ∀ u v : Fin 3 → ℝ, dotProduct u u=1 → dotProduct v v=1 →
      ∃ κ : Kernel Ω (Fin 2 × Fin 2), IsMarkovKernel κ ∧
        ∀ a i j, (∫ x, (κ x {a}).toReal • τ x i j ∂μ) =
          twinConditional (localTensor (spinEffect u a.1) (spinEffect v a.2))
            (twinState (state 2 (critical 2))) i j)
    (hbell : ∀ F G : BlochFrame, ∃ κ : Kernel Ω (Fin 4), IsMarkovKernel κ ∧
      ∀ q i j, (∫ x, (κ x {q}).toReal • τ x i j ∂μ) =
        twinConditional (rotatedBellEffect F G q) (twinState (state 2 (critical 2))) i j) :
    False := by
  let L := traceRight ∘ τ
  let R := traceLeft ∘ τ
  have hLm := traceRight_measurable τ hm
  have hRm := traceLeft_measurable τ hm
  have hL z := traceRight_posSemidef (τ z) (hτ z)
  have hR z := traceLeft_posSemidef (τ z) (hτ z)
  have hLt z := (trace_traceRight (τ z)).trans (htr z)
  have hRt z := (trace_traceLeft (τ z)).trans (htr z)
  have hLocal := twin_first_is_basis_model (by decide : 2≤2) μ τ hm hτ htr hfirst
  have hLocal' := twin_second_is_basis_model (by decide : 2≤2) μ τ hm hτ htr hsecond
  have hLp := critical_basis_model_ae_outer (n:=0) μ L hLm hL hLt hLocal
  have hRp := critical_basis_model_ae_outer (n:=0) μ R hRm hR hRt hLocal'
  have hTensor : ∀ᵐ z ∂μ, τ z = localTensor (L z) (R z) := by
    filter_upwards [hLp] with z hz
    obtain ⟨v,hv,he⟩ := hz
    exact pure_traceRight_implies_tensor_marginals (τ z) (hτ z) (htr z) v hv he
  let r (z : Ω) : BlochPair := (asSphereIf (blochAsVec (L z)), asSphereIf (blochAsVec (R z)))
  have hr : Measurable r :=
    (asSphereIf_measurable.comp (blochAsVec_measurable L hLm)).prodMk
      (asSphereIf_measurable.comp (blochAsVec_measurable R hRm))
  have hrc : ∀ᵐ z ∂μ, (fun j => (r z).1.val j)=blochCoord (L z) ∧
      (fun j => (r z).2.val j)=blochCoord (R z) := by
    filter_upwards [hLp,hRp] with z hz hz'
    obtain ⟨l,hl,he⟩ := hz
    obtain ⟨k,hk,he'⟩ := hz'
    have hul : blochAsVec (L z) ∈ (BlochSphere : Set BlochVec) := by rw [he]; exact blochAsVec_outer_mem l hl
    have hur : blochAsVec (R z) ∈ (BlochSphere : Set BlochVec) := by rw [he']; exact blochAsVec_outer_mem k hk
    constructor
    · change (fun j => (asSphereIf (blochAsVec (L z))).val j) = _
      rw [asSphereIf_val _ hul]
      rfl
    · change (fun j => (asSphereIf (blochAsVec (R z))).val j) = _
      rw [asSphereIf_val _ hur]
      rfl
  apply qubitSignGap_no_hidden_probability μ r hr
  intro F G
  obtain ⟨κ,hκ,hMeas⟩ := hbell F G
  letI := hκ
  let w := fun z (q : Fin 4) => (κ z {q}).toReal
  have hw (q) : Measurable (fun z => w z q) :=
    (κ.measurable_coe (measurableSet_singleton q)).ennreal_toReal
  have hwpos : ∀ᵐ z ∂μ, (∀ q, 0≤w z q) ∧ ∑ q, w z q=1 :=
    Eventually.of_forall fun z => ⟨fun q => ENNReal.toReal_nonneg, probability_kernel_sum_singletons κ z⟩
  refine ⟨w,hw,hwpos,?_,?_⟩
  · have ha (i : Fin 3) : (∫ z, |blochProduct F G (r z) i| ∂μ)=1/4 := by
      let u := blochFrameVector F i
      let v := blochFrameVector G i
      have hu : dotProduct u u=1 := by simpa [u] using blochFrameVector_dot F i i
      have hv : dotProduct v v=1 := by simpa [v] using blochFrameVector_dot G i i
      obtain ⟨k,hk,hkm⟩ := hprod u v hu hv
      letI := hk
      have h1 := spin_abs_from_basis_model μ L hLm hL hLt hLocal u hu
      have h2 := spin_abs_from_basis_model μ R hRm hR hRt hLocal' v hv
      rw [← spin_cap_twin_product μ τ hm hτ htr hTensor u v hu hv h1 h2 k hkm]
      apply integral_congr_ae
      filter_upwards [hrc] with z hz
      rw [blochProduct, blochFrame_coordinate_dot, blochFrame_coordinate_dot, hz.1,hz.2]
      rfl
    have hi (i : Fin 3) : Integrable (fun z => |blochProduct F G (r z) i|) μ := by
      letI : IsProbabilityMeasure (μ.map r) := isProbabilityMeasure_map hr.aemeasurable
      have hc := (continuous_blochProduct F G i).abs
      have hin : Integrable (fun z : BlochPair => |blochProduct F G z i|) (μ.map r) :=
        hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      exact (integrable_map_measure hc.aestronglyMeasurable hr.aemeasurable).mp hin
    unfold qubitAbsCap
    rw [integral_finset_sum _ (fun i _ => hi i)]
    norm_num [ha]
  · apply rotatedBell_modelBellScore_prob μ F G r hr w hw hwpos
    intro q i
    let σ := fun q => twinConditional (rotatedBellEffect F G q) (twinState (state 2 (critical 2)))
    rw [← product_physical_score μ τ hm hτ htr κ σ hMeas q (rotatedPauliPair F G i)]
    apply integral_congr_ae
    filter_upwards [hTensor,hrc] with z hz hq
    change (κ z {q}).toReal * (rotatedPauliPair F G i * τ z).trace.re = _
    conv_lhs => rw [hz]
    exact congrArg (fun t : ℝ => (κ z {q}).toReal * t)
      (rotatedPauliPair_hiddenScore_blochProduct F G i (L z) (R z) (hL z).1 (hR z).1 (r z) hq.1 hq.2)

#print axioms WernerThreshold.twin_qubit_critical_impossible
end WernerThreshold
