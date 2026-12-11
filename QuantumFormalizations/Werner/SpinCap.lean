module

public import QuantumFormalizations.Werner.SpinScores
public import QuantumFormalizations.Werner.SpinBasis
public import QuantumFormalizations.Werner.SaturationScore
public import QuantumFormalizations.Werner.TraceLeft

/-! Critical product measurements force the absolute-coordinate cap for
every pair of axes, before a joint Bell measurement is considered. -/

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Matrix Filter
open scoped BigOperators Matrix ComplexOrder MeasureTheory ENNReal
namespace WernerThreshold
open WernerProjective
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

theorem spin_bloch_dot_integrable {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (τ : Ω → Local 2)
    (hm : @Measurable Ω (Fin 2 → Fin 2 → ℂ) _ _ τ)
    (hτ : ∀ x, (τ x).PosSemidef) (htr : ∀ x, (τ x).trace=1)
    (u : Fin 3 → ℝ) : Integrable (fun x => dotProduct u (blochCoord (τ x))) μ := by
  have hi (i j : Fin 2) : Integrable (fun x => τ x i j) μ :=
    ⟨((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hm)).aestronglyMeasurable,
      HasFiniteIntegral.of_bounded (Eventually.of_forall fun x =>
        density_entry_norm_le_one _ (hτ x) (htr x) i j)⟩
  simp_rw [← fun x => spin_trace_state u (τ x) (hτ x).1]
  have he : Integrable (fun x => trace (spin u * τ x)) μ := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    exact integrable_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => (hi j i).const_mul _))
  exact Complex.reCLM.integrable_comp he

theorem spin_abs_from_basis_model {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (τ : Ω → Local 2)
    (hm : @Measurable Ω (Fin 2 → Fin 2 → ℂ) _ _ τ)
    (hτ : ∀ x, (τ x).PosSemidef) (htr : ∀ x, (τ x).trace=1)
    (hmodel : ∀ U : UnitaryMatrices 2, ∃ κ : Kernel Ω (Fin 2), IsMarkovKernel κ ∧
      ∀ a i j, (∫ x, (κ x {a}).toReal • τ x i j ∂μ) =
        conditional (basisProjector U a) (state 2 (critical 2)) i j)
    (u : Fin 3 → ℝ) (hu : dotProduct u u=1) :
    (∫ x, |dotProduct u (blochCoord (τ x))| ∂μ)=1/2 := by
  obtain ⟨U,hU⟩ := basisMinimum_spin_abs u hu
  let f := fun x => |dotProduct u (blochCoord (τ x))|
  have hi : Integrable f μ := (spin_bloch_dot_integrable μ τ hm hτ htr u).abs
  have hscore := critical_basis_model_all_scores (n:=0) μ τ hm hτ htr hmodel U
  simp_rw [fun x => hU (τ x) (hτ x).1 (htr x)] at hscore
  change (∫ x, (1 - f x)/2 ∂μ) = _ at hscore
  rw [integral_div, integral_sub (integrable_const 1) hi] at hscore
  simp at hscore
  linarith

theorem response_trace_integrable {Ω L : Type*} [MeasurableSpace Ω] [MeasurableSpace L]
    [MeasurableSingletonClass L] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (τ : Ω → Bipartite 2) (hm : @Measurable Ω (Twin 2 → Twin 2 → ℂ) _ _ τ)
    (hτ : ∀ x, (τ x).PosSemidef) (htr : ∀ x, (τ x).trace=1)
    (κ : Kernel Ω L) [IsMarkovKernel κ] (a : L) (T : Bipartite 2) :
    Integrable (fun x => (κ x {a}).toReal * (trace (T*τ x)).re) μ := by
  have hi (i j) := integrable_smul_kernelEvent κ _
    (twin_entries_integrable μ τ hm hτ htr i j) (measurableSet_singleton a)
  have he : Integrable (fun x => trace (T*((κ x {a}).toReal • τ x))) μ := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    exact integrable_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => (hi j i).const_mul _))
  have hRe := Complex.reCLM.integrable_comp he
  simpa only [Complex.reCLM_apply, Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using hRe

theorem spin_cap_twin_product {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (τ : Ω → Bipartite 2)
    (hm : @Measurable Ω (Twin 2 → Twin 2 → ℂ) _ _ τ)
    (hτ : ∀ x, (τ x).PosSemidef) (htr : ∀ x, (τ x).trace=1)
    (hProd : ∀ᵐ x ∂μ, τ x = localTensor (traceRight (τ x)) (traceLeft (τ x)))
    (u v : Fin 3 → ℝ) (hu : dotProduct u u=1) (hv : dotProduct v v=1)
    (habs₁ : (∫ x, |dotProduct u (blochCoord (traceRight (τ x)))| ∂μ)=1/2)
    (habs₂ : (∫ x, |dotProduct v (blochCoord (traceLeft (τ x)))| ∂μ)=1/2)
    (κ : Kernel Ω (Fin 2 × Fin 2)) [IsMarkovKernel κ]
    (hκe : ∀ a i j, (∫ x, (κ x {a}).toReal • τ x i j ∂μ) =
      twinConditional (localTensor (spinEffect u a.1) (spinEffect v a.2))
        (twinState (state 2 (critical 2))) i j) :
    (∫ x, |dotProduct u (blochCoord (traceRight (τ x))) *
      dotProduct v (blochCoord (traceLeft (τ x)))| ∂μ)=1/4 := by
  let x := fun z => dotProduct u (blochCoord (traceRight (τ z)))
  let y := fun z => dotProduct v (blochCoord (traceLeft (τ z)))
  let p := fun z (a : Fin 2 × Fin 2) => (κ z {a}).toReal
  let σ := fun a : Fin 2 × Fin 2 =>
    twinConditional (localTensor (spinEffect u a.1) (spinEffect v a.2)) (twinState (state 2 (critical 2)))
  have hp (z a) : 0≤p z a := ENNReal.toReal_nonneg
  have hps z : (∑ a, p z a)=1 := probability_kernel_sum_singletons κ z
  have hix : Integrable (fun z => |x z|) μ :=
    (spin_bloch_dot_integrable μ (traceRight ∘ τ) (traceRight_measurable τ hm)
      (fun z => traceRight_posSemidef _ (hτ z)) (fun z => (trace_traceRight _).trans (htr z)) u).abs
  have hiy : Integrable (fun z => |y z|) μ :=
    (spin_bloch_dot_integrable μ (traceLeft ∘ τ) (traceLeft_measurable τ hm)
      (fun z => traceLeft_posSemidef _ (hτ z)) (fun z => (trace_traceLeft _).trans (htr z)) v).abs
  have h1 : (fun z => (trace (localTensor (spin u) 1 * τ z)).re) =ᵐ[μ] x := by
    filter_upwards [hProd] with z hz
    change (trace (localTensor (spin u) 1 * τ z)).re = dotProduct u (blochCoord (traceRight (τ z)))
    conv_lhs => rw [hz]
    rw [tensor_trace_mul, one_mul, (trace_traceLeft _).trans (htr z), mul_one, spin_trace_state]
    exact (traceRight_posSemidef _ (hτ z)).1
  have h2 : (fun z => (trace (localTensor 1 (spin v) * τ z)).re) =ᵐ[μ] y := by
    filter_upwards [hProd] with z hz
    change (trace (localTensor 1 (spin v) * τ z)).re = dotProduct v (blochCoord (traceLeft (τ z)))
    conv_lhs => rw [hz]
    rw [tensor_trace_mul, one_mul, (trace_traceRight _).trans (htr z), one_mul, spin_trace_state]
    exact (traceLeft_posSemidef _ (hτ z)).1
  have h3 : (fun z => (trace (localTensor (spin u) (spin v) * τ z)).re) =ᵐ[μ] fun z => x z*y z := by
    filter_upwards [hProd] with z hz
    change (trace (localTensor (spin u) (spin v) * τ z)).re = _
    conv_lhs => rw [hz]
    rw [tensor_trace_mul, Complex.mul_re,
      spin_trace_product_real v _ (traceLeft_posSemidef _ (hτ z)).1, mul_zero, sub_zero,
      spin_trace_state u _ (traceRight_posSemidef _ (hτ z)).1,
      spin_trace_state v _ (traceLeft_posSemidef _ (hτ z)).1]
  have hs₁ (a) : Integrable (fun z => p z a*x z) μ :=
    (response_trace_integrable μ τ hm hτ htr κ a (localTensor (spin u) 1)).congr
      (h1.mono fun z hz => congrArg (fun t : ℝ => p z a*t) hz)
  have hs₂ (a) : Integrable (fun z => p z a*y z) μ :=
    (response_trace_integrable μ τ hm hτ htr κ a (localTensor 1 (spin v))).congr
      (h2.mono fun z hz => congrArg (fun t : ℝ => p z a*t) hz)
  have hs₃ (a) : Integrable (fun z => p z a*(x z*y z)) μ :=
    (response_trace_integrable μ τ hm hτ htr κ a (localTensor (spin u) (spin v))).congr
      (h3.mono fun z hz => congrArg (fun t : ℝ => p z a*t) hz)
  have e₁ (a : Fin 2 × Fin 2) : (∫ z, p z a*x z ∂μ) = -(qubitOutcomeSign a.1)/8 := by
    calc
      _ = ∫ z, p z a * (trace (localTensor (spin u) 1 * τ z)).re ∂μ :=
        integral_congr_ae (h1.mono fun z hz => congrArg (fun t : ℝ => p z a*t) hz.symm)
      _ = _ := by
        rw [product_physical_score μ τ hm hτ htr κ σ hκe,
          (spin_product_conditional_traces u v hu hv a.1 a.2).1]
        simp [← Complex.ofReal_div]
  have e₂ (a : Fin 2 × Fin 2) : (∫ z, p z a*y z ∂μ) = -(qubitOutcomeSign a.2)/8 := by
    calc
      _ = ∫ z, p z a * (trace (localTensor 1 (spin v) * τ z)).re ∂μ :=
        integral_congr_ae (h2.mono fun z hz => congrArg (fun t : ℝ => p z a*t) hz.symm)
      _ = _ := by
        rw [product_physical_score μ τ hm hτ htr κ σ hκe,
          (spin_product_conditional_traces u v hu hv a.1 a.2).2.1]
        simp [← Complex.ofReal_div]
  have e₃ (a : Fin 2 × Fin 2) : (∫ z, p z a*(x z*y z) ∂μ) =
      (qubitOutcomeSign a.1)*(qubitOutcomeSign a.2)/16 := by
    calc
      _ = ∫ z, p z a * (trace (localTensor (spin u) (spin v) * τ z)).re ∂μ :=
        integral_congr_ae (h3.mono fun z hz => congrArg (fun t : ℝ => p z a*t) hz.symm)
      _ = _ := by
        rw [product_physical_score μ τ hm hτ htr κ σ hκe,
          (spin_product_conditional_traces u v hu hv a.1 a.2).2.2]
        simp [← Complex.ofReal_div]
  have r₁ (a : Fin 2 × Fin 2) : (fun z => p z a*(qubitOutcomeSign a.1*x z)) =
      fun z => qubitOutcomeSign a.1*(p z a*x z) := by funext z; ring
  have r₂ (a : Fin 2 × Fin 2) : (fun z => p z a*(qubitOutcomeSign a.2*y z)) =
      fun z => qubitOutcomeSign a.2*(p z a*y z) := by funext z; ring
  have r₃ (a : Fin 2 × Fin 2) : (fun z => p z a*((qubitOutcomeSign a.1*x z)*(qubitOutcomeSign a.2*y z))) =
      fun z => (qubitOutcomeSign a.1*qubitOutcomeSign a.2)*(p z a*(x z*y z)) := by funext z; ring
  have i₁ (a) : Integrable (fun z => p z a*(qubitOutcomeSign a.1*x z)) μ := by
    rw [r₁]; exact (hs₁ a).const_mul _
  have i₂ (a) : Integrable (fun z => p z a*(qubitOutcomeSign a.2*y z)) μ := by
    rw [r₂]; exact (hs₂ a).const_mul _
  have i₃ (a) : Integrable (fun z => p z a*((qubitOutcomeSign a.1*x z)*(qubitOutcomeSign a.2*y z))) μ := by
    rw [r₃]; exact (hs₃ a).const_mul _
  apply product_sign_saturation_absolute μ p hp hps x y hix hiy habs₁ habs₂
    (integrable_finset_sum _ (fun a _ => i₁ a)) (integrable_finset_sum _ (fun a _ => i₂ a))
  · rw [integral_finset_sum _ (fun a _ => i₁ a)]
    simp_rw [r₁,integral_const_mul,e₁]
    norm_num [Fintype.sum_prod_type, Fin.sum_univ_two, qubitOutcomeSign]
  · rw [integral_finset_sum _ (fun a _ => i₂ a)]
    simp_rw [r₂,integral_const_mul,e₂]
    norm_num [Fintype.sum_prod_type, Fin.sum_univ_two, qubitOutcomeSign]
  · rw [integral_finset_sum _ (fun a _ => i₃ a)]
    simp_rw [r₃,integral_const_mul,e₃]
    norm_num [Fintype.sum_prod_type, Fin.sum_univ_two, qubitOutcomeSign]

#print axioms WernerThreshold.spin_cap_twin_product
end WernerThreshold
