module

public import QuantumFormalizations.Werner.CriticalPurity
public import QuantumFormalizations.Werner.PureMarginal
public import QuantumFormalizations.Werner.TwoCopyWitness
public import QuantumFormalizations.Werner.StateDensity

/-! The physical joint Bell-outcome obstruction for dimension at least three. -/

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Matrix Filter
open scoped BigOperators ComplexOrder Matrix MeasureTheory
namespace WernerThreshold
open WernerProjective

theorem twin_density_entry_norm_le_one {d : ℕ} (A : Bipartite d) (hA : A.PosSemidef)
    (htr : A.trace=1) (i j : Twin d) : ‖A i j‖≤1 := by
  let e : Fin (d*d) ≃ Twin d := finProdFinEquiv.symm
  let B : Local (d*d) := A.submatrix e e
  have ht : B.trace=1 := (Equiv.sum_comp e (fun k => A k k)).trans htr
  have he := density_entry_norm_le_one B (hA.submatrix e) ht (e.symm i) (e.symm j)
  simpa only [B, Matrix.submatrix_apply, Equiv.apply_symm_apply] using he

theorem traceRight_tensor {d : ℕ} (A B : Local d) :
    traceRight (localTensor A B) = B.trace • A := by
  ext i j
  change (∑ k, A i j * B k k) = (∑ k, B k k) * A i j
  rw [← Finset.mul_sum, mul_comm]

theorem traceRight_twin_basis {d : ℕ} (hd : 2≤d) (η : ℂ) (A : Local d) :
    traceRight (twinConditional (localTensor A 1) (twinState (state d η))) =
      conditional A (state d η) := by
  have hn : (d:ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  rw [twinConditional_tensor, traceRight_tensor, state_marginal hd, Matrix.trace_smul,
    Matrix.trace_one, Fintype.card_fin, smul_eq_mul, inv_mul_cancel₀ hn, one_smul]

theorem traceRight_measurable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (τ : Ω → Bipartite d)
    (hm : @Measurable Ω (Twin d → Twin d → ℂ) _ _ τ) :
    @Measurable Ω (Fin d → Fin d → ℂ) _ _ (traceRight ∘ τ) := by
  apply measurable_pi_lambda
  intro i
  apply measurable_pi_lambda
  intro j
  change Measurable (fun x => ∑ k : Fin d, τ x (i,k) (j,k))
  exact Finset.measurable_sum Finset.univ fun k _ =>
    (measurable_pi_apply (j,k)).comp ((measurable_pi_apply (i,k)).comp hm)

theorem twin_entries_integrable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (τ : Ω → Bipartite d)
    (hm : @Measurable Ω (Twin d → Twin d → ℂ) _ _ τ)
    (hτ : ∀ x, (τ x).PosSemidef) (htr : ∀ x, (τ x).trace=1)
    (i j : Twin d) : Integrable (fun x => τ x i j) μ :=
  ⟨((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hm)).aestronglyMeasurable,
    HasFiniteIntegral.of_bounded (Eventually.of_forall fun x =>
      twin_density_entry_norm_le_one _ (hτ x) (htr x) i j)⟩

theorem twin_model_impossible_dge3 {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 1≤n)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (τ : Ω → Bipartite (n+2))
    (hm : @Measurable Ω (Twin (n+2) → Twin (n+2) → ℂ) _ _ τ)
    (hτ : ∀ x, (τ x).PosSemidef) (htr : ∀ x, (τ x).trace=1)
    (hlocal : ∀ U : UnitaryMatrices (n+2), ∃ κ : Kernel Ω (Fin (n+2)), IsMarkovKernel κ ∧
      ∀ a i j, (∫ x, (κ x {a}).toReal • τ x i j ∂μ) =
        twinConditional (localTensor (basisProjector U a) 1)
          (twinState (state (n+2) (critical (n+2)))) i j)
    (hbell : ∃ κ : Kernel Ω (Fin 2), IsMarkovKernel κ ∧
      ∀ i j, (∫ x, (κ x {0}).toReal • τ x i j ∂μ) = bellSigma n i j) : False := by
  have hpos x := traceRight_posSemidef (τ x) (hτ x)
  have htrace x := (trace_traceRight (τ x)).trans (htr x)
  have hloc (U : UnitaryMatrices (n+2)) : ∃ κ : Kernel Ω (Fin (n+2)), IsMarkovKernel κ ∧
      ∀ a i j, (∫ x, (κ x {a}).toReal • traceRight (τ x) i j ∂μ) =
        conditional (basisProjector U a) (state (n+2) (critical (n+2))) i j := by
    obtain ⟨κ,hκ,he⟩ := hlocal U
    letI := hκ
    refine ⟨κ,hκ,fun a i j => ?_⟩
    simp only [traceRight, Finset.smul_sum]
    rw [integral_finset_sum _ (fun k _ => integrable_smul_kernelEvent κ _
      (twin_entries_integrable μ τ hm hτ htr (i,k) (j,k)) (measurableSet_singleton a))]
    simp_rw [he]
    exact congrArg (fun A : Local (n+2) => A i j) (traceRight_twin_basis (by omega) _ _)
  have hpure := critical_basis_model_ae_outer μ (traceRight ∘ τ) (traceRight_measurable τ hm) hpos htrace hloc
  have hppt : ∀ᵐ x ∂μ, (partialTranspose₂ (τ x)).PosSemidef := by
    filter_upwards [hpure] with x hx
    obtain ⟨v,hv,he⟩ := hx
    obtain ⟨B,hB,hfact⟩ := pure_marginal_factors (τ x) (hτ x) v hv he
    have hf : τ x = localTensor (outer v) B := by
      ext ⟨a,b⟩ ⟨c,e⟩
      exact hfact a b c e
    rw [hf]
    exact product_PPT (outer_posSemidef v) hB
  obtain ⟨κ,hκ,hκe⟩ := hbell
  letI := hκ
  let G (x : Ω) : Bipartite (n+2) := (κ x {0}).toReal • partialTranspose₂ (τ x)
  have hGi (i j : Twin (n+2)) : Integrable (fun x => G x i j) μ :=
    integrable_smul_kernelEvent κ _
      (twin_entries_integrable μ τ hm hτ htr _ _) (measurableSet_singleton _)
  have hGe : (fun i j => ∫ x, G x i j ∂μ) = partialTranspose₂ (bellSigma n) := by
    ext ⟨a,b⟩ ⟨c,e⟩
    exact hκe (a,e) (c,b)
  let v := singletVector n
  have hGi' : Integrable (fun x => sesqMatrix (G x) v v) μ := by
    simp_rw [sesqMatrix_expand]
    exact integrable_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ =>
      ((hGi i j).const_mul _).mul_const _))
  have hnonneg : 0 ≤ ∫ x, (sesqMatrix (G x) v v).re ∂μ := by
    apply integral_nonneg_of_ae
    filter_upwards [hppt] with x hx
    change (0:ℝ)≤(sesqMatrix ((κ x {0}).toReal • partialTranspose₂ (τ x)) v v).re
    unfold sesqMatrix
    rw [Matrix.smul_mulVec, dotProduct_smul]
    have hh := hx.re_dotProduct_nonneg v
    rw [RCLike.re_to_complex] at hh
    simpa only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      using mul_nonneg ENNReal.toReal_nonneg hh
  have hre : (∫ x, (sesqMatrix (G x) v v).re ∂μ) =
      (∫ x, sesqMatrix (G x) v v ∂μ).re := integral_re hGi'
  rw [hre, integral_sesqMatrix _ _ hGi, hGe] at hnonneg
  have hneg := eq13_negativity n hn
  rw [singletExpectation_quadratic] at hneg
  exact (not_lt_of_ge hnonneg) hneg

#print axioms WernerThreshold.twin_model_impossible_dge3
end WernerThreshold
