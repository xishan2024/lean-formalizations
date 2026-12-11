module

public import QuantumFormalizations.Werner.DensityStrictness
public import QuantumFormalizations.Werner.ProjectiveUpper

/-! Pointwise basis constraint for any common Werner model. -/

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Matrix Set Filter
open scoped BigOperators ComplexConjugate Matrix ComplexOrder MeasureTheory ENNReal
namespace WernerThreshold
open WernerProjective
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

theorem projective_model_min_score {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (η : ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (τ : Ω → Local (n+1)) (hτm : @Measurable Ω (Fin (n+1) → Fin (n+1) → ℂ) _ _ τ)
    (hτ : ∀ x, (τ x).PosSemidef) (htr : ∀ x, (τ x).trace=1)
    (U : UnitaryMatrices (n+1))
    (κ : Kernel Ω (Fin (n+1))) [hκ : IsMarkovKernel κ]
    (hm : ∀ a i j, (∫ x, (κ x {a}).toReal • τ x i j ∂μ) =
      conditional (basisProjector U a) (state (n+1) (η : ℂ)) i j) :
    (∫ x, sharedBasisMinimum (τ x) U ∂μ) ≤ (1-η)/((n+1:ℕ):ℝ) := by
  let q := fun U x i => basisDiagonal U (τ x) i
  let p := fun x (a : Fin (n+1)) => (κ x {a}).toReal
  have hp (x a) : 0≤p x a := ENNReal.toReal_nonneg
  have hps (x) : (∑ i, p x i)=1 := kernel_singleton_toReal_sum κ x
  have hpm (a) : Measurable fun x => p x a :=
    (κ.measurable_coe (measurableSet_singleton a)).ennreal_toReal
  have hτi (i j) : Integrable (fun x => τ x i j) μ := by
    have he : Measurable (fun x => τ x i j) :=
      (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hτm)
    exact ⟨he.aestronglyMeasurable, HasFiniteIntegral.of_bounded
      (Eventually.of_forall fun x => density_entry_norm_le_one _ (hτ x) (htr x) i j)⟩
  have hi (a) (i j) : Integrable (fun x => p x a • τ x i j) μ :=
    integrable_smul_kernelEvent κ _ (hτi i j) (measurableSet_singleton a)
  have hk (a : Fin (n+1)) :
      Integrable (fun x => sesqMatrix (fun i j => p x a • τ x i j)
        (unitaryColumn U a) (unitaryColumn U a)) μ := by
    simp_rw [show ∀ x : Ω,
      sesqMatrix (fun i j => p x a • τ x i j) (unitaryColumn U a) (unitaryColumn U a) =
        ∑ i, ∑ j, conj (unitaryColumn U a i) * (p x a • τ x i j) * unitaryColumn U a j
      from fun x => sesqMatrix_expand _ _ _]
    exact integrable_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ =>
      ((hi a i j).const_mul _).mul_const _))
  have hscalar (x : Ω) (a : Fin (n+1)) :
      (sesqMatrix (fun i j => p x a • τ x i j) (unitaryColumn U a) (unitaryColumn U a)).re =
        p x a * q U x a := by
    have he : sesqMatrix (fun i j => p x a • τ x i j) (unitaryColumn U a) (unitaryColumn U a) =
        (p x a : ℂ) * sesqMatrix (τ x) (unitaryColumn U a) (unitaryColumn U a) := by
      rw [sesqMatrix_expand (fun i j => p x a • τ x i j), sesqMatrix_expand (τ x)]
      simp only [Complex.real_smul, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
    rw [he]
    simp [q, basisDiagonal, Complex.mul_re]
  have hpi (a : Fin (n+1)) : Integrable (fun x => p x a * q U x a) μ := by
    simp_rw [← hscalar]
    exact Complex.reCLM.integrable_comp (hk a)
  have hsum : (∫ x, ∑ a, p x a * q U x a ∂μ) = (1-η)/((n+1:ℕ):ℝ) := by
    rw [integral_finset_sum _ (fun a _ => hpi a)]
    have hver (a : Fin (n+1)) :
        (∫ x, p x a * q U x a ∂μ) = (whiteWeight (n+1) (η:ℂ)).re := by
      simp_rw [← hscalar]
      have hre : (∫ x, (sesqMatrix (fun i j => p x a • τ x i j)
          (unitaryColumn U a) (unitaryColumn U a)).re ∂μ) =
          (∫ x, sesqMatrix (fun i j => p x a • τ x i j)
            (unitaryColumn U a) (unitaryColumn U a) ∂μ).re := integral_re (hk a)
      rw [hre, integral_sesqMatrix _ _ (hi a)]
      simp_rw [show (fun i j => ∫ x, p x a • τ x i j ∂μ) =
        conditional (basisProjector U a) (state (n+1) (η : ℂ)) by ext i j; exact hm a i j]
      rw [← trace_outer_mul]
      exact congrArg Complex.re (matching_projector (basisProjector U a) (η:ℂ)
        (basisProjector_trace U a) (basisProjector_idempotent U a))
    simp_rw [hver]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [show whiteWeight (n+1) (η : ℂ) = (((1-η)/(((n+1:ℕ):ℝ)^2) : ℝ):ℂ) by simp [whiteWeight]]
    simp only [Complex.ofReal_re]
    have hdR : ((n+1:ℕ):ℝ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
    field_simp
    <;> ring

  rw [← hsum]
  have hml : Measurable fun x => sharedBasisMinimum (τ x) U := by
    let qf : Ω → Fin (n+1) → ℝ := fun x i => basisDiagonal U (τ x) i
    have hqf : Measurable qf := Measurable.of_eval (fun i => by
      have hc : Continuous (fun B : Fin (n+1) → Fin (n+1) → ℂ => basisDiagonal U B i) :=
        (basisDiagonal_continuous i).comp (continuous_const.prodMk continuous_id)
      exact hc.measurable.comp hτm)
    exact (leastRawExp_continuous n).measurable.comp hqf
  have hmb (x : Ω) : ‖sharedBasisMinimum (τ x) U‖≤1 := by
    have h0 : 0 ≤ sharedBasisMinimum (τ x) U := by
      unfold sharedBasisMinimum leastRawExp
      apply Finset.le_inf' _ _
      intro i _
      exact (basisDiagonal_bounds U (τ x) (hτ x) (htr x) i).1
    have h1 : sharedBasisMinimum (τ x) U ≤ 1 :=
      (Finset.inf'_le _ (Finset.mem_univ (0 : Fin (n+1)))).trans
        (basisDiagonal_bounds U (τ x) (hτ x) (htr x) 0).2
    simpa only [Real.norm_eq_abs, abs_of_nonneg h0] using h1
  have hmi : Integrable (fun x => sharedBasisMinimum (τ x) U) μ :=
    ⟨hml.aestronglyMeasurable, HasFiniteIntegral.of_bounded (Eventually.of_forall hmb)⟩
  exact integral_mono hmi (integrable_finset_sum _ (fun i _ => hpi i)) fun x =>
    postprocessing_min_bound (p x) (q U x) _ (hp x) (hps x)
      (fun i => Finset.inf'_le _ (Finset.mem_univ i))

#print axioms WernerThreshold.projective_model_min_score
end WernerThreshold
