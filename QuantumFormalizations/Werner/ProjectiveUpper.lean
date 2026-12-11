module

public import QuantumFormalizations.Werner.ProjectiveMatrices
public import QuantumFormalizations.Werner.Visibility

/-! The projective Werner steering obstruction for any measurable hidden
state space and any common hidden-state probability law. -/

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Matrix Set Filter
open scoped BigOperators ComplexConjugate Matrix ComplexOrder MeasureTheory ENNReal
namespace WernerThreshold
open WernerProjective
set_option maxHeartbeats 1000000

theorem density_entry_norm_le_one {d : ℕ} (A : Local d) (hA : A.PosSemidef)
    (ht : A.trace=1) (i j : Fin d) : ‖A i j‖≤1 := by
  have hn (k a : Fin d) : ‖spectralVector hA k a‖≤1 := by
    have hh : Complex.normSq (spectralVector hA k a) ≤ 1 := by
      rw [← spectralVector_sum_normSq A hA k]
      exact Finset.single_le_sum (fun b _ => Complex.normSq_nonneg _) (Finset.mem_univ a)
    rw [← Complex.sq_norm] at hh
    nlinarith [norm_nonneg (spectralVector hA k a)]
  rw [spectralVector_entries hA, ← trace_one_sum_eigenvalues A hA ht]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro k _
  simp only [norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (hA.eigenvalues_nonneg k)]
  have hb : ‖spectralVector hA k i‖ * ‖spectralVector hA k j‖ ≤ 1 := by
    exact mul_le_one₀ (hn k i) (norm_nonneg _) (hn k j)
  simpa using mul_le_mul_of_nonneg_left hb (hA.eigenvalues_nonneg k)

theorem kernel_singleton_toReal_sum {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (κ : Kernel Ω (Fin m)) [IsMarkovKernel κ] (x : Ω) :
    (∑ i : Fin m, (κ x {i}).toReal) = 1 := by
  rw [← ENNReal.toReal_sum (fun i _ => measure_ne_top _ _)]
  have he := sum_measure_singleton (μ:=κ x) (s := (Finset.univ : Finset (Fin m)))
  simpa using congrArg ENNReal.toReal he

/-- A common model for all rank-one projective bases forces Werner visibility
at most 1−1/d. The response kernels can be chosen independently by setting. -/
theorem werner_projective_upper {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hd : 2 ≤ n+1)
    (η : ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (τ : Ω → Local (n+1)) (hτm : @Measurable Ω (Fin (n+1) → Fin (n+1) → ℂ) _ _ τ)
    (hτ : ∀ x, (τ x).PosSemidef) (htr : ∀ x, (τ x).trace=1)
    (hmodel : ∀ U : UnitaryMatrices (n+1), ∃ κ : Kernel Ω (Fin (n+1)), IsMarkovKernel κ ∧
      ∀ a i j, (∫ x, (κ x {a}).toReal • τ x i j ∂μ) =
        conditional (basisProjector U a) (state (n+1) (η : ℂ)) i j) :
    η ≤ 1-1/((n+1 : ℕ) : ℝ) := by
  let q := fun U x i => basisDiagonal U (τ x) i
  have hqm : Measurable (Function.uncurry q) := by
    apply measurable_pi_lambda
    intro i
    have hc : Continuous (fun p : UnitaryMatrices (n+1) × (Fin (n+1) → Fin (n+1) → ℂ) =>
        basisDiagonal p.1 p.2 i) := basisDiagonal_continuous i
    let f : UnitaryMatrices (n+1) × Ω → UnitaryMatrices (n+1) ×
        (Fin (n+1) → Fin (n+1) → ℂ) := fun p => (p.1, τ p.2)
    have hf : Measurable f := measurable_fst.prodMk (hτm.comp measurable_snd)
    exact hc.measurable.comp hf
  have hq (U) (x) (i) := basisDiagonal_bounds U (τ x) (hτ x) (htr x) i
  have hspec (x : Ω) : ∃ (w : Fin (n+1) → ℝ) (v : Fin (n+1) → Fin (n+1) → ℂ),
      (∀ j, 0≤w j) ∧ (∑ j, w j)=1 ∧ (∀ j, (∑ i, Complex.normSq (v j i))=1) ∧
      ∀ U i, q U x i = ∑ j, w j * pureBasisDiagonal n U (v j) i :=
    ⟨(hτ x).1.eigenvalues, spectralVector (hτ x), (hτ x).eigenvalues_nonneg,
      trace_one_sum_eigenvalues _ (hτ x) (htr x),
      spectralVector_sum_normSq _ (hτ x), fun U i => basisDiagonal_spectral U _ (hτ x) i⟩
  let observed := (1-η)/((n+1:ℕ):ℝ)
  have hb := sameBasis_matching_lower_bound μ n q hqm hq hspec observed ?_
  · apply le_of_not_gt
    intro hn
    have hlt := (matching_below_bound hd η).2 hn
    exact (not_lt_of_ge (by simpa only [observed, Nat.cast_add, Nat.cast_one] using hb)) hlt
  · intro U
    obtain ⟨κ,hκ,hm⟩ := hmodel U
    letI := hκ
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
    refine ⟨p,hp,hps,integrable_finset_sum _ (fun i _ => hpi i), ?_⟩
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
    unfold observed
    have hdR : ((n+1:ℕ):ℝ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
    field_simp
    <;> ring

#print axioms WernerThreshold.werner_projective_upper
end WernerThreshold
