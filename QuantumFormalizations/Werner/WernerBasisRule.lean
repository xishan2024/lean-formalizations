module

public import Mathlib.MeasureTheory.Function.LocallyIntegrable

public import QuantumFormalizations.Werner.WernerRayPartition
public import QuantumFormalizations.Werner.SaturationScore
public import QuantumFormalizations.Werner.TwoCopyTheorem

/-! In the basis case, a deterministic critical response reports a
minimum-overlap outcome almost everywhere. -/

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Set Matrix Filter
open scoped BigOperators Matrix ComplexOrder MeasureTheory ENNReal
namespace WernerThreshold
open WernerProjective
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

theorem werner_basis_rule_reports_minimum {n : ℕ} (U : UnitaryMatrices (n+2)) :
    ∃ f : DensitySpace (Fin (n+2)) → Fin (n+2), Measurable f ∧
      (∀ᵐ x ∂wernerPureRayPrior (n+1), ∀ j,
        basisDiagonal U x.val (f x) ≤ basisDiagonal U x.val j) ∧
      ∀ a i j, (∫ x in f ⁻¹' {a}, x.val i j ∂wernerPureRayPrior (n+1)) =
        conditional (basisProjector U a) (state (n+2) (critical (n+2))) i j := by
  classical
  let μ := wernerPureRayPrior (n+1)
  have hd : 2≤n+2 := by omega
  have hpart (V : UnitaryMatrices (n+2)) :=
    werner_critical_finite_ray_partition (n:=n+1) (m:=n+1) hd (basisProjector V)
      (basisProjector_pvm V).1 (basisProjector_sum V)
  have hmodel (V : UnitaryMatrices (n+2)) :
    ∃ κ : Kernel (DensitySpace (Fin (n+2))) (Fin (n+2)), IsMarkovKernel κ ∧
      ∀ a i j, (∫ x, (κ x {a}).toReal • x.val i j ∂μ) =
        conditional (basisProjector V a) (state (n+2) (critical (n+2))) i j := by
    obtain ⟨f,hf,he⟩ := hpart V
    refine ⟨Kernel.deterministic f hf,inferInstance,fun a i j => ?_⟩
    rw [← he a i j, ← integral_indicator (hf (measurableSet_singleton a))]
    apply integral_congr_ae
    filter_upwards [] with x
    rw [Kernel.deterministic_apply, Measure.dirac_apply' _ (measurableSet_singleton a)]
    by_cases h : f x=a <;> simp [h]
  have hMin : (∫ x, sharedBasisMinimum x.val U ∂μ) = 1/((n:ℝ)+2)^2 :=
    critical_basis_model_all_scores μ Subtype.val density_matrix_measurable
      (fun x => x.property.1) (fun x => x.property.2) hmodel U
  obtain ⟨f,hf,he⟩ := hpart U
  let q (x : DensitySpace (Fin (n+2))) := basisDiagonal U x.val (f x)
  let qTest (a : Fin (n+2)) (x : DensitySpace (Fin (n+2))) :=
    (f ⁻¹' {a}).indicator (fun z => basisDiagonal U z.val a) x
  have hqsum (x) : q x = ∑ a, qTest a x := by
    unfold qTest q
    rw [Finset.sum_eq_single (f x)]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  have hqi (a) : Integrable (qTest a) μ := by
    have hc : Continuous (fun x : DensitySpace (Fin (n+2)) => basisDiagonal U x.val a) :=
      (basisDiagonal_continuous a).comp (continuous_const.prodMk continuous_subtype_val)
    exact (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).indicator
      (hf (measurableSet_singleton a))
  have hq : Integrable q μ := by
    rw [show q = fun x => ∑ a, qTest a x from funext hqsum]
    exact integrable_finset_sum _ (fun a _ => hqi a)
  have hEval (a : Fin (n+2)) :
      (∫ x, qTest a x ∂μ) = (whiteWeight (n+2) (critical (n+2))).re := by
    unfold qTest
    rw [integral_indicator (hf (measurableSet_singleton a))]
    simp_rw [basisDiagonal, ← trace_outer_mul]
    have hi (i j) : Integrable (fun x : DensitySpace (Fin (n+2)) => x.val i j)
        (μ.restrict (f ⁻¹' {a})) :=
      ((densityEntry_continuous i j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).integrableOn
    have hm := integral_real_trace_mul_matrix_entries (μ.restrict (f ⁻¹' {a})) Subtype.val hi (basisProjector U a)
    have E : (Matrix.of fun i j => ∫ x in f ⁻¹' {a}, x.val i j ∂μ) =
        conditional (basisProjector U a) (state (n+2) (critical (n+2))) := by
      ext i j
      exact he a i j
    rw [E,matching_projector _ _ (basisProjector_trace U a) (basisProjector_idempotent U a)] at hm
    exact hm
  have hScore : (∫ x, q x ∂μ) = 1/((n:ℝ)+2)^2 := by
    simp_rw [hqsum]
    rw [integral_finset_sum _ (fun a _ => hqi a)]
    simp_rw [hEval]
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    have heq : whiteWeight (n+2) (critical (n+2)) = (1/((n+2:ℕ):ℂ)^3) := by
      unfold whiteWeight critical
      ring
    rw [heq,show (1:ℂ)/(((n+2:ℕ):ℂ)^3) =
        (((1:ℝ)/(((n+2:ℕ):ℝ)^3):ℝ):ℂ) by push_cast; rfl,Complex.ofReal_re]
    have hn : (((n+2:ℕ):ℝ))≠0 := by positivity
    push_cast at hn ⊢
    field_simp
    <;> ring
  have hfint : Integrable (fun x : DensitySpace (Fin (n+2)) => sharedBasisMinimum x.val U) μ := by
    unfold sharedBasisMinimum
    exact ((leastRawExp_continuous (n+1)).comp
      (continuous_pi fun i => (basisDiagonal_continuous i).comp
        (continuous_const.prodMk continuous_subtype_val))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
  have H (x : DensitySpace (Fin (n+2))) : 0≤q x - sharedBasisMinimum x.val U :=
    sub_nonneg.mpr (Finset.inf'_le _ (Finset.mem_univ (f x)))
  have hzero : (∫ x, q x - sharedBasisMinimum x.val U ∂μ)=0 := by
    rw [integral_sub hq hfint,hScore,hMin,sub_self]
  have hEq := (integral_eq_zero_iff_of_nonneg H (hq.sub hfint)).1 hzero
  refine ⟨f,hf,?_,he⟩
  filter_upwards [hEq] with x hx
  have hx' : q x=sharedBasisMinimum x.val U := sub_eq_zero.mp hx
  intro j
  change q x ≤ _
  rw [hx']
  exact Finset.inf'_le _ (Finset.mem_univ j)

#print axioms WernerThreshold.werner_basis_rule_reports_minimum
end WernerThreshold
