module

public import Mathlib.MeasureTheory.Function.LocallyIntegrable

public import QuantumFormalizations.Werner.FiniteResponse
public import QuantumFormalizations.Werner.MarkovMix
public import QuantumFormalizations.Werner.Algebra

@[expose] public section

noncomputable section


namespace WernerThreshold
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators ComplexConjugate ComplexOrder Matrix

theorem criticalEffectEntry_physical {d : ℕ} (hd : 2 ≤ d)
    (A : Matrix (Fin d) (Fin d) ℂ) (i j : Fin d) :
    criticalEffectEntry A i j = conditional A (state d (critical d)) i j := by
  rw [conditional_critical hd]
  simp only [criticalEffectEntry, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul]
  ring

theorem conditional_visibility_interpolation {d : ℕ} (hd : 2 ≤ d)
    (A : Matrix (Fin d) (Fin d) ℂ) (θ : ℝ) (i j : Fin d) :
    (1-θ) • ((d : ℂ)⁻¹ * (A.trace/(d : ℂ)) * (if i=j then 1 else 0)) +
      θ • criticalEffectEntry A i j =
        conditional A (state d ((θ : ℂ)*critical d)) i j := by
  have h0 : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have h1 : (d : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show d ≠ 1 by omega))
  rw [conditional_state]
  simp only [whiteWeight, antisymmetricWeight, critical, criticalEffectEntry,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
  by_cases hij : i=j <;> simp [hij] <;> field_simp <;> ring

theorem response_at_visibility_from_critical {n : ℕ} (hd : 2 ≤ n+1)
    {O : Type*} [MeasurableSpace O]
    (A : Set O → Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (p : Measure O) [IsProbabilityMeasure p]
    (hp : ∀ S, MeasurableSet S → ((p S).toReal : ℂ) = (A S).trace / ((n+1 : ℕ) : ℂ))
    (κ : Kernel (WernerSphere (n+1)) O) [IsMarkovKernel κ]
    (hκ : ∀ S, MeasurableSet S → ∀ i j,
      (∫ x, (κ x S).toReal • sphereEntry i j x ∂wernerSpherePrior n) =
        criticalEffectEntry (A S) i j)
    (η : ℝ) (hη0 : 0 ≤ η) (hηcrit : η ≤ 1-1/((n+1 : ℕ) : ℝ)) :
    ∃ k : Kernel (WernerSphere (n+1)) O, IsMarkovKernel k ∧
      ∀ S, MeasurableSet S → ∀ i j,
        (∫ x, (k x S).toReal • sphereEntry i j x ∂wernerSpherePrior n) =
        conditional (A S) (state (n+1) (η : ℂ)) i j := by
  let d := n+1
  let t : ℝ := 1-1/(d : ℝ)
  have ht : 0 < t := by
    have hd' : (1:ℝ) < (d:ℝ) := by exact_mod_cast (show 1 < d by omega)
    unfold t
    exact sub_pos.mpr (div_lt_one (by positivity) |>.mpr hd')
  let θ := η/t
  have hθ0 : 0 ≤ θ := div_nonneg hη0 ht.le
  have hθ1 : θ ≤ 1 := (div_le_one ht).mpr hηcrit
  refine ⟨mixMarkovKernel κ p θ, mixMarkovKernel_markov κ p θ hθ0 hθ1, ?_⟩
  intro S hS i j
  have hg : Integrable (sphereEntry i j) (wernerSpherePrior n) :=
    (continuous_sphereEntry i j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [mixMarkovKernel_integral κ p θ hθ0 hθ1 _ _ hg S
    (integrable_smul_kernelEvent κ _ hg hS), sphereState_mean, hκ S hS]
  have hη : (θ : ℂ)*(critical d) = (η : ℂ) := by
    have htC : (t : ℂ) = critical d := by simp [t, critical]
    rw [← htC, ← Complex.ofReal_mul]
    exact_mod_cast (show θ*t = η from div_mul_cancel₀ η ht.ne')
  rw [← hη, ← conditional_visibility_interpolation hd (A S) θ i j]
  simp [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_inv,
    Complex.ofReal_natCast, hp S hS]
  ring

open scoped MeasureTheory

noncomputable def criticalOutcomeLaw {n : ℕ} {O : Type*} [MeasurableSpace O]
    (κ : Kernel (WernerSphere (n+1)) O) : Measure O :=
  (wernerSpherePrior n ⊗ₘ κ).snd

instance criticalOutcomeLaw_probability {n : ℕ} {O : Type*} [MeasurableSpace O]
    (κ : Kernel (WernerSphere (n+1)) O) [IsMarkovKernel κ] :
    IsProbabilityMeasure (criticalOutcomeLaw κ) := by
  unfold criticalOutcomeLaw
  infer_instance

theorem criticalEffectEntry_trace {d : ℕ} (hd : 0 < d) (A : Matrix (Fin d) (Fin d) ℂ) :
    (∑ i, criticalEffectEntry A i i) = A.trace / (d : ℂ) := by
  have h0 : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  simp only [criticalEffectEntry, if_true, mul_one]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  change ((d : ℂ)*(((d : ℂ)+1)*(A.trace/(d : ℂ))) - A.trace) / (d : ℂ)^2 = _
  field_simp <;> ring

theorem criticalOutcomeLaw_normalized_trace {n : ℕ} {O : Type*} [MeasurableSpace O]
    (A : Set O → Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (κ : Kernel (WernerSphere (n+1)) O) [IsMarkovKernel κ]
    (hκ : ∀ S, MeasurableSet S → ∀ i j,
      (∫ x, (κ x S).toReal • sphereEntry i j x ∂wernerSpherePrior n) =
        criticalEffectEntry (A S) i j) (S : Set O) (hS : MeasurableSet S) :
    ((criticalOutcomeLaw κ S).toReal : ℂ) = (A S).trace / ((n+1 : ℕ) : ℂ) := by
  let μ := wernerSpherePrior n
  let f := fun x => (κ x S).toReal
  have hfi : Integrable f μ := by
    apply integrable_of_le_of_le (f := f) (g₁ := fun _ => 0) (g₂ := fun _ => 1)
      (Kernel.measurable_coe κ hS).ennreal_toReal.aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun _ => ENNReal.toReal_nonneg
    · apply Filter.Eventually.of_forall
      intro x
      have H : κ x S ≤ 1 := by
        simpa only [measure_univ] using (measure_mono (subset_univ S) : κ x S ≤ κ x univ)
      simpa only [f, ← ENNReal.toReal_one] using
        (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.one_ne_top).mpr H
    · exact integrable_const _
    · exact integrable_const _
  have Hlaw : criticalOutcomeLaw κ S = ∫⁻ x, κ x S ∂μ := by
    unfold criticalOutcomeLaw
    change (μ ⊗ₘ κ).map Prod.snd S = _
    rw [Measure.map_apply measurable_snd hS]
    rw [show Prod.snd ⁻¹' S = (univ : Set (WernerSphere (n+1))) ×ˢ S by ext x; simp]
    rw [Measure.compProd_apply_prod MeasurableSet.univ hS, Measure.restrict_univ]
  have h0 : (criticalOutcomeLaw κ S).toReal = ∫ x, f x ∂μ := by
    have h := ofReal_integral_eq_lintegral_ofReal hfi
      (Filter.Eventually.of_forall (fun _ => ENNReal.toReal_nonneg))
    simp_rw [f, ENNReal.ofReal_toReal (measure_ne_top _ _)] at h
    rw [← Hlaw] at h
    have hh : 0 ≤ ∫ x, f x ∂μ := integral_nonneg (fun _ => ENNReal.toReal_nonneg)
    exact (congrArg ENNReal.toReal h).symm.trans (ENNReal.toReal_ofReal hh)
  rw [h0, ← integral_complex_ofReal (μ := μ) (f := f), ← criticalEffectEntry_trace (Nat.succ_pos n)]
  simp_rw [← hκ S hS]
  have hg (i : Fin (n+1)) : Integrable (sphereEntry i i) μ :=
    (continuous_sphereEntry i i).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← integral_finset_sum _ (fun i _ => integrable_smul_kernelEvent κ μ (hg i) hS)]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [← Finset.smul_sum]
  change (f x : ℂ) = f x • (sphereState x).trace
  rw [sphereState_trace, Complex.real_smul, mul_one]

theorem response_borel_visibility {n : ℕ} (hd : 2 ≤ n+1)
    {O : Type*} [MeasurableSpace O]
    (A : Set O → Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (κ : Kernel (WernerSphere (n+1)) O) [IsMarkovKernel κ]
    (hκ : ∀ S, MeasurableSet S → ∀ i j,
      (∫ x, (κ x S).toReal • sphereEntry i j x ∂wernerSpherePrior n) =
        criticalEffectEntry (A S) i j)
    (η : ℝ) (hη0 : 0 ≤ η) (hηcrit : η ≤ 1-1/((n+1 : ℕ) : ℝ)) :
    ∃ k : Kernel (WernerSphere (n+1)) O, IsMarkovKernel k ∧
      ∀ S, MeasurableSet S → ∀ i j,
        (∫ x, (k x S).toReal • sphereEntry i j x ∂wernerSpherePrior n) =
        conditional (A S) (state (n+1) (η : ℂ)) i j :=
  response_at_visibility_from_critical hd A (criticalOutcomeLaw κ)
    (criticalOutcomeLaw_normalized_trace A κ hκ) κ hκ η hη0 hηcrit

end WernerThreshold
