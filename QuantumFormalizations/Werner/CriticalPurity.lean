module

public import QuantumFormalizations.Werner.BasisModelScore
public import Mathlib.MeasureTheory.Integral.Prod

/-! At critical Werner visibility a model of all local basis measurements
must have a pure hidden state almost everywhere. -/

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Matrix Filter
open scoped BigOperators Matrix ComplexOrder MeasureTheory ENNReal
namespace WernerThreshold
open WernerProjective
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000

theorem one_positive_eigenvalue_gives_outer {d : ℕ} (A : Local d)
    (hA : A.PosSemidef) (htr : A.trace=1)
    (huniq : ∀ i j, 0<hA.1.eigenvalues i → 0<hA.1.eigenvalues j → i=j) :
    ∃ v : Fin d → ℂ, (∑ i, Complex.normSq (v i))=1 ∧ A=outer v := by
  have hsum := trace_one_sum_eigenvalues A hA htr
  have hex : ∃ i, 0<hA.1.eigenvalues i := by
    by_contra! h
    have he i : hA.1.eigenvalues i = 0 := le_antisymm (h i) (hA.eigenvalues_nonneg i)
    simp_rw [he, Finset.sum_const_zero] at hsum
    norm_num at hsum
  obtain ⟨j,hj⟩ := hex
  have ho (i : Fin d) (hi : i≠j) : hA.1.eigenvalues i = 0 :=
    le_antisymm (le_of_not_gt (fun hp => hi (huniq i j hp hj))) (hA.eigenvalues_nonneg i)
  have he : hA.1.eigenvalues j = 1 := by
    rw [Finset.sum_eq_single j (fun i _ hi => ho i hi) (by simp)] at hsum
    exact hsum
  refine ⟨spectralVector hA j, spectralVector_sum_normSq A hA j, ?_⟩
  ext a b
  rw [spectralVector_entries hA, Finset.sum_eq_single j]
  · simp [outer, he]
  · intro i _ hi
    simp [ho i hi]
  · simp

theorem critical_basis_model_ae_outer {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (τ : Ω → Local (n+2)) (hτm : @Measurable Ω (Fin (n+2) → Fin (n+2) → ℂ) _ _ τ)
    (hτ : ∀ x, (τ x).PosSemidef) (htr : ∀ x, (τ x).trace=1)
    (hmodel : ∀ U : UnitaryMatrices (n+2), ∃ κ : Kernel Ω (Fin (n+2)), IsMarkovKernel κ ∧
      ∀ a i j, (∫ x, (κ x {a}).toReal • τ x i j ∂μ) =
        conditional (basisProjector U a) (state (n+2) (critical (n+2))) i j) :
    ∀ᵐ x ∂μ, ∃ v : Fin (n+2) → ℂ, (∑ i, Complex.normSq (v i))=1 ∧ τ x=outer v := by
  let H := unitaryHaar (n+2)
  let c : ℝ := 1/((n:ℝ)+2)^2
  let f := fun U x => sharedBasisMinimum (τ x) U
  have hm : Measurable (Function.uncurry f) := by
    let qf : UnitaryMatrices (n+2) × Ω → Fin (n+2) → ℝ :=
      fun z i => basisDiagonal z.1 (τ z.2) i
    have hqf : Measurable qf := Measurable.of_eval (fun i => by
      let g : UnitaryMatrices (n+2) × Ω → UnitaryMatrices (n+2) ×
          (Fin (n+2) → Fin (n+2) → ℂ) := fun p => (p.1,τ p.2)
      have hg : Measurable g := measurable_fst.prodMk (hτm.comp measurable_snd)
      have hc : Continuous (fun p : UnitaryMatrices (n+2) ×
        (Fin (n+2) → Fin (n+2) → ℂ) => basisDiagonal p.1 p.2 i) := basisDiagonal_continuous i
      exact hc.measurable.comp hg)
    exact (leastRawExp_continuous (n+1)).measurable.comp hqf
  have hb (U : UnitaryMatrices (n+2)) (x : Ω) : ‖f U x‖≤1 := by
    have h0 : 0≤f U x := by
      dsimp [f, sharedBasisMinimum, leastRawExp]
      apply Finset.le_inf' _ _
      intro i _
      exact (basisDiagonal_bounds U (τ x) (hτ x) (htr x) i).1
    have h1 : f U x≤1 :=
      (Finset.inf'_le _ (Finset.mem_univ (0 : Fin (n+2)))).trans
        (basisDiagonal_bounds U (τ x) (hτ x) (htr x) 0).2
    simpa only [Real.norm_eq_abs, abs_of_nonneg h0] using h1
  have hi : Integrable (Function.uncurry f) (H.prod μ) :=
    ⟨hm.aestronglyMeasurable, HasFiniteIntegral.of_bounded (Eventually.of_forall fun z => hb z.1 z.2)⟩
  have hη : ((1-1/((n+2:ℕ):ℝ) : ℝ) : ℂ) = critical (n+2) := by simp [critical]
  have hcoef : (1-(1-1/((n+2:ℕ):ℝ)))/((n+2:ℕ):ℝ) = c := by
    unfold c
    simp [sub_sub_cancel, Nat.cast_add, div_eq_mul_inv, pow_two]
  have hupper (U : UnitaryMatrices (n+2)) : (∫ x, f U x ∂μ)≤c := by
    obtain ⟨κ,hκ,hκe⟩ := hmodel U
    letI := hκ
    have h := projective_model_min_score (1-1/((n+2:ℕ):ℝ)) μ τ hτm hτ htr U κ (by simpa only [hη] using hκe)
    exact h.trans_eq hcoef
  have hnum : (((n+1:ℕ):ℝ)+1)=(n:ℝ)+2 := by push_cast; ring
  have hlower (x : Ω) : c≤∫ U, f U x ∂H := by
    have h := sharedBasisMinimum_average_ge (τ x) (hτ x) (htr x)
    rw [hnum] at h
    exact h
  let g := fun x => ∫ U, f U x ∂H
  have hg : Integrable g μ := hi.swap.integral_prod_left
  have hinner : Integrable (fun U => ∫ x, f U x ∂μ) H := hi.integral_prod_left
  have hue : (∫ x, g x ∂μ) ≤ c := by
    have h0 : (∫ U, ∫ x, f U x ∂μ ∂H)≤∫ _U, c ∂H :=
      integral_mono hinner (integrable_const c) hupper
    rw [integral_integral_swap hi] at h0
    simpa [g] using h0
  have hz : ∫ x, g x - c ∂μ = 0 := by
    rw [integral_sub hg (integrable_const c)]
    have hl := integral_mono (integrable_const c) hg hlower
    simpa using (show (∫ x, g x ∂μ) - ∫ _x : Ω, c ∂μ = 0 from sub_eq_zero.mpr
      (le_antisymm (by simpa using hue) hl))
  have ha := (integral_eq_zero_iff_of_nonneg (fun x => sub_nonneg.mpr (hlower x))
    (hg.sub (integrable_const c))).1 hz
  filter_upwards [ha] with x hx
  apply one_positive_eigenvalue_gives_outer (τ x) (hτ x) (htr x)
  intro i j hi hj
  by_cases he : i=j
  · exact he
  exfalso
  have hstrict := sharedBasisMinimum_average_strict (τ x) (hτ x) (htr x) i j he hi hj
  change g x - c = 0 at hx
  have hxc : g x = c := sub_eq_zero.mp hx
  exact (not_lt_of_ge hxc.le) hstrict

#print axioms WernerThreshold.critical_basis_model_ae_outer
end WernerThreshold
