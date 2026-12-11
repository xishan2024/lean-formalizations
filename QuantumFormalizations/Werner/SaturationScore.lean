module

public import QuantumFormalizations.Werner.BasisModelScore
public import Mathlib.MeasureTheory.Integral.Prod

/-! Equality of the Haar score and the pointwise upper bound forces
saturation at every basis, by continuity and full support. -/

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Matrix Filter
open scoped BigOperators Matrix ComplexOrder MeasureTheory ENNReal
namespace WernerThreshold
open WernerProjective
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

theorem score_saturation_all_parameters {U Ω : Type*} [TopologicalSpace U] [FirstCountableTopology U]
    [MeasurableSpace U] [BorelSpace U] [MeasurableSpace Ω]
    (H : Measure U) [IsProbabilityMeasure H] [Measure.IsOpenPosMeasure H]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : U → Ω → ℝ) (c : ℝ)
    (hm : Measurable (Function.uncurry f)) (hb : ∀ u x, ‖f u x‖≤1)
    (hc : ∀ x, Continuous (fun u => f u x))
    (hlo : ∀ x, c≤∫ u, f u x ∂H) (hhi : ∀ u, (∫ x, f u x ∂μ)≤c) :
    ∀ u, (∫ x, f u x ∂μ)=c := by
  let g := fun u => ∫ x, f u x ∂μ
  have hi : Integrable (Function.uncurry f) (H.prod μ) :=
    ⟨hm.aestronglyMeasurable, HasFiniteIntegral.of_bounded (Eventually.of_forall fun z => hb z.1 z.2)⟩
  have hgi : Integrable g H := hi.integral_prod_left
  have hgc : Continuous g := continuous_of_dominated
    (fun u => (hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
    (fun u => Eventually.of_forall (hb u)) (integrable_const 1) (Eventually.of_forall hc)
  have hgl : c≤∫ u, g u ∂H := by
    have hlow : (∫ _ : Ω, c ∂μ)≤∫ x, ∫ u, f u x ∂H ∂μ :=
      integral_mono (integrable_const c) hi.swap.integral_prod_left hlo
    rw [← integral_integral_swap hi] at hlow
    simpa [g] using hlow
  intro u
  by_cases he : g u=c
  · exact he
  exfalso
  have hgap : ∫ u, c - g u ∂H = 0 := by
    rw [integral_sub (integrable_const c) hgi]
    have hu := integral_mono hgi (integrable_const c) hhi
    simpa using sub_eq_zero.mpr (le_antisymm (by simpa using hgl) hu)
  have hpos : 0 < ∫ u, c - g u ∂H :=
    integral_pos_of_integrable_nonneg_nonzero (continuous_const.sub hgc)
      ((integrable_const c).sub hgi) (fun w => sub_nonneg.mpr (hhi w))
      (x:=u) (sub_ne_zero.mpr (Ne.symm he))
  rw [hgap] at hpos
  exact (lt_irrefl _ hpos)

theorem critical_basis_model_all_scores {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (τ : Ω → Local (n+2)) (hτm : @Measurable Ω (Fin (n+2) → Fin (n+2) → ℂ) _ _ τ)
    (hτ : ∀ x, (τ x).PosSemidef) (htr : ∀ x, (τ x).trace=1)
    (hmodel : ∀ U : UnitaryMatrices (n+2), ∃ κ : Kernel Ω (Fin (n+2)), IsMarkovKernel κ ∧
      ∀ a i j, (∫ x, (κ x {a}).toReal • τ x i j ∂μ) =
        conditional (basisProjector U a) (state (n+2) (critical (n+2))) i j) :
    ∀ U, (∫ x, sharedBasisMinimum (τ x) U ∂μ) = 1/((n:ℝ)+2)^2 := by
  letI : FirstCountableTopology (Local (n+2)) :=
    (inferInstance : FirstCountableTopology (Fin (n+2) → Fin (n+2) → ℂ))
  letI : FirstCountableTopology (UnitaryMatrices (n+2)) :=
    TopologicalSpace.firstCountableTopology_induced (UnitaryMatrices (n+2)) (Fin (n+2) → Fin (n+2) → ℂ)
      (fun U => (U : Local (n+2)))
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
  have hnum : (((n+1:ℕ):ℝ)+1)=(n:ℝ)+2 := by push_cast; ring
  have hη : ((1-1/((n+2:ℕ):ℝ) : ℝ) : ℂ) = critical (n+2) := by simp [critical]
  have hcoef : (1-(1-1/((n+2:ℕ):ℝ)))/((n+2:ℕ):ℝ) = c := by
    unfold c
    simp [sub_sub_cancel, Nat.cast_add, div_eq_mul_inv, pow_two]
  refine score_saturation_all_parameters H μ f c hm hb
    (fun x => sharedBasisMinimum_continuous (τ x)) ?_ ?_
  · intro x
    have h := sharedBasisMinimum_average_ge (τ x) (hτ x) (htr x)
    rw [hnum] at h
    exact h
  · intro U
    obtain ⟨κ,hκ,hκe⟩ := hmodel U
    letI := hκ
    have h := projective_model_min_score (1-1/((n+2:ℕ):ℝ)) μ τ hτm hτ htr U κ (by simpa only [hη] using hκe)
    exact h.trans_eq hcoef

#print axioms WernerThreshold.critical_basis_model_all_scores
end WernerThreshold
