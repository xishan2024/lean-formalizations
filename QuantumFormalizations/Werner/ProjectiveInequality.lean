module

public import QuantumFormalizations.Werner.ProjectiveOrbit
public import QuantumFormalizations.Werner.ProjectiveSimplex
public import Mathlib.MeasureTheory.Integral.Prod

/-! Upper steering bound over real responses for every Haar basis.
The spectral decomposition premise is pointwise in the hidden variable, so
the proof does not assume that a hidden-state eigenbasis is jointly measurable. -/

@[expose] public section

noncomputable section
open MeasureTheory Matrix Filter
open scoped BigOperators Matrix
namespace WernerProjective
set_option maxHeartbeats 1500000

def pureBasisDiagonal (n : ℕ) (U : UnitaryMatrices (n+1))
    (v : Fin (n+1) → ℂ) (i : Fin (n+1)) : ℝ :=
  Complex.normSq (((↑U⁻¹ : Matrix (Fin (n+1)) (Fin (n+1)) ℂ).mulVec v) i)

theorem overlap_le_pure_diagonal {n : ℕ} (U : UnitaryMatrices (n+1))
    (v : Fin (n+1) → ℂ) (hv : (∑ i, Complex.normSq (v i)) = 1) (i : Fin (n+1)) :
    basisOverlapMin n U v ≤ pureBasisDiagonal n U v i := by
  have he : (∑ j, pureBasisDiagonal n U v j) = 1 :=
    (unitary_preserves_normSq_sum U⁻¹ v).trans hv
  change leastRawExp n (pureBasisDiagonal n U v) /
      (∑ j, pureBasisDiagonal n U v j) ≤ pureBasisDiagonal n U v i
  rw [he, div_one]
  exact Finset.inf'_le _ (Finset.mem_univ i)

theorem leastRawExp_continuous (n : ℕ) : Continuous (leastRawExp n) :=
  Continuous.finset_inf'_apply _ (fun i _ => continuous_apply i)

private theorem integrable_bounded_real {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (f : Ω → ℝ)
    (hm : Measurable f) (hb : ∀ x, ‖f x‖≤1) : Integrable f μ :=
  ⟨hm.aestronglyMeasurable, HasFiniteIntegral.of_bounded (Eventually.of_forall hb)⟩

theorem basisOverlapMin_integrable {n : ℕ} (v : Fin (n+1) → ℂ) :
    Integrable (fun U => basisOverlapMin n U v) (unitaryHaar (n+1)) := by
  apply integrable_bounded_real
  · have hpair : Measurable (fun U : UnitaryMatrices (n+1) => (U,v)) :=
      measurable_id.prodMk measurable_const
    have hmain : Measurable ((Function.uncurry (basisOverlapMin n)) ∘
        (fun U : UnitaryMatrices (n+1) => (U,v))) :=
      (basisOverlapMin_measurable n).comp hpair
    exact hmain
  · intro U
    obtain ⟨hl,hu⟩ := overlapMin_bounds n ((↑U⁻¹ : Matrix (Fin (n+1)) (Fin (n+1)) ℂ).mulVec v)
    simpa only [basisOverlapMin, Real.norm_eq_abs, abs_of_nonneg hl] using hu

/-- The projective inequality given a measurable hidden diagonal for each
basis and hidden state, a pointwise spectral mixture, and the model's
per-basis predictions. No joint measurability of the responses in U is used. -/
theorem sameBasis_matching_lower_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ)
    (q : UnitaryMatrices (n+1) → Ω → Fin (n+1) → ℝ)
    (hq : Measurable (Function.uncurry q))
    (hqb : ∀ U x i, 0 ≤ q U x i ∧ q U x i ≤ 1)
    (hspec : ∀ x, ∃ (w : Fin (n+1) → ℝ) (v : Fin (n+1) → Fin (n+1) → ℂ),
      (∀ j, 0≤w j) ∧ (∑ j, w j)=1 ∧ (∀ j, (∑ i, Complex.normSq (v j i))=1) ∧
      ∀ U i, q U x i = ∑ j, w j * pureBasisDiagonal n U (v j) i)
    (observed : ℝ)
    (hresp : ∀ U, ∃ p : Ω → Fin (n+1) → ℝ,
      (∀ x i, 0≤p x i) ∧ (∀ x, (∑ i, p x i)=1) ∧
      Integrable (fun x => ∑ i, p x i*q U x i) μ ∧
      (∫ x, ∑ i, p x i*q U x i ∂μ)=observed) :
    1/(((n:ℝ)+1)^2)≤observed := by
  let H := unitaryHaar (n+1)
  let m := fun U x => leastRawExp n (q U x)
  have hmU : Measurable (Function.uncurry m) :=
    (leastRawExp_continuous n).measurable.comp hq
  have hb (U : UnitaryMatrices (n+1)) (x : Ω) : ‖m U x‖≤1 := by
    have h0 : 0 ≤ m U x := Finset.le_inf' _ _ (fun i _ => (hqb U x i).1)
    have hu : m U x ≤ 1 := (Finset.inf'_le _ (Finset.mem_univ (0:Fin (n+1)))).trans
      (hqb U x 0).2
    simpa [Real.norm_eq_abs, abs_of_nonneg h0] using hu
  have hi := integrable_bounded_real (H.prod μ) (Function.uncurry m) hmU
    (fun z => hb z.1 z.2)
  refine average_matching_lower_bound H μ m _ _ hi ?_ ?_
  · apply Eventually.of_forall
    intro x
    obtain ⟨w,v,hw,hws,hv,he⟩ := hspec x
    have hvnz (j : Fin (n+1)) : v j ≠ 0 := by
      intro h
      have hh := hv j
      simp [h] at hh
    have h_low (U : UnitaryMatrices (n+1)) :
        (∑ j, w j * basisOverlapMin n U (v j)) ≤ m U x := by
      apply Finset.le_inf' _ _
      intro i _
      rw [he]
      exact mixture_lower_bound w (fun j => pureBasisDiagonal n U (v j))
        (fun j => basisOverlapMin n U (v j)) hw
        (fun j i => overlap_le_pure_diagonal U (v j) (hv j) i) i
    have hj (j : Fin (n+1)) :
        Integrable (fun U => w j*basisOverlapMin n U (v j)) H := by
      exact (basisOverlapMin_integrable (v j)).const_mul (w j)
    have hm : Integrable (fun U => m U x) H :=
      integrable_bounded_real H _ (hmU.comp (measurable_id.prodMk measurable_const)) (fun U => hb U x)
    calc
      _ = ∫ U, ∑ j, w j*basisOverlapMin n U (v j) ∂H := by
        rw [integral_finset_sum _ (fun j _ => hj j)]
        simp_rw [integral_const_mul]
        change _ = ∑ j, w j*(∫ U, basisOverlapMin n U (v j) ∂unitaryHaar (n+1))
        simp_rw [fun j => haar_basis_expected_min (v j) (hvnz j)]
        rw [← Finset.sum_mul, hws, one_mul]
      _ ≤ _ := integral_mono_ae (integrable_finset_sum _ (fun j _ => hj j)) hm
        (Eventually.of_forall h_low)
  · apply Eventually.of_forall
    intro U
    obtain ⟨p,hp,hps,hpi,hv⟩ := hresp U
    have hm : Integrable (m U) μ :=
      integrable_bounded_real _ _ (hmU.comp (measurable_const.prodMk measurable_id)) (hb U)
    rw [← hv]
    exact integral_mono_ae hm hpi (Eventually.of_forall fun x =>
      postprocessing_min_bound (p x) (q U x) (m U x) (hp x) (hps x)
        (fun i => Finset.inf'_le _ (Finset.mem_univ i)))

#print axioms WernerProjective.sameBasis_matching_lower_bound
end WernerProjective
