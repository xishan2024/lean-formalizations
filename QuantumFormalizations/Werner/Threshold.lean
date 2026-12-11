module

public import QuantumFormalizations.Werner.BorelCritical
public import QuantumFormalizations.Werner.ProjectiveUpper
public import QuantumFormalizations.Werner.FiniteBorel

/-! Exact arbitrary-POVM steering threshold of arbitrary-dimensional Werner states.
Following Zhang and Chen (arXiv:2612.03902v1, Theorem 1). -/

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators ComplexOrder
namespace WernerThreshold

/-- A single probability law of density matrices with a Markov response for
each POVM on a nonempty standard Borel outcome space. The measurable outcome
event identities reproduce Alice's physical assemblage on Bob's system. -/
def HasCommonWernerLHS (d : ℕ) (η : ℝ) : Prop :=
  ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : Measure Ω) (τ : Ω → Local d),
    IsProbabilityMeasure μ ∧
    @Measurable Ω (Fin d → Fin d → ℂ) _ _ τ ∧
    (∀ x, (τ x).PosSemidef) ∧ (∀ x, (τ x).trace = 1) ∧
    ∀ (O : Type) [MeasurableSpace O] [StandardBorelSpace O] [Nonempty O]
      (M : BorelPOVM d O), ∃ κ : Kernel Ω O, IsMarkovKernel κ ∧
      ∀ S, MeasurableSet S → ∀ i j,
        (∫ x, (κ x S).toReal • τ x i j ∂μ) =
          conditional (M.effect S) (state d (η : ℂ)) i j

/-- In every local dimension d≥2, the exact single-copy steering threshold
for all POVMs, including standard Borel outcomes, is 1−1/d.
The two implications respectively use all rank-one projective bases and
one common unitarily invariant prior on pure states. -/
theorem werner_povm_steering_threshold {d : ℕ} (hd : 2≤d) (η : ℝ)
    (hη0 : 0≤η) (_hη1 : η≤1) :
    HasCommonWernerLHS d η ↔ η ≤ 1-1/(d:ℝ) := by
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, d=n+1 := ⟨d-1,by omega⟩
  constructor
  · rintro ⟨Ω,mΩ,μ,τ,hμ,hτm,hτ,htr,hM⟩
    letI : MeasurableSpace Ω := mΩ
    letI := hμ
    exact werner_projective_upper hd η μ τ hτm hτ htr (fun U => by
      let A := basisProjector U
      have hA a : (A a).PosSemidef := outer_posSemidef _
      have hsum := basisProjector_sum U
      obtain ⟨κ,hκ,he⟩ := hM (Fin (n+1)) (fromFiniteEffects A hA hsum)
      refine ⟨κ,hκ,fun a i j => ?_⟩
      simpa only [fromFiniteEffects_singleton] using he {a} (measurableSet_singleton a) i j)
  · intro hη
    refine ⟨WernerSphere (n+1), inferInstance, wernerSpherePrior n, sphereState,
      inferInstance, ?_, sphereState_posSemidef, sphereState_trace, ?_⟩
    · exact Measurable.of_eval (fun i => Measurable.of_eval (fun j =>
        (continuous_sphereEntry i j).measurable))
    · intro O _ _ _ M
      exact werner_borel_at_visibility hd M η hη0 hη

#print axioms WernerThreshold.werner_povm_steering_threshold
end WernerThreshold
