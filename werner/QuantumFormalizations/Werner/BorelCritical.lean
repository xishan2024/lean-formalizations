import QuantumFormalizations.Werner.BorelLHS
import QuantumFormalizations.Werner.SphereProbes
import QuantumFormalizations.Werner.CriticalMeasures

/-! The critical Werner LHS model for every standard Borel POVM. -/
noncomputable section
open MeasureTheory ProbabilityTheory Matrix Set
open scoped BigOperators Function MeasureTheory ENNReal ComplexOrder ComplexConjugate Matrix
namespace WernerThreshold
open WernerLHS

theorem criticalEffectMatrix_posSemidef {d : ℕ} (hd : 0 < d) {A : Local d}
    (hA : A.PosSemidef) : (criticalEffectMatrix A).PosSemidef := by
  rw [criticalEffectMatrix_of_map hd]
  have hA' := criticalEffectMap_posSemidef hd hA
  have hr : ((d : ℂ)⁻¹) = (((d : ℝ)⁻¹ : ℝ) : ℂ) := by rw [Complex.ofReal_inv, Complex.ofReal_natCast]
  rw [hr]
  constructor
  · change Matrix.conjTranspose ((((d : ℝ)⁻¹ : ℝ) : ℂ) • criticalEffectMap A) = _
    rw [conjTranspose_smul, hA'.1.eq]
    change conj (((d : ℝ)⁻¹ : ℝ) : ℂ) • criticalEffectMap A = _
    rw [Complex.conj_ofReal]
  · intro v
    rw [Matrix.smul_mulVec_assoc, dotProduct_smul, smul_eq_mul]
    exact mul_nonneg (RCLike.nonneg_iff.mpr (by simp)) (hA'.2 v)

private theorem event_pushed_criticalMeasure {d : ℕ} {O L : Type*} [MeasurableSpace O]
    [MeasurableSpace L] (hd : 0 < d) (M : BorelPOVM d O)
    (f : O → L) (hf : Measurable f) (v : Fin d → ℂ)
    (S : Set L) (hS : MeasurableSet S) :
    (((borelPOVM_criticalQuadraticMeasure hd M v).map f) S).toReal =
      (sesqMatrix (criticalEffectMatrix (M.effect (f ⁻¹' S))) v v).re := by
  rw [Measure.map_apply hf hS, borelPOVM_criticalQuadraticMeasure_exact _ _ _ _ (hf hS)]
  rfl

theorem werner_borel_critical {n : ℕ} {O : Type*} [MeasurableSpace O]
    [StandardBorelSpace O] [Nonempty O]
    (M : BorelPOVM (n+1) O) :
    ∃ κ : Kernel (WernerSphere (n+1)) O, IsMarkovKernel κ ∧
      ∀ S, MeasurableSet S → ∀ i j,
        (∫ x, (κ x S).toReal • sphereEntry i j x ∂wernerSpherePrior n) =
          criticalEffectEntry (M.effect S) i j := by
  classical
  let hd : 0 < n+1 := Nat.succ_pos n
  let μ := wernerSpherePrior n
  let w := fun v : Fin (n+1) → ℂ => sphereQuadraticProbe v
  let σ := fun v : Fin (n+1) → ℂ => borelPOVM_criticalQuadraticMeasure hd M v
  have hparts (m : ℕ) (f : O → Fin (m+1)) (hf : Measurable f) :
      ∃ η : Measure (WernerSphere (n+1) × Fin (m+1)),
        IsProbabilityMeasure η ∧ η.fst=μ ∧
        ∀ v, weightedOutcome η (w v) = (σ v).map f := by
    let A := fun a => M.effect (f ⁻¹' {a})
    have hA (a) : (A a).PosSemidef := M.positive _ (hf (measurableSet_singleton a))
    have hsum : (∑ a, A a)=1 := by
      apply borelPOVM_finite_partition_sum M (fun a => f ⁻¹' {a})
      · intro a
        exact hf (measurableSet_singleton a)
      · intro a b hne
        apply Disjoint.preimage
        exact disjoint_singleton.2 hne
      · ext x
        simp
    obtain ⟨κ,hκ,hκentry⟩ := finitePOVM_critical_response A hA hsum
    letI := hκ
    refine ⟨μ ⊗ₘ κ, inferInstance, Measure.fst_compProd μ κ, fun v => ?_⟩
    apply Measure.ext_of_singleton
    intro a
    have he : sphereEventMoment κ {a} = criticalEffectMatrix (A a) := by
      ext i j
      exact hκentry a i j
    have hh := sphereEventMoment_quadratic κ {a} (measurableSet_singleton a) v
    rw [he] at hh
    have hv := congrArg Complex.re hh
    simp only [Complex.ofReal_re] at hv
    have ht := event_pushed_criticalMeasure hd M f hf v {a} (measurableSet_singleton a)
    letI := weightedOutcome_finite (μ ⊗ₘ κ) (w v)
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    exact hv.symm.trans ht.symm
  obtain ⟨κ,hκ,he⟩ :=
    borel_response_from_all_partitions μ w (fun v => sphereQuadraticProbe_nonneg v) σ hparts
  letI := hκ
  refine ⟨κ,hκ,fun S hS i j => ?_⟩
  have hq := sphereEventMoment_eq_of_probes κ S hS _ (criticalEffectMatrix_posSemidef hd (M.positive S hS))
    (fun v => by rw [show sphereQuadraticProbe v = w v from rfl, he v]; exact
      borelPOVM_criticalQuadraticMeasure_exact hd M v S hS)
  exact congrArg (fun B : Local (n+1) => B i j) hq

theorem werner_borel_at_visibility {n : ℕ} (hd : 2 ≤ n+1) {O : Type*}
    [MeasurableSpace O] [StandardBorelSpace O] [Nonempty O]
    (M : BorelPOVM (n+1) O) (η : ℝ) (hη0 : 0 ≤ η) (hη : η ≤ 1-1/((n+1 : ℕ) : ℝ)) :
    ∃ κ : Kernel (WernerSphere (n+1)) O, IsMarkovKernel κ ∧
      ∀ S, MeasurableSet S → ∀ i j,
        (∫ x, (κ x S).toReal • sphereEntry i j x ∂wernerSpherePrior n) =
          conditional (M.effect S) (state (n+1) (η : ℂ)) i j := by
  obtain ⟨κ,hκ,hκe⟩ := werner_borel_critical M
  letI := hκ
  exact response_borel_visibility hd M.effect κ hκe η hη0 hη

#print axioms WernerThreshold.werner_borel_at_visibility
end WernerThreshold
