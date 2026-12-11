module

public import Mathlib.MeasureTheory.Function.LocallyIntegrable

public import QuantumFormalizations.Werner.PurificationMassMove
public import QuantumFormalizations.Werner.DeterministicSelector

/-! Purification of finite response kernels while preserving finitely
many vector moments and the prior. -/

@[expose] public section

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators MeasureTheory ENNReal
namespace WernerLHS

variable {X L I : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [HasOuterApproxClosed X]
    [Fintype L] [DecidableEq L] [Nonempty L] [TopologicalSpace L] [T2Space L]
    [DiscreteTopology L] [CompactSpace L] [MeasurableSpace L] [MeasurableSingletonClass L]
    [StandardBorelSpace L] [BorelSpace (X × L)] [HasOuterApproxClosed (X × L)]
    [MeasurableSpace.CountableOrCountablyGenerated X L] [Fintype I]

/-- A moment-zero perturbation at two outcomes contradicts extremality
unless the finite response is deterministic almost everywhere. -/
theorem finite_response_purification
    (μ : Measure X) [IsProbabilityMeasure μ]
    (hsplit : ∀ k : ℕ, ∀ S : Set X, MeasurableSet S → μ S≠0 →
      ∃ E : Fin k → Set X, (∀ a, MeasurableSet (E a)) ∧ (∀ a, μ (E a)≠0) ∧
        Pairwise (fun a b => Disjoint (E a) (E b)) ∧ (∀ a, E a⊆S))
    (g : I → RayFn X) (κ : Kernel X L) [IsMarkovKernel κ] :
    ∃ f : X → L, Measurable f ∧
      ∀ a i, (∫ x in f ⁻¹' {a}, g i x ∂μ) =
        ∫ x, (κ x {a}).toReal * g i x ∂μ := by
  classical
  let test (ai : L × I) := outcomeRayTest (g ai.2) ai.1
  let target (ai : L × I) := ∫ x, (κ x {ai.1}).toReal * g ai.2 x ∂μ
  obtain ⟨ν,⟨hν,hfst,hmom⟩,hext⟩ := has_extreme_joint_law μ test target
    ⟨μ ⊗ₘ κ,inferInstance,Measure.fst_compProd μ κ,fun ai => outcomeRayTest_integral μ κ _ _⟩
  letI := hν
  let κ₀ := ν.condKernel
  have hκ₀ : μ ⊗ₘ κ₀ = ν := by simpa only [hfst,κ₀] using ν.disintegrate ν.condKernel
  let p (x : X) (a : L) := (κ₀ x {a}).toReal
  have hpm (a : L) : Measurable (fun x => p x a) :=
    (κ₀.measurable_coe (measurableSet_singleton a)).ennreal_toReal
  have hp (x a) : 0≤p x a := ENNReal.toReal_nonneg
  have hps x : (∑ a,p x a)=1 := WernerThreshold.probability_kernel_sum_singletons κ₀ x
  have hMoment (a : L) (i : I) : (∫ x, p x a * g i x ∂μ) = target (a,i) := by
    rw [← outcomeRayTest_integral μ κ₀ (g i) a,hκ₀]
    exact hmom (a,i)
  have hgi i : Integrable (fun x => g i x) μ :=
    (g i).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hdet : ∀ᵐ x ∂μ, ∃ a, p x a=1 := by
    rcases deterministic_or_positive_slack μ p hpm hp hps with hd | ⟨a,b,hab,ε,hε,hpos⟩
    · exact hd
    · exfalso
      let S := {x | ε≤p x a ∧ ε≤p x b}
      have hS : MeasurableSet S :=
        (measurableSet_le measurable_const (hpm a)).inter
          (measurableSet_le measurable_const (hpm b))
      obtain ⟨E,hEm,hEp,hEd,hEs⟩ := hsplit (Fintype.card I+1) S hS hpos
      obtain ⟨δ,hδm,hδb,hδo,hδi,T,hTm,hTp,c,hc,hTc⟩ :=
        bounded_finite_moment_perturbation μ (fun i x => g i x) hgi S E hEm hEp hEd hEs ε hε
      let p₁ := massMove p δ a b
      let p₂ := massMove p (-δ) a b
      have hm₁ q : Measurable (fun x => p₁ x q) := massMove_measurable p δ hpm hδm a b q
      have hm₂ q : Measurable (fun x => p₂ x q) := massMove_measurable p (-δ) hpm hδm.neg a b q
      have hp₁ : ∀ x q, 0≤p₁ x q := massMove_nonnegative p hp δ a b hab ε hδb hδo
      have hp₂ : ∀ x q, 0≤p₂ x q := massMove_nonnegative p hp (-δ) a b hab ε
        (fun x => by simpa only [Pi.neg_apply,abs_neg] using hδb x)
        (fun x hx => by simpa using hδo x hx)
      have hs₁ x : (∑ q,p₁ x q)=1 := (massMove_sum p δ a b x).trans (hps x)
      have hs₂ x : (∑ q,p₂ x q)=1 := (massMove_sum p (-δ) a b x).trans (hps x)
      let κ₁ := kernelFromFiniteWeights p₁ hm₁
      let κ₂ := kernelFromFiniteWeights p₂ hm₂
      letI : IsMarkovKernel κ₁ := kernelFromFiniteWeights_markov p₁ hm₁ hp₁ hs₁
      letI : IsMarkovKernel κ₂ := kernelFromFiniteWeights_markov p₂ hm₂ hp₂ hs₂
      have r₁ x q : (κ₁ x {q}).toReal=p₁ x q := by
        rw [kernelFromFiniteWeights_singleton,ENNReal.toReal_ofReal (hp₁ x q)]
      have r₂ x q : (κ₂ x {q}).toReal=p₂ x q := by
        rw [kernelFromFiniteWeights_singleton,ENNReal.toReal_ofReal (hp₂ x q)]
      have hmod₁ : jointMomentLaw μ test target (μ ⊗ₘ κ₁) := by
        refine ⟨inferInstance,Measure.fst_compProd μ κ₁,fun ai => ?_⟩
        change (∫ z, outcomeRayTest (g ai.2) ai.1 z ∂(μ ⊗ₘ κ₁))=_
        rw [outcomeRayTest_integral]
        simp_rw [r₁]
        rw [massMove_preserves_moment μ p (fun x => g ai.2 x) δ (hgi _) hp hps hpm
          (hδi ai.2).1 (hδi ai.2).2 a b ai.1]
        exact hMoment ai.1 ai.2
      have hmod₂ : jointMomentLaw μ test target (μ ⊗ₘ κ₂) := by
        refine ⟨inferInstance,Measure.fst_compProd μ κ₂,fun ai => ?_⟩
        change (∫ z, outcomeRayTest (g ai.2) ai.1 z ∂(μ ⊗ₘ κ₂))=_
        rw [outcomeRayTest_integral]
        simp_rw [r₂]
        have hi : Integrable (fun x => (-δ) x*g ai.2 x) μ := by
          rw [show (fun x => (-δ) x * g ai.2 x) = -(fun x => δ x * g ai.2 x) by
            funext x
            change -(δ x) * g ai.2 x = -(δ x * g ai.2 x)
            exact neg_mul _ _]
          exact (hδi ai.2).1.neg
        have hz : (∫ x, (-δ) x*g ai.2 x ∂μ)=0 := by
          simp only [Pi.neg_apply,neg_mul,integral_neg,(hδi ai.2).2,neg_zero]
        rw [massMove_preserves_moment μ p (fun x => g ai.2 x) (-δ) (hgi _) hp hps hpm hi hz a b ai.1]
        exact hMoment ai.1 ai.2
      have hker : κ₁ + κ₂ = κ₀ + κ₀ := kernel_midpoint_from_probabilities κ₀ κ₁ κ₂ (fun x q => by
        rw [r₁,r₂]
        exact massMove_flip_average p δ a b x q)
      have hme := hext _ _ hmod₁ hmod₂ (fun u => by
        rw [← hκ₀]
        exact compProd_moments_midpoint μ κ₀ κ₁ κ₂ hker u)
      have hae := Kernel.ae_eq_of_compProd_eq hme
      have hzero : ∀ᵐ x ∂μ, δ x=0 := by
        filter_upwards [hae] with x hx
        have hval := congrArg (fun ν : Measure L => (ν {a}).toReal) hx
        change (κ₁ x {a}).toReal=(κ₂ x {a}).toReal at hval
        rw [r₁,r₂] at hval
        change massMove p δ a b x a=massMove p (-δ) a b x a at hval
        simp only [massMove,if_pos rfl,if_true,if_neg hab,sub_zero,Pi.neg_apply] at hval
        linarith
      have hzμ : μ {x | δ x≠0}=0 := (ae_iff.mp hzero)
      exact hTp (measure_mono_null (fun x hx => (hTc x hx).trans_ne hc) hzμ)
  obtain ⟨f,hfm,hfe⟩ := measurable_deterministic_selector μ p hpm hp hps hdet
  refine ⟨f,hfm,fun a i => ?_⟩
  rw [← integral_indicator (hfm (measurableSet_singleton a))]
  change (∫ x, (f ⁻¹' {a}).indicator (fun z => g i z) x ∂μ) = target (a,i)
  rw [← hMoment]
  apply integral_congr_ae
  filter_upwards [hfe] with x hx
  rw [← hx a]
  by_cases ha : f x=a <;> simp [ha]

#print axioms WernerLHS.finite_response_purification
end WernerLHS
