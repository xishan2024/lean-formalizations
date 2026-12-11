module

public import QuantumFormalizations.Werner.CompactLHS

/-! If there is a common prior for every finite subfamily of settings,
compactness gives a common prior for the entire family. -/

@[expose] public section

noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped MeasureTheory
namespace WernerLHS

variable {X Y : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [MeasurableSpace Y] [BorelSpace Y] [BorelSpace (X × Y)]
  [StandardBorelSpace Y] [Nonempty Y]

def compactPriors (X : Type*) [TopologicalSpace X] : Set (WeakDual ℝ (RayFn X)) :=
  probabilityFunctionals (1 : RayFn X) (rayPositive X) (J:=Empty) (fun e => e.elim) (fun e => e.elim)

theorem isCompact_compactPriors : IsCompact (compactPriors X) :=
  isCompact_probabilityFunctionals _ _ _ _

theorem rayIntegralDual_mem_compactPriors (μ : Measure X) [IsProbabilityMeasure μ] :
    rayIntegralDual μ ∈ compactPriors X := by
  have hb : ∀ f : RayFn X, ‖∫ x, f x ∂μ‖ ≤ 1*‖f‖ := by
    intro f
    simpa only [one_mul, mul_one, integral_const, probReal_univ, one_smul] using
      norm_integral_le_of_norm_le_const (μ:=μ) (Filter.Eventually.of_forall f.norm_coe_le_norm)
  refine ⟨?_,⟨⟨?_,?_⟩,?_⟩⟩
  · apply mem_closedBall_zero_iff.mpr
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro f
    exact hb f
  · change (∫ _ : X, (1:ℝ) ∂μ) = 1
    simp
  · apply mem_iInter.mpr
    intro f
    exact integral_nonneg_of_ae (Filter.Eventually.of_forall f.2)
  · exact mem_iInter.mpr (fun e : Empty => e.elim)

def compatiblePrior {I : Type*} (test : I → RayFn (X × Y)) (target : I → ℝ) :
    Set (WeakDual ℝ (RayFn X)) :=
  Prod.fst '' ((compactPriors X ×ˢ
    probabilityFunctionals (1 : RayFn (X × Y)) (rayPositive (X × Y)) test target) ∩
      ⋂ g : RayFn X, {z : WeakDual ℝ (RayFn X) × WeakDual ℝ (RayFn (X × Y)) |
        z.1 g = z.2 (firstRayTest (Y:=Y) g)})

theorem isClosed_compatiblePrior {I : Type*} (test : I → RayFn (X × Y)) (target : I → ℝ) :
    IsClosed (compatiblePrior test target) := by
  have hprod := (isCompact_compactPriors (X:=X)).prod
    (isCompact_probabilityFunctionals (1 : RayFn (X × Y)) (rayPositive (X × Y)) test target)
  have hc : IsClosed (⋂ g : RayFn X, {z : WeakDual ℝ (RayFn X) × WeakDual ℝ (RayFn (X × Y)) |
      z.1 g = z.2 (firstRayTest (Y:=Y) g)}) := by
    refine isClosed_iInter fun g => isClosed_eq ?_ ?_
    · exact (WeakDual.eval_continuous g).comp continuous_fst
    · exact (WeakDual.eval_continuous (firstRayTest (Y:=Y) g)).comp continuous_snd
  exact ((hprod.inter_right hc).image continuous_fst).isClosed

variable [HasOuterApproxClosed X]

theorem finite_to_common_prior {S I : Type*}
    (test : S → I → RayFn (X × Y)) (target : S → I → ℝ)
    (hfinite : ∀ cs : Finset S, ∃ μ : Measure X, IsProbabilityMeasure μ ∧
      ∀ s ∈ cs, ∃ κ : Kernel X Y, IsMarkovKernel κ ∧
        ∀ i, (∫ z, test s i z ∂(μ ⊗ₘ κ)) = target s i) :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧
      ∀ s, ∃ κ : Kernel X Y, IsMarkovKernel κ ∧
        ∀ i, (∫ z, test s i z ∂(μ ⊗ₘ κ))=target s i := by
  classical
  let C := fun s => compatiblePrior (test s) (target s)
  obtain ⟨l,hl,hall⟩ := (isCompact_compactPriors (X:=X)).inter_iInter_nonempty C
    (fun s => isClosed_compatiblePrior (test s) (target s)) (fun cs => by
      obtain ⟨μ,hμ,hcs⟩ := hfinite cs
      letI := hμ
      refine ⟨rayIntegralDual μ, rayIntegralDual_mem_compactPriors μ, ?_⟩
      rw [mem_iInter]
      intro s
      rw [mem_iInter]
      intro hs
      obtain ⟨κ,hκ,hmodel⟩ := hcs s hs
      letI := hκ
      let ν := μ ⊗ₘ κ
      refine ⟨(rayIntegralDual μ,rayIntegralDual ν), ⟨⟨rayIntegralDual_mem_compactPriors μ, ?_⟩, ?_⟩, rfl⟩
      · have hP := rayIntegralDual_mem_compactPriors ν
        exact ⟨hP.1,⟨hP.2.1,mem_iInter.mpr hmodel⟩⟩
      · apply mem_iInter.mpr
        intro g
        change (∫ x, g x ∂μ) = ∫ z, firstRayTest (Y:=Y) g z ∂ν
        rw [integral_firstRayTest, show ν.fst = μ from Measure.fst_compProd μ κ])
  obtain ⟨μ,hμ,hμe⟩ := probability_realizes_positive_functional
    (fun f hf => (mem_iInter.mp hl.2.1.2 ⟨f,hf⟩)) hl.2.1.1
  letI := hμ
  refine ⟨μ,hμ,fun s => ?_⟩
  obtain ⟨⟨l',r⟩,⟨⟨hL,hr⟩,hc⟩,he⟩ := mem_iInter.mp hall s
  change l' = l at he
  subst l'
  obtain ⟨ν,hν,hνe⟩ := probability_realizes_positive_functional
    (fun f hf => (mem_iInter.mp hr.2.1.2 ⟨f,hf⟩)) hr.2.1.1
  letI := hν
  have hfst : ν.fst=μ := by
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro g
    rw [← integral_firstRayTest, hνe, hμe]
    exact (mem_iInter.mp hc g).symm
  refine ⟨ν.condKernel,inferInstance,fun i => ?_⟩
  have hdis : μ ⊗ₘ ν.condKernel = ν := by simpa only [hfst] using ν.disintegrate ν.condKernel
  rw [hdis, hνe]
  exact mem_iInter.mp hr.2.2 i

theorem finite_to_common_prior_dependent {S : Type*} (Ys Is : S → Type*)
    [∀ s, TopologicalSpace (Ys s)] [∀ s, T2Space (Ys s)] [∀ s, CompactSpace (Ys s)]
    [∀ s, MeasurableSpace (Ys s)] [∀ s, BorelSpace (Ys s)]
    [∀ s, BorelSpace (X × Ys s)] [∀ s, StandardBorelSpace (Ys s)] [∀ s, Nonempty (Ys s)]
    (test : ∀ s : S, Is s → RayFn (X × Ys s)) (target : ∀ s : S, Is s → ℝ)
    (hfinite : ∀ cs : Finset S, ∃ μ : Measure X, IsProbabilityMeasure μ ∧
      ∀ s ∈ cs, ∃ κ : Kernel X (Ys s), IsMarkovKernel κ ∧
        ∀ i, (∫ z, test s i z ∂(μ ⊗ₘ κ)) = target s i) :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧
      ∀ s, ∃ κ : Kernel X (Ys s), IsMarkovKernel κ ∧
        ∀ i, (∫ z, test s i z ∂(μ ⊗ₘ κ))=target s i := by
  classical
  let C := fun s => compatiblePrior (test s) (target s)
  obtain ⟨l,hl,hall⟩ := (isCompact_compactPriors (X:=X)).inter_iInter_nonempty C
    (fun s => isClosed_compatiblePrior (test s) (target s)) (fun cs => by
      obtain ⟨μ,hμ,hcs⟩ := hfinite cs
      letI := hμ
      refine ⟨rayIntegralDual μ, rayIntegralDual_mem_compactPriors μ, ?_⟩
      rw [mem_iInter]
      intro s
      rw [mem_iInter]
      intro hs
      obtain ⟨κ,hκ,hmodel⟩ := hcs s hs
      letI := hκ
      let ν := μ ⊗ₘ κ
      refine ⟨(rayIntegralDual μ,rayIntegralDual ν), ⟨⟨rayIntegralDual_mem_compactPriors μ, ?_⟩, ?_⟩, rfl⟩
      · have hP := rayIntegralDual_mem_compactPriors ν
        exact ⟨hP.1,⟨hP.2.1,mem_iInter.mpr hmodel⟩⟩
      · apply mem_iInter.mpr
        intro g
        change (∫ x, g x ∂μ) = ∫ z, firstRayTest (Y:=Ys s) g z ∂ν
        rw [integral_firstRayTest, show ν.fst = μ from Measure.fst_compProd μ κ])
  obtain ⟨μ,hμ,hμe⟩ := probability_realizes_positive_functional
    (fun f hf => (mem_iInter.mp hl.2.1.2 ⟨f,hf⟩)) hl.2.1.1
  letI := hμ
  refine ⟨μ,hμ,fun s => ?_⟩
  obtain ⟨⟨l',r⟩,⟨⟨hL,hr⟩,hc⟩,he⟩ := mem_iInter.mp hall s
  change l' = l at he
  subst l'
  obtain ⟨ν,hν,hνe⟩ := probability_realizes_positive_functional
    (fun f hf => (mem_iInter.mp hr.2.1.2 ⟨f,hf⟩)) hr.2.1.1
  letI := hν
  have hfst : ν.fst=μ := by
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro g
    rw [← integral_firstRayTest, hνe, hμe]
    exact (mem_iInter.mp hc g).symm
  refine ⟨ν.condKernel,inferInstance,fun i => ?_⟩
  have hdis : μ ⊗ₘ ν.condKernel = ν := by simpa only [hfst] using ν.disintegrate ν.condKernel
  rw [hdis, hνe]
  exact mem_iInter.mp hr.2.2 i

#print axioms WernerLHS.finite_to_common_prior
#print axioms WernerLHS.finite_to_common_prior_dependent
end WernerLHS
