module

public import QuantumFormalizations.Werner.FiniteSettingsCompactness

/-! Closedness of common-prior assemblages in the continuous-moment
topology. This is the robustness step after a finite family is selected. -/

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped MeasureTheory
namespace WernerLHS

variable {X S : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] [HasOuterApproxClosed X]
  (Y : S → Type*) [∀ s, TopologicalSpace (Y s)] [∀ s, T2Space (Y s)] [∀ s, CompactSpace (Y s)]
  [∀ s, MeasurableSpace (Y s)] [∀ s, BorelSpace (Y s)] [∀ s, BorelSpace (X × Y s)]
  [∀ s, StandardBorelSpace (Y s)] [∀ s, Nonempty (Y s)]

abbrev PriorJointFunctionals (X : Type*) [TopologicalSpace X]
    {S : Type*} (Y : S → Type*) [∀ s, TopologicalSpace (Y s)] :=
  WeakDual ℝ (RayFn X) × ((s : S) → WeakDual ℝ (RayFn (X × Y s)))

def sharedJointFunctionals : Set (PriorJointFunctionals X Y) :=
  (compactPriors X ×ˢ Set.univ.pi (fun s => compactPriors (X × Y s))) ∩
    ⋂ s : S, ⋂ g : RayFn X, {z | z.1 g = z.2 s (firstRayTest (Y:=Y s) g)}

theorem isCompact_sharedJointFunctionals :
    IsCompact (sharedJointFunctionals (X:=X) Y) := by
  apply ((isCompact_compactPriors (X:=X)).prod
    (isCompact_univ_pi fun s => isCompact_compactPriors (X:=X × Y s))).inter_right
  apply isClosed_iInter
  intro s
  apply isClosed_iInter
  intro g
  exact isClosed_eq ((WeakDual.eval_continuous g).comp continuous_fst)
    ((WeakDual.eval_continuous (firstRayTest (Y:=Y s) g)).comp
      ((continuous_apply s).comp continuous_snd))

def AssemblageMomentHasModel (I : S → Type*) (test : ∀ s, I s → RayFn (X × Y s))
    (v : ∀ s, I s → ℝ) : Prop :=
  ∃ μ : Measure X, IsProbabilityMeasure μ ∧
    ∀ s, ∃ κ : Kernel X (Y s), IsMarkovKernel κ ∧
      ∀ i, (∫ z, test s i z ∂(μ ⊗ₘ κ))=v s i

theorem commonAssemblageMoments_isClosed (I : S → Type*)
    (test : ∀ s, I s → RayFn (X × Y s)) :
    IsClosed {v | AssemblageMomentHasModel Y I test v} := by
  classical
  let ev : PriorJointFunctionals X Y → (∀ s, I s → ℝ) :=
    fun z s i => z.2 s (test s i)
  have hev : Continuous ev := continuous_pi fun s => continuous_pi fun i =>
    (WeakDual.eval_continuous (test s i)).comp ((continuous_apply s).comp continuous_snd)
  suffices h : {v | AssemblageMomentHasModel Y I test v} =
      ev '' sharedJointFunctionals (X:=X) Y from
    h ▸ ((isCompact_sharedJointFunctionals Y).image hev).isClosed
  ext v
  constructor
  · rintro ⟨μ,hμ,hM⟩
    letI := hμ
    choose κ hk he using hM
    letI (s : S) := hk s
    let l := rayIntegralDual μ
    let r := fun s => rayIntegralDual (μ ⊗ₘ κ s)
    refine ⟨(l,r),⟨⟨rayIntegralDual_mem_compactPriors μ, ?_⟩, ?_⟩,?_⟩
    · exact mem_pi.mpr fun s _ => rayIntegralDual_mem_compactPriors (μ ⊗ₘ κ s)
    · apply mem_iInter.mpr
      intro s
      apply mem_iInter.mpr
      intro g
      change (∫ x, g x ∂μ) = ∫ z, firstRayTest (Y:=Y s) g z ∂(μ ⊗ₘ κ s)
      rw [integral_firstRayTest,Measure.fst_compProd]
    · funext s i
      exact he s i
  · rintro ⟨⟨l,r⟩,⟨⟨hl,hr⟩,hshared⟩,he⟩
    obtain ⟨μ,hμ,hμe⟩ := probability_realizes_positive_functional
      (fun f hf => (mem_iInter.mp hl.2.1.2 ⟨f,hf⟩)) hl.2.1.1
    letI := hμ
    refine ⟨μ,hμ,fun s => ?_⟩
    have hs := mem_pi.mp hr s (mem_univ s)
    obtain ⟨ν,hν,hνe⟩ := probability_realizes_positive_functional
      (fun f hf => (mem_iInter.mp hs.2.1.2 ⟨f,hf⟩)) hs.2.1.1
    letI := hν
    have hfst : ν.fst=μ := by
      apply ext_of_forall_integral_eq_of_IsFiniteMeasure
      intro g
      rw [← integral_firstRayTest,hνe,hμe]
      exact (mem_iInter.mp (mem_iInter.mp hshared s) g).symm
    have hd : μ ⊗ₘ ν.condKernel=ν := by simpa only [hfst] using ν.disintegrate ν.condKernel
    refine ⟨ν.condKernel,inferInstance,fun i => ?_⟩
    rw [hd,hνe]
    exact congrFun (congrFun he s) i

/-- Nonexistence of a model at a value persists on a neighborhood along
every continuous path of assemblage moments. -/
theorem robust_no_assemblage_model (I : S → Type*) (test : ∀ s, I s → RayFn (X × Y s))
    (obs : ℝ → (∀ s, I s → ℝ)) (hobs : Continuous obs)
    (η : ℝ) (hn : ¬ AssemblageMomentHasModel Y I test (obs η)) :
    ∃ ε>0, ∀ t : ℝ, |t-η|<ε → ¬ AssemblageMomentHasModel Y I test (obs t) := by
  have ho : IsOpen {t | ¬ AssemblageMomentHasModel Y I test (obs t)} :=
    (commonAssemblageMoments_isClosed Y I test).isOpen_compl.preimage hobs
  obtain ⟨ε,hε,hsub⟩ := Metric.isOpen_iff.mp ho η hn
  exact ⟨ε,hε,fun t ht => hsub (by rwa [Metric.mem_ball, Real.dist_eq])⟩

#print axioms WernerLHS.robust_no_assemblage_model
end WernerLHS
