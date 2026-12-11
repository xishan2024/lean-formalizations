module

public import QuantumFormalizations.Werner.FiniteSettingsCompactness
public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Analysis.LocallyConvex.WeakDual

/-! The exact finite-POVM moment constraints admit an extreme joint law.
This serves as the compactness half of the deterministic partition proof. -/

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped MeasureTheory
namespace WernerLHS

variable {X Y I : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] [HasOuterApproxClosed X]
  [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [BorelSpace (X × Y)] [HasOuterApproxClosed (X × Y)]

def problemJointTests (f : I → RayFn (X × Y)) : (RayFn X ⊕ I) → RayFn (X × Y)
  | Sum.inl g => firstRayTest g
  | Sum.inr i => f i

def problemJointTarget (μ : Measure X) (t : I → ℝ) : (RayFn X ⊕ I) → ℝ
  | Sum.inl g => ∫ x, g x ∂μ
  | Sum.inr i => t i

def jointMomentLaw (μ : Measure X) (f : I → RayFn (X × Y)) (t : I → ℝ)
    (ν : Measure (X × Y)) : Prop :=
  IsProbabilityMeasure ν ∧ ν.fst=μ ∧ ∀ i, (∫ z, f i z ∂ν)=t i

theorem has_extreme_joint_law (μ : Measure X) [IsProbabilityMeasure μ] (f : I → RayFn (X × Y)) (t : I → ℝ)
    (h : ∃ ν, jointMomentLaw μ f t ν) :
    ∃ ν, jointMomentLaw μ f t ν ∧
      ∀ ν₁ ν₂, jointMomentLaw μ f t ν₁ → jointMomentLaw μ f t ν₂ →
        (∀ g : RayFn (X × Y), (∫ z, g z ∂ν) =
          (1/2)*(∫ z, g z ∂ν₁)+(1/2)*(∫ z, g z ∂ν₂)) → ν₁=ν₂ := by
  let C := probabilityFunctionals (1 : RayFn (X × Y)) (rayPositive (X × Y))
    (problemJointTests f) (problemJointTarget μ t)
  have hC : IsCompact C := isCompact_probabilityFunctionals _ _ _ _
  have hinto (ν : Measure (X × Y)) (hν : jointMomentLaw μ f t ν) :
      ∃ (p : IsProbabilityMeasure ν), letI := p; rayIntegralDual ν ∈ C := by
    obtain ⟨hν,hf,hM⟩ := hν
    letI := hν
    have hP := rayIntegralDual_mem_compactPriors ν
    refine ⟨hν,⟨hP.1,⟨hP.2.1, ?_⟩⟩⟩
    apply mem_iInter.mpr
    intro a
    cases a with
    | inl g =>
      change (∫ z, firstRayTest (Y:=Y) g z ∂ν) = ∫ x, g x ∂μ
      rw [integral_firstRayTest,hf]
    | inr i => exact hM i
  let ev : WeakDual ℝ (RayFn (X × Y)) → (RayFn (X × Y) → ℝ) := fun l g => l g
  have hev : Continuous ev := continuous_pi fun g => WeakDual.eval_continuous g
  have hne : (ev '' C).Nonempty := by
    obtain ⟨ν,hν⟩ := h
    obtain ⟨hprob,he⟩ := hinto ν hν
    exact ⟨_,_,he,rfl⟩
  obtain ⟨u,hu⟩ := (hC.image hev).extremePoints_nonempty hne
  obtain ⟨l,hlm,rfl⟩ := (mem_extremePoints.mp hu).1
  obtain ⟨ν,hν,hn⟩ := probability_realizes_positive_functional
    (fun g hg => (mem_iInter.mp hlm.2.1.2 ⟨g,hg⟩)) hlm.2.1.1
  letI := hν
  have hfst : ν.fst=μ := by
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro g
    rw [← integral_firstRayTest,hn]
    exact mem_iInter.mp hlm.2.2 (Sum.inl g)
  refine ⟨ν,⟨hν,hfst,fun i => (hn _).trans (mem_iInter.mp hlm.2.2 (Sum.inr i))⟩,
    fun ν₁ ν₂ h₁ h₂ hm => ?_⟩
  obtain ⟨p₁,e₁⟩ := hinto ν₁ h₁
  obtain ⟨p₂,e₂⟩ := hinto ν₂ h₂
  letI := p₁
  letI := p₂
  have hp : ev l = (1/2 : ℝ) • ev (rayIntegralDual ν₁) + (1/2 : ℝ) • ev (rayIntegralDual ν₂) := by
    funext g
    change l g = (1/2)*(∫ z, g z ∂ν₁)+(1/2)*(∫ z, g z ∂ν₂)
    rw [← hn]
    exact hm g
  have hL : ev (rayIntegralDual ν₁) ∈ ev '' C := ⟨_,e₁,rfl⟩
  have hR : ev (rayIntegralDual ν₂) ∈ ev '' C := ⟨_,e₂,rfl⟩
  have hg : ev l ∈ openSegment ℝ (ev (rayIntegralDual ν₁)) (ev (rayIntegralDual ν₂)) :=
    ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,hp.symm⟩
  obtain ⟨hL',hR'⟩ := (mem_extremePoints.mp hu).2 _ hL _ hR hg
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro g
  exact congrFun (hL'.trans hR'.symm) g

#print axioms WernerLHS.has_extreme_joint_law
end WernerLHS
