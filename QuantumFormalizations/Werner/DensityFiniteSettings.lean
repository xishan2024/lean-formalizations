module

public import Mathlib.MeasureTheory.Function.LocallyIntegrable

public import QuantumFormalizations.Werner.DensityCompact
public import QuantumFormalizations.Werner.FiniteResponse

/-! Compactness applied directly to matrix-valued finite-outcome assemblages. -/

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Matrix Set
open scoped BigOperators MeasureTheory
namespace WernerThreshold
open WernerLHS

variable {J : Type*} [Fintype J] [DecidableEq J]
  {L : Type*} [TopologicalSpace L] [DiscreteTopology L] [CompactSpace L]
  [MeasurableSpace L] [BorelSpace L] [BorelSpace (DensitySpace J × L)]

def matrixEntryTest (a : L) (i j : J) (part : Bool) : RayFn (DensitySpace J × L) :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun z => if part then (({a} : Set L).indicator (fun _ => z.1.val i j) z.2).re
      else (({a} : Set L).indicator (fun _ => z.1.val i j) z.2).im, by
      have hc : Continuous (fun z : DensitySpace J × L =>
            (({a} : Set L).indicator (fun _ => z.1.val i j) z.2)) := by
        have he : (fun z : DensitySpace J × L => (({a} : Set L).indicator (fun _ => z.1.val i j) z.2)) =
            fun z => (({a} : Set L).indicator (fun _ => (1:ℂ)) z.2) * z.1.val i j := by
          funext z
          by_cases h : z.2=a <;> simp [h]
        rw [he]
        exact ((continuous_of_discreteTopology (f:=({a} : Set L).indicator (fun _ => (1:ℂ)))).comp
          (continuous_snd : Continuous (Prod.snd : DensitySpace J × L → L))).mul
          ((densityEntry_continuous i j).comp continuous_fst)
      by_cases h : part <;> simp only [h,if_true,if_false]
      · exact Complex.continuous_re.comp hc
      · exact Complex.continuous_im.comp hc⟩

theorem matrixEntryTest_integral (μ : Measure (DensitySpace J)) [IsProbabilityMeasure μ]
    (κ : Kernel (DensitySpace J) L) [IsMarkovKernel κ]
    (a : L) (i j : J) (part : Bool) :
    (∫ z, matrixEntryTest a i j part z ∂(μ ⊗ₘ κ)) =
      if part then (∫ x, (κ x {a}).toReal • x.val i j ∂μ).re
      else (∫ x, (κ x {a}).toReal • x.val i j ∂μ).im := by
  let f (z : DensitySpace J × L) := (({a} : Set L).indicator (fun _ => z.1.val i j) z.2)
  have hf : Continuous f := by
    have he : f = fun z => (({a} : Set L).indicator (fun _ => (1:ℂ)) z.2) * z.1.val i j := by
      funext z
      by_cases h : z.2=a <;> simp [f,h]
    rw [he]
    exact ((continuous_of_discreteTopology (f:=({a} : Set L).indicator (fun _ => (1:ℂ)))).comp
          (continuous_snd : Continuous (Prod.snd : DensitySpace J × L → L))).mul
      ((densityEntry_continuous i j).comp continuous_fst)
  have hi : Integrable f (μ ⊗ₘ κ) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he : (∫ z, f z ∂(μ ⊗ₘ κ)) = ∫ x, (κ x {a}).toReal • x.val i j ∂μ := by
    rw [Measure.integral_compProd hi]
    apply integral_congr_ae
    filter_upwards [] with x
    change (∫ y, (({a} : Set L).indicator (fun _ => x.val i j) y) ∂κ x) = _
    rw [integral_indicator (measurableSet_singleton a), setIntegral_const]
    rfl
  cases part
  · change (∫ z, (f z).im ∂(μ ⊗ₘ κ)) = _
    have him : (∫ z, (f z).im ∂(μ ⊗ₘ κ)) = (∫ z, f z ∂(μ ⊗ₘ κ)).im := integral_im hi
    rw [him, he]
    simp
  · change (∫ z, (f z).re ∂(μ ⊗ₘ κ)) = _
    have hre : (∫ z, (f z).re ∂(μ ⊗ₘ κ)) = (∫ z, f z ∂(μ ⊗ₘ κ)).re := integral_re hi
    rw [hre, he]
    simp

variable {S : Type*} (Ys : S → Type*) [∀ s, TopologicalSpace (Ys s)]
  [∀ s, DiscreteTopology (Ys s)] [∀ s, CompactSpace (Ys s)]
  [∀ s, MeasurableSpace (Ys s)] [∀ s, BorelSpace (Ys s)]
  [∀ s, BorelSpace (DensitySpace J × Ys s)] [∀ s, StandardBorelSpace (Ys s)] [∀ s, Nonempty (Ys s)]
  [HasOuterApproxClosed (DensitySpace J)]

theorem finite_matrix_models_give_common (A : ∀ s, Ys s → Matrix J J ℂ)
    (hf : ∀ F : Finset S, ∃ μ : Measure (DensitySpace J), IsProbabilityMeasure μ ∧
      ∀ s ∈ F, ∃ κ : Kernel (DensitySpace J) (Ys s), IsMarkovKernel κ ∧
        ∀ a i j, (∫ x, (κ x {a}).toReal • x.val i j ∂μ) = A s a i j) :
    ∃ μ : Measure (DensitySpace J), IsProbabilityMeasure μ ∧
      ∀ s, ∃ κ : Kernel (DensitySpace J) (Ys s), IsMarkovKernel κ ∧
        ∀ a i j, (∫ x, (κ x {a}).toReal • x.val i j ∂μ) = A s a i j := by
  let Is := fun s => Ys s × J × J × Bool
  let test (s : S) (a : Is s) := matrixEntryTest a.1 a.2.1 a.2.2.1 a.2.2.2
  let targ (s : S) (a : Is s) :=
    if a.2.2.2 then (A s a.1 a.2.1 a.2.2.1).re else (A s a.1 a.2.1 a.2.2.1).im
  obtain ⟨μ,hμ,he⟩ := finite_to_common_prior_dependent Ys Is test targ (fun F => by
    obtain ⟨μ,hμ,hF⟩ := hf F
    letI := hμ
    refine ⟨μ,hμ,fun s hs => ?_⟩
    obtain ⟨κ,hκ,h⟩ := hF s hs
    letI := hκ
    refine ⟨κ,hκ,fun a => ?_⟩
    dsimp [test,targ]
    rw [matrixEntryTest_integral, h])
  letI := hμ
  refine ⟨μ,hμ,fun s => ?_⟩
  obtain ⟨κ,hκ,h⟩ := he s
  letI := hκ
  refine ⟨κ,hκ,fun a i j => ?_⟩
  apply Complex.ext
  · have hv := h (a,i,j,true)
    dsimp [test,targ] at hv
    rw [matrixEntryTest_integral] at hv
    exact hv
  · have hv := h (a,i,j,false)
    dsimp [test,targ] at hv
    rw [matrixEntryTest_integral] at hv
    exact hv

#print axioms WernerThreshold.finite_matrix_models_give_common
end WernerThreshold
