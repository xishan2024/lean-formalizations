module

public import QuantumFormalizations.Werner.PortCompatibility

public import QuantumFormalizations.Werner.TwinFinite
public import QuantumFormalizations.Werner.DensityPushforward

/-! The finite-setting obstruction rules out an arbitrary measurable
hidden-variable space, not only a canonical density space. -/

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Set Matrix
open scoped MeasureTheory ComplexOrder
namespace WernerThreshold

theorem density_mk_measurable {Ω J : Type*} [MeasurableSpace Ω] [Fintype J] [DecidableEq J]
    (A : Ω → Matrix J J ℂ) (hA : ∀ x, A x ∈ densitySet J)
    (hm : @Measurable Ω (J → J → ℂ) _ _ A) :
    Measurable (fun x => (⟨A x,hA x⟩ : DensitySpace J)) := by
  letI m : MeasurableSpace (Matrix J J ℂ) := (inferInstance : MeasurableSpace (J → J → ℂ))
  letI : BorelSpace (Matrix J J ℂ) := (inferInstance : BorelSpace (J → J → ℂ))
  have hb : borel (Matrix J J ℂ) = m := (BorelSpace.measurable_eq (α:=Matrix J J ℂ)).symm
  have hdom : borel (DensitySpace J) =
      MeasurableSpace.comap (Subtype.val : DensitySpace J → Matrix J J ℂ) m := by
    rw [← hb, ← borel_comap]
  change @Measurable Ω (DensitySpace J) _ (borel (DensitySpace J))
    (fun x => (⟨A x,hA x⟩ : DensitySpace J))
  rw [hdom]
  exact measurable_iff_comap_le.mpr
    (by
      rw [MeasurableSpace.comap_comp]
      change MeasurableSpace.comap A m ≤ _
      exact measurable_iff_comap_le.mp hm)

def HasArbitraryTwinModel {n : ℕ} (S : Set (TwinSetting (n+2))) : Prop :=
  ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : Measure Ω) (τ : Ω → Bipartite (n+2)),
    IsProbabilityMeasure μ ∧
    @Measurable Ω (Twin (n+2) → Twin (n+2) → ℂ) _ _ τ ∧
    (∀ x, (τ x).PosSemidef ∧ (τ x).trace=1) ∧
    ∀ s ∈ S, ∃ κ : Kernel Ω (Fin (twinArity s)), IsMarkovKernel κ ∧
      ∀ a i j, (∫ x, (κ x {a}).toReal • τ x i j ∂μ) = twinTestTarget s a i j

theorem arbitraryTwinModel_to_canonical {n : ℕ} {S : Set (TwinSetting (n+2))}
    (h : HasArbitraryTwinModel S) : CanonicalTwinModel S := by
  obtain ⟨Ω,mΩ,μ,τ,hμ,hm,hτ,hmodels⟩ := h
  letI : MeasurableSpace Ω := mΩ
  letI := hμ
  let D := fun x => (⟨τ x,hτ x⟩ : DensitySpace (Twin (n+2)))
  have hD : Measurable D := density_mk_measurable τ hτ hm
  refine ⟨μ.map D,isProbabilityMeasure_map hD.aemeasurable,fun s hs => ?_⟩
  letI : Nonempty (Fin (twinArity s)) := by cases s <;> exact ⟨0⟩
  obtain ⟨κ,hκ,hκe⟩ := hmodels s hs
  letI := hκ
  obtain ⟨k,hk,he⟩ := probability_pushforward_model μ D hD κ
  exact ⟨k,hk,fun a i j => (he a i j).trans (hκe a i j)⟩

theorem finite_basis_and_bell_no_model {n : ℕ} (hn : 1≤n) :
    ∃ F : Finset (TwinSetting (n+2)),
      ¬ HasArbitraryTwinModel (↑F : Set (TwinSetting (n+2))) := by
  obtain ⟨F,hF⟩ := two_copy_finitely_many_basis_tests hn
  exact ⟨F,fun h => hF (arbitraryTwinModel_to_canonical h)⟩

#print axioms WernerThreshold.finite_basis_and_bell_no_model
end WernerThreshold
