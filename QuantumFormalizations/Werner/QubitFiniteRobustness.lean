module

public import QuantumFormalizations.Werner.PortCompatibility

public import QuantumFormalizations.Werner.TwoCopyTheorem
public import QuantumFormalizations.Werner.TwinFiniteRobustness

@[expose] public section


noncomputable section
open Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators Matrix ComplexOrder MeasureTheory
namespace WernerThreshold
open WernerLHS WernerProjective

inductive QubitTwinSetting where
  | first (U : UnitaryMatrices 2)
  | second (U : UnitaryMatrices 2)
  | product (u v : Fin 3 → ℝ) (hu : dotProduct u u = 1) (hv : dotProduct v v = 1)
  | bell (F G : BlochFrame)

abbrev QubitTwinOutcome : QubitTwinSetting → Type
  | .first _ | .second _ => Fin 2
  | .product .. => Fin 2 × Fin 2
  | .bell .. => Fin 4

instance (s : QubitTwinSetting) : Nonempty (QubitTwinOutcome s) := by
  cases s <;> exact inferInstance

instance (s : QubitTwinSetting) : Fintype (QubitTwinOutcome s) := by
  cases s <;> exact inferInstance

instance (s : QubitTwinSetting) : DecidableEq (QubitTwinOutcome s) := by
  cases s <;> exact inferInstance

instance (s : QubitTwinSetting) : MeasurableSpace (QubitTwinOutcome s) := by
  cases s <;> exact inferInstance

instance (s : QubitTwinSetting) : DiscreteMeasurableSpace (QubitTwinOutcome s) := by
  cases s <;> exact inferInstance

instance (s : QubitTwinSetting) : TopologicalSpace (QubitTwinOutcome s) := by
  cases s <;> exact inferInstance

instance (s : QubitTwinSetting) : DiscreteTopology (QubitTwinOutcome s) := by
  cases s <;> exact inferInstance

instance (s : QubitTwinSetting) : BorelSpace (QubitTwinOutcome s) := by
  cases s <;> exact inferInstance

def qubitTwinEffect : (s : QubitTwinSetting) → QubitTwinOutcome s → Bipartite 2
  | .first U, a => localTensor (basisProjector U a) 1
  | .second U, a => localTensor 1 (basisProjector U a)
  | .product u v _ _, a => localTensor (spinEffect u a.1) (spinEffect v a.2)
  | .bell F G, a => rotatedBellEffect F G a

theorem qubitTwinEffect_pvm (s : QubitTwinSetting) : IsPhysicalPVM (qubitTwinEffect s) := by
  cases s with
  | first U => exact localTensor_one_pvm _ (basisProjector_pvm U)
  | second U => exact one_localTensor_pvm _ (basisProjector_pvm U)
  | product u v hu hv => exact product_pvm _ _ (spinEffect_pvm u hu) (spinEffect_pvm v hv)
  | bell F G => exact ⟨rotatedBellEffect_posSemidef F G,rotatedBellEffect_projection F G,rotatedBellEffect_sum F G⟩

def qubitTwinCanonicalAt (F : Finset (QubitTwinSetting)) (η : ℝ) : Prop :=
  ∃ μ : Measure (DensitySpace (Twin 2)), IsProbabilityMeasure μ ∧
    ∀ s ∈ F, ∃ κ : Kernel (DensitySpace (Twin 2)) (QubitTwinOutcome s),
      IsMarkovKernel κ ∧ ∀ a i j,
        (∫ x, (κ x {a}).toReal • x.val i j ∂μ) =
          twinConditional (qubitTwinEffect s a) (twinState (state 2 (η:ℂ))) i j

theorem finite_qubitTwinCanonicalAt_isClosed (F : Finset (QubitTwinSetting)) :
    IsClosed {t : ℝ | qubitTwinCanonicalAt F t} := by
  classical
  let Ys : F → Type := fun s => QubitTwinOutcome s.val
  let Is : F → Type := fun s => Ys s × Twin 2 × Twin 2 × Bool
  letI (s : F) : Nonempty (Ys s) := by
    rcases s with ⟨s,hs⟩
    exact inferInstance
  let test (s : F) (a : Is s) := matrixEntryTest a.1 a.2.1 a.2.2.1 a.2.2.2
  let σ (η : ℝ) (s : F) (a : Ys s) :=
    twinConditional (qubitTwinEffect s.val a) (twinState (state 2 (η:ℂ)))
  let obs (t : ℝ) (s : F) (a : Is s) :=
    if a.2.2.2 then (σ t s a.1 a.2.1 a.2.2.1).re else (σ t s a.1 a.2.1 a.2.2.1).im
  have hc : Continuous obs := by
    apply continuous_pi
    intro s
    apply continuous_pi
    intro a
    unfold obs σ
    split_ifs
    · exact Complex.continuous_re.comp (twinConditional_entry_continuous _ _ _)
    · exact Complex.continuous_im.comp (twinConditional_entry_continuous _ _ _)
  have he (η : ℝ) : qubitTwinCanonicalAt F η ↔ AssemblageMomentHasModel Ys Is test (obs η) := by
    constructor
    · rintro ⟨μ,hμ,hM⟩
      letI := hμ
      refine ⟨μ,hμ,fun s => ?_⟩
      obtain ⟨κ,hκ,h⟩ := hM s.val s.property
      letI := hκ
      refine ⟨κ,hκ,fun a => ?_⟩
      dsimp [test,obs,σ]
      rw [matrixEntryTest_integral,h]
    · rintro ⟨μ,hμ,hM⟩
      letI := hμ
      refine ⟨μ,hμ,fun s hs => ?_⟩
      obtain ⟨κ,hκ,h⟩ := hM ⟨s,hs⟩
      letI := hκ
      refine ⟨κ,hκ,fun a i j => ?_⟩
      apply Complex.ext
      · have he := h (a,i,j,true)
        dsimp [test,obs,σ] at he
        rw [matrixEntryTest_integral] at he
        exact he
      · have he := h (a,i,j,false)
        dsimp [test,obs,σ] at he
        rw [matrixEntryTest_integral] at he
        exact he
  have hset : {t : ℝ | qubitTwinCanonicalAt F t} =
      obs ⁻¹' {v | AssemblageMomentHasModel Ys Is test v} := Set.ext he
  rw [hset]
  exact (commonAssemblageMoments_isClosed Ys Is test).preimage hc

def arbitraryQubitTwinAt (F : Finset (QubitTwinSetting)) (η : ℝ) : Prop :=
  ∃ (Ω : Type) (_mΩ : MeasurableSpace Ω) (μ : Measure Ω) (τ : Ω → Bipartite 2),
    IsProbabilityMeasure μ ∧
    @Measurable Ω (Twin 2 → Twin 2 → ℂ) _ _ τ ∧
    (∀ x, (τ x).PosSemidef ∧ (τ x).trace=1) ∧
    ∀ s ∈ F, ∃ κ : Kernel Ω (QubitTwinOutcome s), IsMarkovKernel κ ∧
      ∀ a i j, (∫ x, (κ x {a}).toReal • τ x i j ∂μ) =
        twinConditional (qubitTwinEffect s a) (twinState (state 2 (η:ℂ))) i j

theorem arbitraryQubitTwinAt_to_canonical {F : Finset (QubitTwinSetting)} {η : ℝ}
    (h : arbitraryQubitTwinAt F η) : qubitTwinCanonicalAt F η := by
  obtain ⟨Ω,mΩ,μ,τ,hμ,hm,hτ,hmodels⟩ := h
  letI : MeasurableSpace Ω := mΩ
  letI := hμ
  let D := fun x => (⟨τ x,hτ x⟩ : DensitySpace (Twin 2))
  have hD : Measurable D := density_mk_measurable τ hτ hm
  refine ⟨μ.map D,isProbabilityMeasure_map hD.aemeasurable,fun s hs => ?_⟩
  letI : Nonempty (QubitTwinOutcome s) := by exact inferInstance
  obtain ⟨κ,hκ,hκe⟩ := hmodels s hs
  letI := hκ
  obtain ⟨k,hk,he⟩ := probability_pushforward_model μ D hD κ
  exact ⟨k,hk,fun a i j => (he a i j).trans (hκe a i j)⟩


theorem qubitTwinTests_no_common_model :
    ¬ (∃ μ : Measure (DensitySpace (Twin 2)), IsProbabilityMeasure μ ∧
      ∀ s : QubitTwinSetting, ∃ κ : Kernel (DensitySpace (Twin 2)) (QubitTwinOutcome s),
        IsMarkovKernel κ ∧ ∀ a i j,
          (∫ x, (κ x {a}).toReal • x.val i j ∂μ) =
            twinConditional (qubitTwinEffect s a) (twinState (state 2 (critical 2))) i j) := by
  rintro ⟨μ,hμ,hmodel⟩
  letI := hμ
  exact twin_qubit_critical_impossible μ Subtype.val density_matrix_measurable
    (fun x => x.property.1) (fun x => x.property.2)
    (fun U => hmodel (.first U)) (fun U => hmodel (.second U))
    (fun u v hu hv => hmodel (.product u v hu hv)) (fun F G => hmodel (.bell F G))

theorem qubit_two_copy_finite_critical :
    ∃ F : Finset QubitTwinSetting, ¬ qubitTwinCanonicalAt F (1/2) := by
  classical
  by_contra! h
  have hc : ((↑(1/2 : ℝ)) : ℂ) = critical 2 := by
    norm_num [critical]
  let target (s : QubitTwinSetting) (a : QubitTwinOutcome s) :=
    twinConditional (qubitTwinEffect s a) (twinState (state 2 (critical 2)))
  have hb := finite_matrix_models_give_common QubitTwinOutcome target (fun F => by
    simpa only [qubitTwinCanonicalAt, hc, target] using h F)
  exact qubitTwinTests_no_common_model hb

theorem qubit_two_copy_steering_robust_below :
    ∃ (F : Finset QubitTwinSetting) (ε : ℝ), 0<ε ∧
      ∀ η : ℝ, |η-1/2|<ε → ¬ arbitraryQubitTwinAt F η := by
  obtain ⟨F,hF⟩ := qubit_two_copy_finite_critical
  have hopen : IsOpen {η : ℝ | ¬ qubitTwinCanonicalAt F η} :=
    (finite_qubitTwinCanonicalAt_isClosed F).isOpen_compl
  obtain ⟨ε,hε,h⟩ := Metric.isOpen_iff.mp hopen (1/2) hF
  exact ⟨F,ε,hε,fun t ht hM => h (by rwa [Metric.mem_ball,Real.dist_eq])
    (arbitraryQubitTwinAt_to_canonical hM)⟩

#print axioms WernerThreshold.qubitTwinEffect_pvm
#print axioms WernerThreshold.qubit_two_copy_steering_robust_below
end WernerThreshold

