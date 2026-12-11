module

public import QuantumFormalizations.Werner.PortCompatibility

public import QuantumFormalizations.Werner.TwinFiniteFull
public import QuantumFormalizations.Werner.ClosedAssemblages

/-! A finite steering test still works in a neighborhood below the
critical single-copy visibility (discussion after Theorem 2). -/

@[expose] public section

noncomputable section
open Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators Matrix ComplexOrder MeasureTheory
namespace WernerThreshold
open WernerLHS

def twinCanonicalAt {n : ℕ} (F : Finset (TwinSetting (n+2))) (η : ℝ) : Prop :=
  ∃ μ : Measure (DensitySpace (Twin (n+2))), IsProbabilityMeasure μ ∧
    ∀ s ∈ F, ∃ κ : Kernel (DensitySpace (Twin (n+2))) (Fin (twinArity s)),
      IsMarkovKernel κ ∧ ∀ a i j,
        (∫ x, (κ x {a}).toReal • x.val i j ∂μ) =
          twinConditional (twinTestEffect s a) (twinState (state (n+2) (η:ℂ))) i j

theorem state_entry_continuous (d : ℕ) (p q : Fin d × Fin d) :
    Continuous (fun η : ℝ => state d (η:ℂ) p q) := by
  unfold state whiteWeight antisymmetricWeight
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  fun_prop

theorem twinState_entry_continuous (d : ℕ) (p q : Twin d × Twin d) :
    Continuous (fun η : ℝ => twinState (state d (η:ℂ)) p q) :=
  (state_entry_continuous d _ _).mul (state_entry_continuous d _ _)

theorem twinConditional_entry_continuous {d : ℕ} (M : Bipartite d) (p q : Twin d) :
    Continuous (fun η : ℝ => twinConditional M (twinState (state d (η:ℂ))) p q) := by
  unfold twinConditional
  exact continuous_finset_sum _ fun a _ => continuous_finset_sum _ fun b _ =>
    continuous_const.mul (twinState_entry_continuous d _ _)

theorem finite_twinCanonicalAt_isClosed {n : ℕ} (F : Finset (TwinSetting (n+2))) :
    IsClosed {t : ℝ | twinCanonicalAt F t} := by
  classical
  let Ys : F → Type := fun s => Fin (twinArity s.val)
  let Is : F → Type := fun s => Ys s × Twin (n+2) × Twin (n+2) × Bool
  letI (s : F) : Nonempty (Ys s) := by
    rcases s with ⟨s,hs⟩
    cases s <;> exact ⟨0⟩
  let test (s : F) (a : Is s) := matrixEntryTest a.1 a.2.1 a.2.2.1 a.2.2.2
  let σ (η : ℝ) (s : F) (a : Ys s) :=
    twinConditional (twinTestEffect s.val a) (twinState (state (n+2) (η:ℂ)))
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
  have he (η : ℝ) : twinCanonicalAt F η ↔ AssemblageMomentHasModel Ys Is test (obs η) := by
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
  have hset : {t : ℝ | twinCanonicalAt F t} =
      obs ⁻¹' {v | AssemblageMomentHasModel Ys Is test v} := Set.ext he
  rw [hset]
  exact (commonAssemblageMoments_isClosed Ys Is test).preimage hc

theorem two_copy_steering_robust_below {n : ℕ} (hn : 1≤n) :
    ∃ (F : Finset (TwinSetting (n+2))) (ε : ℝ), 0<ε ∧
      ∀ η : ℝ, |η-(1-1/((n+2:ℕ):ℝ))|<ε → ¬ twinCanonicalAt F η := by
  obtain ⟨F,hF⟩ := two_copy_finitely_many_basis_tests hn
  let eta : ℝ := 1-1/((n+2:ℕ):ℝ)
  have hn' : ¬ twinCanonicalAt F eta := by
    intro h
    apply hF
    simpa only [twinCanonicalAt,CanonicalTwinModel,twinTestTarget,SetLike.mem_coe,eta,
      Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_natCast,critical] using h
  have hopen : IsOpen {η : ℝ | ¬ twinCanonicalAt F η} :=
    (finite_twinCanonicalAt_isClosed F).isOpen_compl
  obtain ⟨ε,hε,h⟩ := Metric.isOpen_iff.mp hopen eta hn'
  exact ⟨F,ε,hε,fun t ht => h (by rwa [Metric.mem_ball,Real.dist_eq])⟩


def arbitraryTwinAt {n : ℕ} (F : Finset (TwinSetting (n+2))) (η : ℝ) : Prop :=
  ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : Measure Ω) (τ : Ω → Bipartite (n+2)),
    IsProbabilityMeasure μ ∧
    @Measurable Ω (Twin (n+2) → Twin (n+2) → ℂ) _ _ τ ∧
    (∀ x, (τ x).PosSemidef ∧ (τ x).trace=1) ∧
    ∀ s ∈ F, ∃ κ : Kernel Ω (Fin (twinArity s)), IsMarkovKernel κ ∧
      ∀ a i j, (∫ x, (κ x {a}).toReal • τ x i j ∂μ) =
        twinConditional (twinTestEffect s a) (twinState (state (n+2) (η:ℂ))) i j

theorem arbitraryTwinAt_to_canonical {n : ℕ} {F : Finset (TwinSetting (n+2))} {η : ℝ}
    (h : arbitraryTwinAt F η) : twinCanonicalAt F η := by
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

theorem two_copy_steering_robust_below_arbitrary {n : ℕ} (hn : 1≤n) :
    ∃ (F : Finset (TwinSetting (n+2))) (ε : ℝ), 0<ε ∧
      ∀ η : ℝ, |η-(1-1/((n+2:ℕ):ℝ))|<ε → ¬ arbitraryTwinAt F η := by
  obtain ⟨F,ε,hε,h⟩ := two_copy_steering_robust_below hn
  exact ⟨F,ε,hε,fun η hη hM => h η hη (arbitraryTwinAt_to_canonical hM)⟩

#print axioms WernerThreshold.two_copy_steering_robust_below_arbitrary
#print axioms WernerThreshold.two_copy_steering_robust_below
end WernerThreshold
