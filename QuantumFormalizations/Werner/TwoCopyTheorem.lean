module

public import QuantumFormalizations.Werner.TwinFinite
public import QuantumFormalizations.Werner.QubitSteering
public import QuantumFormalizations.Werner.Threshold

/-! The exact minimum number of copies at critical visibility, Theorem 2. -/

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators Matrix ComplexOrder
namespace WernerThreshold
open WernerProjective

def IsPhysicalPVM {J L : Type*} [Fintype J] [DecidableEq J] [Fintype L]
    (A : L → Matrix J J ℂ) : Prop :=
  (∀ a, (A a).PosSemidef) ∧ (∀ a, A a*A a=A a) ∧ (∑ a, A a) = 1

def HasTwinProjectiveLHS {d : ℕ} (ρ : TwinState d) : Prop :=
  ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : Measure Ω) (τ : Ω → Bipartite d),
    IsProbabilityMeasure μ ∧ @Measurable Ω (Twin d → Twin d → ℂ) _ _ τ ∧
    (∀ x, (τ x).PosSemidef) ∧ (∀ x, (τ x).trace=1) ∧
    ∀ (L : Type) [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L]
      (A : L → Bipartite d), IsPhysicalPVM A →
      ∃ κ : Kernel Ω L, IsMarkovKernel κ ∧
        ∀ a i j, (∫ x, (κ x {a}).toReal • τ x i j ∂μ) = twinConditional (A a) ρ i j

theorem basisProjector_pvm {d : ℕ} (U : UnitaryMatrices d) :
    IsPhysicalPVM (basisProjector U) :=
  ⟨fun a => outer_posSemidef _, basisProjector_idempotent U, basisProjector_sum U⟩

theorem spinEffect_pvm (u : Fin 3 → ℝ) (hu : dotProduct u u=1) : IsPhysicalPVM (spinEffect u) :=
  ⟨spinEffect_posSemidef u hu, spinEffect_projection u hu, spinEffect_sum u⟩

theorem localTensor_one_pvm {d : ℕ} {L : Type*} [Fintype L] (A : L → Local d)
    (h : IsPhysicalPVM A) : IsPhysicalPVM (fun a => localTensor (A a) 1) := by
  refine ⟨fun a => localTensor_posSemidef (h.1 a) Matrix.PosSemidef.one, ?_, ?_⟩
  · intro a
    change tensorMatrix (A a) (1:Local d) * tensorMatrix (A a) (1:Local d) = _
    rw [tensorMatrix_mul,h.2.1 a,one_mul]
    rfl
  · ext ⟨i,k⟩ ⟨j,l⟩
    simp only [Matrix.sum_apply,localTensor, ← Finset.sum_mul]
    rw [← Matrix.sum_apply,h.2.2]
    simp only [Matrix.one_apply,Prod.mk.injEq]
    split_ifs <;> simp_all

theorem one_localTensor_pvm {d : ℕ} {L : Type*} [Fintype L] (A : L → Local d)
    (h : IsPhysicalPVM A) : IsPhysicalPVM (fun a => localTensor 1 (A a)) := by
  refine ⟨fun a => localTensor_posSemidef Matrix.PosSemidef.one (h.1 a), ?_, ?_⟩
  · intro a
    change tensorMatrix (1:Local d) (A a) * tensorMatrix (1:Local d) (A a) = _
    rw [tensorMatrix_mul,h.2.1 a,one_mul]
    rfl
  · ext ⟨i,k⟩ ⟨j,l⟩
    simp only [Matrix.sum_apply,localTensor, ← Finset.mul_sum]
    rw [← Matrix.sum_apply,h.2.2]
    simp only [Matrix.one_apply,Prod.mk.injEq]
    split_ifs <;> simp_all

theorem product_pvm {d : ℕ} {L K : Type*} [Fintype L] [Fintype K]
    (A : L → Local d) (B : K → Local d) (hA : IsPhysicalPVM A) (hB : IsPhysicalPVM B) :
    IsPhysicalPVM (fun a : L×K => localTensor (A a.1) (B a.2)) := by
  refine ⟨fun a => localTensor_posSemidef (hA.1 a.1) (hB.1 a.2), ?_, ?_⟩
  · intro a
    change tensorMatrix (A a.1) (B a.2) * tensorMatrix (A a.1) (B a.2) = _
    rw [tensorMatrix_mul,hA.2.1 a.1,hB.2.1 a.2]
    rfl
  · ext ⟨i,k⟩ ⟨j,l⟩
    simp only [Matrix.sum_apply,Fintype.sum_prod_type,localTensor,
      ← Finset.mul_sum, ← Finset.sum_mul]
    rw [← Matrix.sum_apply,← Matrix.sum_apply,hA.2.2,hB.2.2]
    simp only [Matrix.one_apply,Prod.mk.injEq]
    split_ifs <;> simp_all

theorem two_copy_critical_projective_steerable {d : ℕ} (hd : 2≤d) :
    ¬ HasTwinProjectiveLHS (twinState (state d (critical d))) := by
  obtain ⟨n,rfl⟩ : ∃ n, d=n+2 := ⟨d-2,by omega⟩
  rintro ⟨Ω,mΩ,μ,τ,hμ,hm,hτ,htr,hmodel⟩
  letI : MeasurableSpace Ω := mΩ
  letI := hμ
  have hfirst (U : UnitaryMatrices (n+2)) :=
    hmodel (Fin (n+2)) (fun a => localTensor (basisProjector U a) 1)
      (localTensor_one_pvm _ (basisProjector_pvm U))
  by_cases hn : n=0
  · subst n
    exact twin_qubit_critical_impossible μ τ hm hτ htr hfirst
      (fun U => hmodel (Fin 2) (fun a => localTensor 1 (basisProjector U a))
        (one_localTensor_pvm _ (basisProjector_pvm U)))
      (fun u v hu hv => hmodel (Fin 2×Fin 2)
        (fun a => localTensor (spinEffect u a.1) (spinEffect v a.2))
        (product_pvm _ _ (spinEffect_pvm u hu) (spinEffect_pvm v hv)))
      (fun F G => hmodel (Fin 4) (rotatedBellEffect F G)
        ⟨rotatedBellEffect_posSemidef F G,rotatedBellEffect_projection F G,rotatedBellEffect_sum F G⟩)
  · apply twin_model_impossible_dge3 (by omega) μ τ hm hτ htr hfirst
    let s : TwinSetting (n+2) := Sum.inr ()
    obtain ⟨κ,hκ,he⟩ := hmodel (Fin 2) (twinTestEffect s)
      ⟨twinTestEffect_posSemidef s,twinTestEffect_proj s,twinTestEffect_sum s⟩
    exact ⟨κ,hκ,fun i j => by simpa only [s,twinTestEffect,if_pos rfl,ite_true,bellSigma] using he 0 i j⟩

theorem two_copy_critical_minimum {d : ℕ} (hd : 2≤d) :
    HasCommonWernerLHS d (1-1/(d:ℝ)) ∧
      ¬ HasTwinProjectiveLHS (twinState (state d (critical d))) := by
  refine ⟨?_,two_copy_critical_projective_steerable hd⟩
  have h1 : (1:ℝ)≤(d:ℝ) := by exact_mod_cast (show 1≤d by omega)
  have hp : (0:ℝ)<(d:ℝ) := by positivity
  exact (werner_povm_steering_threshold hd _ (sub_nonneg.mpr ((div_le_one hp).2 h1))
    (sub_le_self _ (div_nonneg zero_le_one hp.le))).2 le_rfl

#print axioms WernerThreshold.two_copy_critical_minimum
end WernerThreshold
