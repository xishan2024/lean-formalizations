module

public import QuantumFormalizations.Werner.TwinSteering
public import QuantumFormalizations.Werner.DensityFiniteSettings
public import QuantumFormalizations.Werner.Threshold

/-! Finitely many local basis settings and the one joint Bell test suffice. -/

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Matrix Set
open scoped BigOperators Matrix ComplexOrder MeasureTheory
namespace WernerThreshold
open WernerProjective

abbrev TwinSetting (d : ℕ) := Sum (UnitaryMatrices d) Unit

abbrev twinArity {d : ℕ} : TwinSetting d → ℕ
  | Sum.inl _ => d
  | Sum.inr _ => 2

def twinTestEffect {n : ℕ} (s : TwinSetting (n+2)) : Fin (twinArity s) → Bipartite (n+2) :=
  match s with
  | Sum.inl U => fun a => localTensor (basisProjector U a) 1
  | Sum.inr _ => fun a => if a=0 then bellEffect n else 1-bellEffect n

theorem twinTestEffect_posSemidef {n : ℕ} (s : TwinSetting (n+2)) (a : Fin (twinArity s)) :
    (twinTestEffect s a).PosSemidef := by
  cases s with
  | inl U => exact localTensor_posSemidef (outer_posSemidef _) Matrix.PosSemidef.one
  | inr u =>
    change (if a=0 then bellEffect n else 1-bellEffect n).PosSemidef
    split_ifs
    · exact bellEffect_posSemidef n
    · exact bellEffect_complement_posSemidef n

theorem twinTestEffect_sum {n : ℕ} (s : TwinSetting (n+2)) :
    (∑ a, twinTestEffect s a)=1 := by
  cases s with
  | inl U =>
    ext ⟨i,k⟩ ⟨j,l⟩
    simp only [twinTestEffect, Matrix.sum_apply, localTensor, ← Finset.sum_mul]
    rw [← Matrix.sum_apply, basisProjector_sum]
    simp only [Matrix.one_apply, Prod.mk.injEq]
    split_ifs <;> simp_all
  | inr u =>
    change (∑ a : Fin 2, if a=0 then bellEffect n else 1-bellEffect n) = 1
    rw [Fin.sum_univ_two]
    simp

theorem twinTestEffect_proj {n : ℕ} (s : TwinSetting (n+2)) (a : Fin (twinArity s)) :
    twinTestEffect s a * twinTestEffect s a=twinTestEffect s a := by
  cases s with
  | inl U =>
    change tensorMatrix (basisProjector U a) (1 : Local (n+2)) * tensorMatrix (basisProjector U a) (1 : Local (n+2)) = tensorMatrix (basisProjector U a) (1 : Local (n+2))
    rw [tensorMatrix_mul, basisProjector_idempotent, one_mul]
  | inr u =>
    change (if a=0 then bellEffect n else 1-bellEffect n) *
      (if a=0 then bellEffect n else 1-bellEffect n) =
        (if a=0 then bellEffect n else 1-bellEffect n)
    split_ifs
    · exact bellEffect_projection n
    · simp [sub_mul, mul_sub, bellEffect_projection]

def twinTestTarget {n : ℕ} (s : TwinSetting (n+2)) (a : Fin (twinArity s)) : Bipartite (n+2) :=
  twinConditional (twinTestEffect s a) (twinState (state (n+2) (critical (n+2))))

def CanonicalTwinModel {n : ℕ} (S : Set (TwinSetting (n+2))) : Prop :=
  ∃ μ : Measure (DensitySpace (Twin (n+2))), IsProbabilityMeasure μ ∧
    ∀ s ∈ S, ∃ κ : Kernel (DensitySpace (Twin (n+2))) (Fin (twinArity s)),
      IsMarkovKernel κ ∧ ∀ a i j,
        (∫ x, (κ x {a}).toReal • x.val i j ∂μ) = twinTestTarget s a i j

theorem twinTests_no_common_model {n : ℕ} (hn : 1≤n) :
    ¬ CanonicalTwinModel (n:=n) Set.univ := by
  rintro ⟨μ,hμ,hmodel⟩
  letI := hμ
  exact twin_model_impossible_dge3 hn μ Subtype.val density_matrix_measurable
    (fun x => x.property.1) (fun x => x.property.2)
    (fun U => hmodel (Sum.inl U) (mem_univ _))
    (by
      obtain ⟨κ,hκ,he⟩ := hmodel (Sum.inr ()) (mem_univ _)
      refine ⟨κ,hκ,fun i j => ?_⟩
      simpa only [twinTestTarget, twinTestEffect, if_pos rfl, ite_true, bellSigma] using he 0 i j)

theorem two_copy_finitely_many_basis_tests {n : ℕ} (hn : 1≤n) :
    ∃ F : Finset (TwinSetting (n+2)), ¬ CanonicalTwinModel (↑F : Set (TwinSetting (n+2))) := by
  classical
  by_contra! h
  let Ys : TwinSetting (n+2) → Type := fun s => Fin (twinArity s)
  letI (s : TwinSetting (n+2)) : Nonempty (Ys s) := by
    cases s <;> exact ⟨0⟩
  have hb := finite_matrix_models_give_common Ys (twinTestTarget (n:=n)) (fun F => h F)
  obtain ⟨μ,hμ,hM⟩ := hb
  exact twinTests_no_common_model hn ⟨μ,hμ,fun s _ => hM s⟩

theorem two_copy_critical_minimum_dge3 {n : ℕ} (hn : 1≤n) :
    HasCommonWernerLHS (n+2) (1-1/((n+2:ℕ):ℝ)) ∧
      (∃ F : Finset (TwinSetting (n+2)), ¬ CanonicalTwinModel (↑F : Set (TwinSetting (n+2)))) := by
  refine ⟨?_,two_copy_finitely_many_basis_tests hn⟩
  have hd : 2≤n+2 := by omega
  have hp : (0:ℝ)<((n+2:ℕ):ℝ) := by positivity
  have h1 : (1:ℝ)≤((n+2:ℕ):ℝ) := by exact_mod_cast (show 1≤n+2 by omega)
  exact (werner_povm_steering_threshold hd _ (sub_nonneg.mpr ((div_le_one hp).2 h1))
    (sub_le_self _ (div_nonneg zero_le_one hp.le))).2 le_rfl

#print axioms WernerThreshold.two_copy_critical_minimum_dge3
end WernerThreshold
