import QuantumFormalizations.Werner.WernerBellLocality
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! A single sphere POVM is the parent observable for all critical
conditional effects, including standard Borel outcome measurements. -/
noncomputable section
open Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators Matrix ComplexOrder ComplexConjugate MeasureTheory
namespace WernerThreshold

def sphereParentEffect (n : ℕ) (S : Set (WernerSphere (n+1))) : Local (n+1) :=
  Matrix.of fun i j => ((n+1:ℕ):ℂ) * ∫ x in S, sphereEntry i j x ∂wernerSpherePrior n

theorem sphereParentEffect_empty (n : ℕ) : sphereParentEffect n ∅=0 := by
  ext i j
  simp [sphereParentEffect]

theorem sphereParentEffect_univ (n : ℕ) : sphereParentEffect n univ=1 := by
  ext i j
  have hn : (((n+1:ℕ):ℝ):ℂ)≠0 := by positivity
  simp only [sphereParentEffect, Matrix.of_apply, Measure.restrict_univ, sphereState_mean,
    Complex.real_smul, Complex.ofReal_inv]
  rw [← mul_assoc]
  change (((n+1:ℕ):ℂ) * (((n+1:ℕ):ℝ):ℂ)⁻¹) * (if i=j then (1:ℂ) else 0) = _
  rw [Complex.ofReal_natCast, mul_inv_cancel₀ (by positivity : ((n+1:ℕ):ℂ) ≠ 0), one_mul, Matrix.one_apply]

theorem sphereEntry_integrable {n : ℕ} (i j : Fin (n+1)) :
    Integrable (sphereEntry i j) (wernerSpherePrior n) :=
  (continuous_sphereEntry i j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem sphereParentEffect_posSemidef (n : ℕ) (S : Set (WernerSphere (n+1))) :
    (sphereParentEffect n S).PosSemidef := by
  let μ := (wernerSpherePrior n).restrict S
  let B : Local (n+1) := Matrix.of fun i j => ∫ x, sphereEntry i j x ∂μ
  have hB : B.PosSemidef := by
    constructor
    · ext i j
      change star (∫ x, sphereEntry j i x ∂μ) = ∫ x, sphereEntry i j x ∂μ
      have h : (∫ x, conj (sphereEntry j i x) ∂μ) = conj (∫ x, sphereEntry j i x ∂μ) :=
        integral_conj
      change conj (∫ x, sphereEntry j i x ∂μ) = _
      rw [← h]
      apply integral_congr_ae
      filter_upwards [] with x
      exact congrArg (fun M : Local (n+1) => M i j) (sphereState_posSemidef x).1.eq
    · intro v
      change 0 ≤ sesqMatrix B v v
      have hI := integral_sesqMatrix μ sphereState
        (fun i j => (sphereEntry_integrable (n:=n) i j).integrableOn) v v
      have h' : sesqMatrix B v v = ∫ x, sesqMatrix (sphereState x) v v ∂μ := hI.symm
      rw [h', RCLike.nonneg_iff (K:=ℂ)]
      have hfi : Integrable (fun x => sesqMatrix (sphereState x) v v) μ := by
        simp_rw [sesqMatrix_expand]
        exact integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ =>
          (((sphereEntry_integrable (n:=n) i j).integrableOn (s:=S)).const_mul _).mul_const _
      have hre := integral_re hfi
      have him := integral_im hfi
      change (∫ x, (sesqMatrix (sphereState x) v v).re ∂μ) =
        (∫ x, sesqMatrix (sphereState x) v v ∂μ).re at hre
      change (∫ x, (sesqMatrix (sphereState x) v v).im ∂μ) =
        (∫ x, sesqMatrix (sphereState x) v v ∂μ).im at him
      change 0 ≤ (∫ x, sesqMatrix (sphereState x) v v ∂μ).re ∧
        (∫ x, sesqMatrix (sphereState x) v v ∂μ).im = 0
      rw [← hre, ← him]
      constructor
      · exact integral_nonneg fun x => (sphereState_posSemidef x).re_dotProduct_nonneg v
      · have hz (x : WernerSphere (n+1)) : (sesqMatrix (sphereState x) v v).im = 0 :=
          (RCLike.nonneg_iff (K:=ℂ)).mp ((sphereState_posSemidef x).2 v) |>.2
        simp [hz]
  have hparent : sphereParentEffect n S = (((n+1:ℕ):ℝ):ℂ) • B := by
    rw [Complex.ofReal_natCast]
    rfl
  rw [hparent]
  constructor
  · change ((((n+1:ℕ):ℝ):ℂ) • B)ᴴ = _
    rw [conjTranspose_smul, hB.1.eq]
    change conj (((n+1:ℕ):ℝ):ℂ) • B = _
    rw [Complex.conj_ofReal]
  · intro v
    rw [Matrix.smul_mulVec_assoc, dotProduct_smul, smul_eq_mul]
    exact mul_nonneg (RCLike.nonneg_iff.mpr (by simp; positivity)) (hB.2 v)

def sphereParentPOVM (n : ℕ) : BorelPOVM (n+1) (WernerSphere (n+1)) where
  effect := sphereParentEffect n
  effect_empty := sphereParentEffect_empty n
  effect_univ := sphereParentEffect_univ n
  positive := fun S _ => sphereParentEffect_posSemidef n S
  additive := by
    intro S hS hdis i j
    exact (hasSum_integral_iUnion hS hdis (sphereEntry_integrable (n:=n) i j).integrableOn).mul_left _

/-- The postprocessing of a sphere POVM by a Markov rule, given as its
Radon–Nikodym density against the scalar sphere probability measure. -/
def sphereParentPostprocess {n : ℕ} {Y : Type*} [MeasurableSpace Y]
    (κ : Kernel (WernerSphere (n+1)) Y) (S : Set Y) : Local (n+1) :=
  Matrix.of fun i j => ((n+1:ℕ):ℂ) * ∫ x, (κ x S).toReal • sphereEntry i j x ∂wernerSpherePrior n

theorem werner_critical_joint_measurability {n : ℕ} (hd : 2≤n+1)
    {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    (M : BorelPOVM (n+1) Y) :
    ∃ κ : Kernel (WernerSphere (n+1)) Y, IsMarkovKernel κ ∧
      ∀ S, MeasurableSet S → sphereParentPostprocess κ S =
        ((n+1:ℕ):ℂ) • conditional (M.effect S) (state (n+1) (critical (n+1))) := by
  obtain ⟨κ,hκ,he⟩ := werner_borel_critical M
  refine ⟨κ,hκ,fun S hS => ?_⟩
  ext i j
  simp only [sphereParentPostprocess, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    he S hS, criticalEffectEntry_physical hd]

#print axioms WernerThreshold.sphereParentPOVM
#print axioms WernerThreshold.werner_critical_joint_measurability
end WernerThreshold
