import QuantumFormalizations.Werner.TwoCopyTheorem
import QuantumFormalizations.Werner.WernerBellLocality
import QuantumFormalizations.Werner.BellOutcomeProbability
import QuantumFormalizations.Werner.QubitConditionalSeparable

/-! Corollaries in the swap parameter and entanglement of the joint
conditional outcome in dimension at least three. -/
noncomputable section
open Matrix
open scoped Matrix ComplexOrder ComplexConjugate
namespace WernerThreshold

theorem werner_swap_threshold {d : ℕ} (hd : 2≤d) (η : ℝ) (hη0 : 0≤η) (hη1 : η≤1) :
    HasCommonWernerLHS d η ↔
      -1+1/(d:ℝ)+1/(d:ℝ)^2 ≤ (trace (exchange d * state d (η:ℂ))).re := by
  rw [werner_povm_steering_threshold hd η hη0 hη1, state_swap_parameter hd]
  have hC : (d:ℂ)≠0 := by exact_mod_cast (show d≠0 by omega)
  have hdR : 0 < (d:ℝ) := by exact_mod_cast (show 0<d by omega)
  rw [show (1-(η:ℂ))/(d:ℂ)-(η:ℂ) = (((1-η)/(d:ℝ)-η : ℝ):ℂ) by push_cast; rfl,Complex.ofReal_re]
  constructor
  · intro h
    have hm : 0 ≤ (1+1/(d:ℝ))*(1-1/(d:ℝ)-η) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr h)
    have hn : (1+1/(d:ℝ))*(1-1/(d:ℝ)-η) =
      ((1-η)/(d:ℝ)-η) - (-1+1/(d:ℝ)+1/(d:ℝ)^2) := by ring
    rw [hn] at hm
    exact sub_nonneg.mp hm
  · intro h
    have hm : 0 ≤ ((1-η)/(d:ℝ)-η) - (-1+1/(d:ℝ)+1/(d:ℝ)^2) := sub_nonneg.mpr h
    have hn : ((1-η)/(d:ℝ)-η) - (-1+1/(d:ℝ)+1/(d:ℝ)^2) =
      (1+1/(d:ℝ))*(1-1/(d:ℝ)-η) := by ring
    rw [hn] at hm
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hm (by positivity))

inductive BipartiteSeparable {d : ℕ} : Bipartite d → Prop
  | zero : BipartiteSeparable 0
  | tensor {A B : Local d} (hA : A.PosSemidef) (hB : B.PosSemidef) :
      BipartiteSeparable (localTensor A B)
  | add {A B : Bipartite d} (hA : BipartiteSeparable A) (hB : BipartiteSeparable B) :
      BipartiteSeparable (A+B)
  | scale {A : Bipartite d} (r : ℝ) (hr : 0≤r) (hA : BipartiteSeparable A) :
      BipartiteSeparable ((r:ℂ) • A)

private theorem matrixPSD_real_scale {J : Type*} [Fintype J] {A : Matrix J J ℂ}
    (hA : A.PosSemidef) (r : ℝ) (hr : 0≤r) : ((r:ℂ) • A).PosSemidef := by
  constructor
  · change ((r:ℂ) • A)ᴴ = _
    rw [conjTranspose_smul,hA.1.eq]
    change conj (r:ℂ) • A = _
    rw [Complex.conj_ofReal]
  · intro v
    rw [Matrix.smul_mulVec_assoc,dotProduct_smul,smul_eq_mul]
    exact mul_nonneg (RCLike.nonneg_iff.mpr (by change 0≤r ∧ (0:ℝ)=0; exact ⟨hr,rfl⟩))
      (hA.2 v)

theorem bipartiteSeparable_PPT {d : ℕ} {A : Bipartite d} (h : BipartiteSeparable A) :
    (partialTranspose₂ A).PosSemidef := by
  induction h with
  | zero => exact Matrix.PosSemidef.zero
  | tensor hA hB => exact product_PPT hA hB
  | add _ _ h₁ h₂ => exact h₁.add h₂
  | scale r hr _ h₁ => exact matrixPSD_real_scale h₁ r hr

theorem critical_bell_conditional_entangled (n : ℕ) (hn : 1≤n) :
    ¬ BipartiteSeparable (bellSigma n) :=
  fun h => eq13_not_PPT n hn (bipartiteSeparable_PPT h)

theorem critical_qubit_conditionals_are_separable (A : Bipartite 2) (hA : A.PosSemidef) :
    BipartiteSeparable (twinConditional A (twinState (state 2 (critical 2)))) := by
  have h := critical_qubit_twin_conditionals_separable A hA
  generalize twinConditional A (twinState (state 2 (critical 2))) = B at h ⊢
  induction h with
  | zero => exact .zero
  | tensor hA hB => exact .tensor hA hB
  | add _ _ h₁ h₂ => exact .add h₁ h₂
  | scale r hr _ h₁ => exact .scale r hr h₁

#print axioms WernerThreshold.werner_swap_threshold
#print axioms WernerThreshold.critical_bell_conditional_entangled
end WernerThreshold
