module

public import QuantumFormalizations.HammingBound.PhysicalMacWilliams

public import Mathlib.Tactic.Ring

@[expose] public section
namespace QuantumFormalizations.HammingBound
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- The MacWilliams orientation that the Hamming LP uses is raw B to
raw A, with the same radial kernel and q^n normalization. -/
theorem tensorKernel_forward_transform (n : ℕ)
    (G : (Fin n → ι) → (Fin n → ι) → (Fin n → ι) → (Fin n → ι) → ℂ)
    (x y : ℂ) :
    rawKernelB n G (x+((Fintype.card ι:ℂ)^2-1)*y) (x-y) =
      (Fintype.card ι:ℂ)^n * rawKernelA n G x y := by
  classical
  unfold rawKernelA rawKernelB
  simp only [local_macwilliams_kernel,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro d _
  ring

theorem weighted_frame_macwilliams_forward (n : ℕ)
    (M N : (Fin n → ι) → (Fin n → ι) → ℂ) (x y : ℂ) :
    frameTraceB n M N (x+((Fintype.card ι:ℂ)^2-1)*y) (x-y) =
      (Fintype.card ι:ℂ)^n * frameTraceA n M N x y := by
  unfold frameTraceA frameTraceB
  simp only [←Finset.mul_sum,markedTensorEntry_sum]
  exact tensorKernel_forward_transform n (fun a b c d => M b a*N c d) x y

#print axioms QuantumFormalizations.HammingBound.weighted_frame_macwilliams_forward
end QuantumFormalizations.HammingBound
