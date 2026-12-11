module

public import QuantumFormalizations.HammingBound.RainsSpinFlipLocal
public import QuantumFormalizations.HammingBound.PhysicalMacWilliamsForward
public import QuantumFormalizations.HammingBound.PhysicalFrameWeight

@[expose] public section

namespace QuantumFormalizations.HammingBound
open Matrix
open scoped BigOperators Matrix

private noncomputable def binaryLocalFrame (o : Option (Fin 2 × Fin 2)) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun a b => frameEntry o a b

private theorem binaryLocalFrame_flip (o : Option (Fin 2 × Fin 2)) (a b : Fin 2) :
    shadowFlipLocal (binaryLocalFrame o) a b = (if o.isSome then -1 else 1) * frameEntry o a b := by
  cases o with
  | none =>
      fin_cases a <;> fin_cases b <;>
        simp [shadowFlipLocal, shadowSign, shadowBar, binaryLocalFrame, frameEntry, localDelta]
  | some p =>
      rcases p with ⟨i,j⟩
      fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
        norm_num [shadowFlipLocal, shadowSign, shadowBar, binaryLocalFrame, frameEntry,
          tracelessCell, localCell, localDelta]

theorem shadowFlip_globalFrame {n : ℕ} (o : Fin n → Option (Fin 2 × Fin 2)) :
    shadowFlip (globalFrameMatrix n o) =
      ((-1 : ℂ) ^ (frameSupport o).card) • globalFrameMatrix n o := by
  have hh : globalFrameMatrix n o =
      (fun a b => ∏ j, binaryLocalFrame (o j) (a j) (b j)) := by rfl
  rw [hh, shadowFlip_tensor]
  ext a b
  simp only [binaryLocalFrame_flip, Finset.prod_mul_distrib, Matrix.smul_apply, smul_eq_mul]
  congr 1
  unfold frameSupport
  rw [← Finset.prod_const]
  exact (Finset.prod_filter _ _).symm

theorem shadowFrameTraceA {n : ℕ} (P : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)
    (x y : ℂ) :
    frameTraceA n P (shadowFlip P) x y = frameTraceA n P P x (-y) := by
  rw [frameTraceA_weighted_traces, frameTraceA_weighted_traces]
  apply Finset.sum_congr rfl
  intro o _
  rw [← shadowFlip_trace_right, shadowFlip_conjTranspose, shadowFlip_globalFrame,
    Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    star_pow, star_neg, star_one, neg_div, neg_pow]
  ring

theorem shadowFrameTraceB {n : ℕ}
    (P : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) (x y : ℂ) :
    frameTraceB n P (shadowFlip P) x y =
      (2 : ℂ)^n * frameTraceA n P P ((x + 3*y)/4) ((y - x)/4) := by
  have hh := weighted_frame_macwilliams_forward n P (shadowFlip P)
      ((x + 3*y)/4) ((x-y)/4)
  simp only [Fintype.card_fin,Nat.cast_ofNat] at hh
  have hx : (x+3*y)/4 + ((2:ℂ)^2-1)*((x-y)/4) = x := by ring
  have hy : (x+3*y)/4 - (x-y)/4 = y := by ring
  rw [hx,hy,shadowFrameTraceA] at hh
  rw [hh]
  congr 2
  ring

theorem shadowBTerm_nonneg {n : ℕ} {κ : Type*} [Fintype κ]
    (U : Matrix (Fin n → Fin 2) κ ℂ) (o : Fin n → Option (Fin 2 × Fin 2)) :
    0 ≤ (globalFrameMatrix n o * (U * Uᴴ) * (globalFrameMatrix n o)ᴴ *
      shadowFlip (U * Uᴴ)).trace.re := by
  let E := globalFrameMatrix n o
  change 0 ≤ (E * (U * Uᴴ) * Eᴴ * shadowFlip (U * Uᴴ)).trace.re
  rw [Matrix.mul_assoc E, Matrix.mul_assoc E, Matrix.trace_mul_comm]
  simpa only [Matrix.conjTranspose_conjTranspose] using shadowCross_trace_nonneg U Eᴴ

theorem binaryFrameTraceA_scale {n : ℕ}
    (P Q : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) (s x y : ℂ) :
    frameTraceA n P Q (s*x) (s*y) = s^n * frameTraceA n P Q x y := by
  rw [frameTraceA_weighted_traces, frameTraceA_weighted_traces, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro o _
  let w := (frameSupport o).card
  have hw : w ≤ n := by simpa [w] using Finset.card_le_univ (frameSupport o)
  have hs : s^(n-w)*s^w = s^n := by rw [←pow_add, Nat.sub_add_cancel hw]
  rw [mul_div_assoc, mul_pow, mul_pow]
  calc
    _ = (s^(n-w)*s^w) * (x^(n-w)*(y/(Fintype.card (Fin 2):ℂ))^w *
        (P*globalFrameMatrix n o).trace * (Q*(globalFrameMatrix n o)ᴴ).trace) := by
      dsimp [w]
      ring
    _ = _ := by rw [hs]

theorem shadowFrameTraceB_half {n : ℕ}
    (P : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) (x y : ℂ) :
    frameTraceB n P (shadowFlip P) x y =
      frameTraceA n P P ((x + 3*y)/2) ((y - x)/2) := by
  rw [shadowFrameTraceB]
  have hx : (x+3*y)/4 = (1/2:ℂ)*((x+3*y)/2) := by ring
  have hy : (y-x)/4 = (1/2:ℂ)*((y-x)/2) := by ring
  rw [hx,hy,binaryFrameTraceA_scale,← mul_assoc,← mul_pow]
  norm_num

#print axioms shadowFrameTraceB_half
#print axioms shadowFrameTraceB
#print axioms shadowBTerm_nonneg
#print axioms shadowFrameTraceA
#print axioms shadowFlip_globalFrame
end QuantumFormalizations.HammingBound
