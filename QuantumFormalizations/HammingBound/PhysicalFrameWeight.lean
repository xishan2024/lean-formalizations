module

public import QuantumFormalizations.HammingBound.PhysicalMacWilliams
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public section

namespace QuantumFormalizations.HammingBound
open scoped BigOperators
open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def frameSupport {n : ℕ} (o : Fin n → Option (ι×ι)) : Finset (Fin n) :=
  Finset.univ.filter (fun j => (o j).isSome = true)

theorem frameWeight_mark (n : ℕ) (o : Fin n → Option (ι×ι)) (x y : ℂ) :
    (∏ j, frameMark x y (o j)) =
      x^(n-(frameSupport o).card)*(y/(Fintype.card ι:ℂ))^(frameSupport o).card := by
  classical
  let S := frameSupport o
  have h (j : Fin n) : frameMark x y (o j)= if j∈S then y/(Fintype.card ι:ℂ) else x := by
    cases ho : o j <;> simp [S,frameSupport,frameMark,ho]
  simp only [h,Finset.prod_ite,Finset.prod_const]
  have hpos : (Finset.univ.filter (· ∈ S))=S := by ext j; simp
  have hneg : (Finset.univ.filter (· ∉ S))=Sᶜ := by ext j; simp
  rw [hpos,hneg,Finset.card_compl,Fintype.card_fin,mul_comm]

noncomputable def globalFrameEntry (n : ℕ) (o : Fin n → Option (ι×ι))
    (a b : Fin n → ι) : ℂ := ∏ j, frameEntry (o j) (a j) (b j)

theorem markedTensorEntry_weighted (n : ℕ) (x y : ℂ)
    (o : Fin n → Option (ι×ι)) (a b c d : Fin n → ι) :
    markedTensorEntry n x y o a b c d =
      (x^(n-(frameSupport o).card)*(y/(Fintype.card ι:ℂ))^(frameSupport o).card)*
      globalFrameEntry n o a b*star (globalFrameEntry n o c d) := by
  unfold markedTensorEntry globalFrameEntry
  simp only [Finset.prod_mul_distrib,frameWeight_mark,star_prod]

open Matrix
open scoped Matrix

noncomputable def globalFrameMatrix (n : ℕ) (o : Fin n → Option (ι×ι)) :
    Matrix (Fin n → ι) (Fin n → ι) ℂ :=
  Matrix.of (globalFrameEntry n o)

private theorem frame_sum_swap (n : ℕ)
    (F : (Fin n → ι) → (Fin n → ι) → (Fin n → ι) → (Fin n → ι) →
       (Fin n → Option (ι×ι)) → ℂ) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ o, F a b c d o) =
       ∑ o, ∑ a, ∑ b, ∑ c, ∑ d, F a b c d o := by
  classical
  calc
    _ = ∑ a, ∑ b, ∑ c, ∑ o, ∑ d, F a b c d o := by
      simp only [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ)
        (f:=fun d o => F _ _ _ d o)]
    _ = ∑ a, ∑ b, ∑ o, ∑ c, ∑ d, F a b c d o := by
      simp only [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ)
        (f:=fun c o => ∑ d, F _ _ c d o)]
    _ = ∑ a, ∑ o, ∑ b, ∑ c, ∑ d, F a b c d o := by
      simp only [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ)
        (f:=fun b o => ∑ c, ∑ d, F _ b c d o)]
    _ = _ := Finset.sum_comm

theorem frameTraceA_weighted_traces (n : ℕ)
    (M N : Matrix (Fin n → ι) (Fin n → ι) ℂ) (x y : ℂ) :
    frameTraceA n M N x y =
      ∑ o : Fin n → Option (ι×ι),
      (x^(n-(frameSupport o).card)*(y/(Fintype.card ι:ℂ))^(frameSupport o).card)*
      (M*globalFrameMatrix n o).trace*(N*(globalFrameMatrix n o)ᴴ).trace := by
  classical
  unfold frameTraceA
  rw [frame_sum_swap]
  apply Finset.sum_congr rfl
  intro o _
  simp only [markedTensorEntry_weighted]
  let w := x^(n-(frameSupport o).card)*(y/(Fintype.card ι:ℂ))^(frameSupport o).card
  have h1 : (M*globalFrameMatrix n o).trace = ∑ a, ∑ b, M b a*globalFrameEntry n o a b := by
    unfold Matrix.trace
    simp only [Matrix.diag_apply,Matrix.mul_apply,globalFrameMatrix,Matrix.of_apply]
    exact Finset.sum_comm
  have h2 : (N*(globalFrameMatrix n o)ᴴ).trace = ∑ c, ∑ d, N c d*star (globalFrameEntry n o c d) := by
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
      globalFrameMatrix,Matrix.of_apply]
  change _ = w*(M*globalFrameMatrix n o).trace*(N*(globalFrameMatrix n o)ᴴ).trace
  rw [h1,h2]
  simp_rw [Finset.mul_sum _ _ w]
  rw [Finset.sum_mul]
  simp_rw [Finset.sum_mul]
  simp only [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro d _
  ring

private theorem frame_sum_rotate (n : ℕ)
    (F : (Fin n → ι) → (Fin n → ι) → (Fin n → ι) → (Fin n → ι) → ℂ) :
    (∑ a, ∑ b, ∑ c, ∑ d, F a b c d) =
       ∑ d, ∑ c, ∑ a, ∑ b, F a b c d := by
  classical
  calc
    _ = ∑ a, ∑ b, ∑ d, ∑ c, F a b c d := by
      simp only [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ)
        (f:=fun c d => F _ _ c d)]
    _ = ∑ a, ∑ d, ∑ b, ∑ c, F a b c d := by
      simp only [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ)
        (f:=fun b d => ∑ c, F _ b c d)]
    _ = ∑ d, ∑ a, ∑ b, ∑ c, F a b c d := Finset.sum_comm
    _ = ∑ d, ∑ a, ∑ c, ∑ b, F a b c d := by
      simp only [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ)
        (f:=fun b c => F _ b c _)]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d _
      exact Finset.sum_comm

theorem frameTraceB_weighted_traces (n : ℕ)
    (M N : Matrix (Fin n → ι) (Fin n → ι) ℂ) (x y : ℂ) :
    frameTraceB n M N x y =
      ∑ o : Fin n → Option (ι×ι),
      (x^(n-(frameSupport o).card)*(y/(Fintype.card ι:ℂ))^(frameSupport o).card)*
      (globalFrameMatrix n o*M*(globalFrameMatrix n o)ᴴ*N).trace := by
  classical
  unfold frameTraceB
  rw [frame_sum_swap]
  apply Finset.sum_congr rfl
  intro o _
  rw [frame_sum_rotate]
  simp only [markedTensorEntry_weighted,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,
    Matrix.conjTranspose_apply,globalFrameMatrix,Matrix.of_apply,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

#print axioms QuantumFormalizations.HammingBound.frameTraceB_weighted_traces
#print axioms QuantumFormalizations.HammingBound.frameTraceA_weighted_traces
#print axioms QuantumFormalizations.HammingBound.markedTensorEntry_weighted
end QuantumFormalizations.HammingBound
