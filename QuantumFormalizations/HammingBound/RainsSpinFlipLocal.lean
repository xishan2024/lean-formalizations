module

public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace QuantumFormalizations.HammingBound

/-- Sign of the antisymmetric two-dimensional tensor in the standard basis. -/
def shadowSign (a : Fin 2) : ℂ := if a = 0 then 1 else -1

/-- The basis involution exchanging the two states of a qubit. -/
def shadowBar (a : Fin 2) : Fin 2 := 1 - a

/-- Entrywise form of the binary spin flip, stated on arbitrary matrices so
the trace-duality identity can be reused with the existing tensor frame. -/
def shadowFlipLocal (M : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun a b => shadowSign a * shadowSign b * M (shadowBar b) (shadowBar a)

theorem shadowFlipLocal_trace_sub (M : Matrix (Fin 2) (Fin 2) ℂ) :
    shadowFlipLocal M = (M 0 0 + M 1 1) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - M := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [shadowFlipLocal, shadowSign, shadowBar, Matrix.one_apply]

theorem shadowBar_involution (a : Fin 2) : shadowBar (shadowBar a) = a := by
  fin_cases a <;> decide

theorem shadowSign_bar (a : Fin 2) : shadowSign (shadowBar a) = -shadowSign a := by
  fin_cases a <;> simp [shadowBar,shadowSign]

theorem shadowSign_mul_self (a : Fin 2) : shadowSign a * shadowSign a = 1 := by
  fin_cases a <;> simp [shadowSign]

open scoped BigOperators Matrix

noncomputable def shadowTensorSign {n : ℕ} (a : Fin n → Fin 2) : ℂ :=
  ∏ j, shadowSign (a j)

theorem shadowTensorSign_star {n : ℕ} (a : Fin n → Fin 2) :
    star (shadowTensorSign a) = shadowTensorSign a := by
  change (starRingEnd ℂ) (∏ j, shadowSign (a j)) = _
  rw [map_prod]
  unfold shadowTensorSign
  apply Finset.prod_congr rfl
  intro j _
  unfold shadowSign
  split <;> simp

noncomputable def shadowFlip {n : ℕ} (M : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  fun a b => shadowTensorSign a * shadowTensorSign b *
    M (shadowBar ∘ b) (shadowBar ∘ a)

noncomputable def shadowFlipColumns {n : ℕ} {κ : Type*}
    (U : Matrix (Fin n → Fin 2) κ ℂ) : Matrix (Fin n → Fin 2) κ ℂ :=
  fun a k => shadowTensorSign a * star (U (shadowBar ∘ a) k)

theorem shadowFlip_mul_conjTranspose {n : ℕ} {κ : Type*} [Fintype κ]
    (U : Matrix (Fin n → Fin 2) κ ℂ) :
    shadowFlip (U * Uᴴ) = shadowFlipColumns U * (shadowFlipColumns U)ᴴ := by
  ext a b
  simp only [shadowFlip, shadowFlipColumns, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Finset.mul_sum, star_mul, star_star, shadowTensorSign_star]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem shadowFlip_tensor {n : ℕ} (M : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    shadowFlip (fun a b => ∏ j, M j (a j) (b j)) =
      (fun a b => ∏ j, shadowFlipLocal (M j) (a j) (b j)) := by
  ext a b
  simp [shadowFlip, shadowTensorSign, shadowFlipLocal, Finset.prod_mul_distrib]

theorem shadowTensorSign_mul_self {n : ℕ} (a : Fin n → Fin 2) :
    shadowTensorSign a * shadowTensorSign a = 1 := by
  unfold shadowTensorSign
  rw [← Finset.prod_mul_distrib]
  simp_rw [shadowSign_mul_self]
  simp

def shadowBarEquiv (n : ℕ) : (Fin n → Fin 2) ≃ (Fin n → Fin 2) where
  toFun a := shadowBar ∘ a
  invFun a := shadowBar ∘ a
  left_inv a := by funext j; exact shadowBar_involution (a j)
  right_inv a := by funext j; exact shadowBar_involution (a j)

theorem shadowFlip_trace_pair {n : ℕ}
    (P Q : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :
    (shadowFlip P * shadowFlip Q).trace = (P * Q).trace := by
  rw [Matrix.trace_mul_comm P Q]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  let e := shadowBarEquiv n
  calc
    _ = ∑ a, ∑ b, Q (e a) (e b) * P (e b) (e a) := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      change
        (shadowTensorSign a * shadowTensorSign b * P (e b) (e a)) *
          (shadowTensorSign b * shadowTensorSign a * Q (e a) (e b)) = _
      calc
        _ = (shadowTensorSign a * shadowTensorSign a) *
              (shadowTensorSign b * shadowTensorSign b) *
              (Q (e a) (e b) * P (e b) (e a)) := by ring
        _ = _ := by simp [shadowTensorSign_mul_self]
    _ = ∑ a, ∑ b, Q (e a) b * P b (e a) := by
      apply Finset.sum_congr rfl
      intro a _
      exact e.sum_comp (fun b => Q (e a) b * P b (e a))
    _ = _ := e.sum_comp (fun a => ∑ b, Q a b * P b a)

theorem shadowGram_trace_nonneg {α β : Type*} [Fintype α] [Fintype β]
    (D : Matrix α β ℂ) : 0 ≤ (D * Dᴴ).trace.re := by
  unfold Matrix.trace
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [show (∑ i : α, ∑ j : β, D i j * star (D i j)).re =
      ∑ i : α, (∑ j : β, D i j * star (D i j)).re by
        exact map_sum Complex.reAddGroupHom _ _]
  apply Finset.sum_nonneg
  intro i _
  rw [show (∑ j : β, D i j * star (D i j)).re =
      ∑ j : β, (D i j * star (D i j)).re by
        exact map_sum Complex.reAddGroupHom _ _]
  apply Finset.sum_nonneg
  intro j _
  have hh (z : ℂ) : (z * star z).re = Complex.normSq z :=
    congrArg Complex.re (Complex.mul_conj z)
  rw [hh]
  exact Complex.normSq_nonneg _

theorem shadowCross_trace_nonneg {n : ℕ} {κ : Type*} [Fintype κ]
    (U : Matrix (Fin n → Fin 2) κ ℂ)
    (E : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :
    0 ≤ ((U * Uᴴ) * E * shadowFlip (U * Uᴴ) * Eᴴ).trace.re := by
  rw [shadowFlip_mul_conjTranspose]
  let V := shadowFlipColumns U
  have h : ((U * Uᴴ) * E * (V * Vᴴ) * Eᴴ).trace =
      ((Uᴴ * E * V) * (Uᴴ * E * V)ᴴ).trace := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc
      _ = (U * (Uᴴ * E * V * Vᴴ * Eᴴ)).trace := by simp only [Matrix.mul_assoc]
      _ = ((Uᴴ * E * V * Vᴴ * Eᴴ) * U).trace := Matrix.trace_mul_comm _ _
      _ = _ := by simp only [Matrix.mul_assoc]
  change 0 ≤ ((U * Uᴴ) * E * (V * Vᴴ) * Eᴴ).trace.re
  rw [h]
  exact shadowGram_trace_nonneg _

theorem shadowFlip_involution {n : ℕ}
    (P : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :
    shadowFlip (shadowFlip P) = P := by
  ext a b
  have hbar (v : Fin n → Fin 2) : shadowBar ∘ (shadowBar ∘ v) = v := by
    funext j; exact shadowBar_involution (v j)
  simp only [shadowFlip, hbar]
  rw [← mul_assoc]
  have hs :
      shadowTensorSign a * shadowTensorSign b *
        (shadowTensorSign (shadowBar ∘ b) * shadowTensorSign (shadowBar ∘ a)) = 1 := by
    unfold shadowTensorSign
    simp only [Function.comp_apply]
    simp_rw [← Finset.prod_mul_distrib]
    have hh (j : Fin n) : shadowSign (a j) * shadowSign (b j) *
        (shadowSign (shadowBar (b j)) * shadowSign (shadowBar (a j))) = 1 := by
      rw [shadowSign_bar, shadowSign_bar]
      calc
        _ = (shadowSign (a j) * shadowSign (a j)) *
            (shadowSign (b j) * shadowSign (b j)) := by ring
        _ = _ := by simp [shadowSign_mul_self]
    simp_rw [hh]
    simp
  rw [hs, one_mul]

theorem shadowFlip_conjTranspose {n : ℕ}
    (P : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :
    shadowFlip Pᴴ = (shadowFlip P)ᴴ := by
  ext a b
  simp only [shadowFlip, Matrix.conjTranspose_apply, star_mul, shadowTensorSign_star]
  ring

theorem shadowFlip_trace_right {n : ℕ}
    (P Q : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :
    (P * shadowFlip Q).trace = (shadowFlip P * Q).trace := by
  have h := shadowFlip_trace_pair P (shadowFlip Q)
  rw [shadowFlip_involution] at h
  exact h.symm

#print axioms shadowFlip_trace_right
#print axioms shadowCross_trace_nonneg
#print axioms shadowFlip_trace_pair
#print axioms shadowFlip_mul_conjTranspose
#print axioms shadowFlip_tensor
#print axioms shadowFlipLocal_trace_sub
end QuantumFormalizations.HammingBound
