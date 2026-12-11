module

public import QuantumFormalizations.Werner.ProjectiveMatrices
public import Mathlib.LinearAlgebra.CrossProduct

/-! Bloch coordinates and Pauli projectors in the conventions used for the
two-qubit critical Werner state. -/

@[expose] public section

open scoped Matrix

noncomputable section
open Matrix
open scoped BigOperators Matrix ComplexConjugate ComplexOrder
namespace WernerThreshold

def spin (u : Fin 3 → ℝ) : Local 2 :=
  !![u 2, (u 0:ℂ)-Complex.I*(u 1:ℂ);
     (u 0:ℂ)+Complex.I*(u 1:ℂ), -(u 2:ℂ)]

def blochCoord (A : Local 2) : Fin 3 → ℝ :=
  ![2*(A 0 1).re, -2*(A 0 1).im, (A 0 0).re-(A 1 1).re]

theorem spin_trace (u : Fin 3 → ℝ) : (spin u).trace = 0 := by
  simp [spin, Matrix.trace, Fin.sum_univ_two]

theorem spin_hermitian (u : Fin 3 → ℝ) : (spin u).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spin, Matrix.conjTranspose_apply, Complex.star_def, map_add, map_sub, map_mul, Complex.conj_I] <;> ring

theorem spin_mul (u v : Fin 3 → ℝ) :
    spin u * spin v =
      ((dotProduct u v : ℝ) : ℂ) • (1 : Local 2) + Complex.I • spin (u ⨯₃ v) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spin, Matrix.mul_apply, Matrix.one_apply, dotProduct, Fin.sum_univ_two,
      Fin.sum_univ_three, cross_apply, Complex.ofReal_add, Complex.ofReal_sub,
      Complex.ofReal_mul, Complex.ofReal_neg, Complex.I_mul_I] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

theorem spin_sq (u : Fin 3 → ℝ) (hu : dotProduct u u=1) :
    spin u * spin u=1 := by
  rw [spin_mul, hu, cross_self]
  have h : spin 0 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [spin]
  rw [h]
  simp

theorem spin_trace_state (u : Fin 3 → ℝ) (A : Local 2)
    (hA : A.IsHermitian) : (Matrix.trace (spin u * A)).re = dotProduct u (blochCoord A) := by
  have he : A 1 0 = conj (A 0 1) := by
    have h := congrArg (fun B : Local 2 => B 1 0) hA.eq
    exact h.symm
  simp [Matrix.trace, Matrix.mul_apply, Matrix.vecMul, Fin.sum_univ_two, spin, dotProduct, Fin.sum_univ_three,
    blochCoord, he, Matrix.vecHead, Matrix.vecTail, Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.neg_re,
    Complex.add_im, Complex.mul_im, Complex.sub_im] <;> ring

theorem blochCoord_outer_unit (v : Fin 2 → ℂ) (hv : (∑ i, Complex.normSq (v i))=1) :
    dotProduct (blochCoord (outer v)) (blochCoord (outer v))=1 := by
  simp only [dotProduct, Fin.sum_univ_three, blochCoord, outer, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
  rw [Complex.mul_conj, Complex.mul_conj]
  simp only [Complex.ofReal_re]
  have h : (v 0 * conj (v 1)).re ^ 2 + (v 0 * conj (v 1)).im ^ 2 =
      Complex.normSq (v 0) * Complex.normSq (v 1) := by
    rw [pow_two, pow_two, ← Complex.normSq_apply, Complex.normSq_mul, Complex.normSq_conj]
  rw [Fin.sum_univ_two] at hv
  let r := (v 0 * conj (v 1)).re
  let q := (v 0 * conj (v 1)).im
  let a := Complex.normSq (v 0)
  let b := Complex.normSq (v 1)
  change (2*r)*(2*r) + (-2*q)*(-2*q) + (a-b)*(a-b) = 1
  change r^2 + q^2 = a*b at h
  change a+b=1 at hv
  nlinarith [congrArg (fun t : ℝ => t^2) hv]

def spinEffect (u : Fin 3 → ℝ) (a : Fin 2) : Local 2 :=
  (1/2 : ℂ) • (1 + (if a=0 then (1:ℂ) else -1) • spin u)

theorem spinEffect_sum (u : Fin 3 → ℝ) : (∑ a, spinEffect u a)=1 := by
  ext i j
  simp [spinEffect, Fin.sum_univ_two, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  ring

theorem spinEffect_trace (u : Fin 3 → ℝ) (a : Fin 2) : (spinEffect u a).trace=1 := by
  by_cases h : a=0 <;> simp [spinEffect, h, Matrix.trace_smul, Matrix.trace_add, spin_trace]

theorem spinEffect_hermitian (u : Fin 3 → ℝ) (a : Fin 2) :
    (spinEffect u a).IsHermitian := by
  change (spinEffect u a)ᴴ = _
  by_cases h : a=0 <;> simp [spinEffect, h, Matrix.conjTranspose_smul, spin_hermitian,
    Matrix.IsHermitian.eq, Complex.star_def]

theorem spinEffect_projection (u : Fin 3 → ℝ) (hu : dotProduct u u=1) (a : Fin 2) :
    spinEffect u a * spinEffect u a = spinEffect u a := by
  by_cases h : a=0 <;>
    simp only [spinEffect,h,if_true,if_false, one_smul,neg_smul,
      Matrix.mul_smul, Matrix.smul_mul, add_mul, mul_add, one_mul, mul_one,
      neg_mul,mul_neg,neg_neg,spin_sq u hu] <;>
    ext i j <;> simp [Matrix.smul_apply,Matrix.add_apply,Matrix.neg_apply,smul_eq_mul] <;> ring

theorem spinEffect_posSemidef (u : Fin 3 → ℝ) (hu : dotProduct u u=1) (a : Fin 2) :
    (spinEffect u a).PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self (spinEffect u a)
  rw [(spinEffect_hermitian u a).eq, spinEffect_projection u hu a] at h
  exact h

theorem spinEffect_critical (u : Fin 3 → ℝ) (a : Fin 2) :
    conditional (spinEffect u a) (state 2 (critical 2)) =
      (1/4 : ℂ) • (1 : Local 2) -
        ((if a=0 then (1:ℂ) else -1)/8) • spin u := by
  rw [conditional_critical (by decide : 2≤2), spinEffect_trace]
  ext i j
  by_cases h : a=0 <;>
    simp [spinEffect, h, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul] <;> ring

#print axioms WernerThreshold.spinEffect_posSemidef
#print axioms WernerThreshold.blochCoord_outer_unit
end WernerThreshold
