module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

namespace QuantumFormalizations.HammingBound

open Matrix
open scoped Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Taking the trace on an idempotent range does not change the one-sided
compression trace. -/
theorem trace_compression_eq (P E : Matrix ι ι ℂ) (hP : P*P=P) :
    (P*E*P).trace = (P*E).trace := by
  rw [Matrix.trace_mul_comm (P*E) P,←Matrix.mul_assoc,hP]

/-- The pointwise equality of the unnormalized error contributions
below the distance, assuming the exact Knill–Laflamme compression for
the single error presented. No nondegeneracy is required. -/
theorem projector_trace_eq_of_KL (P E : Matrix ι ι ℂ) (lam : ℂ)
    (hP : P*P=P) (hH : Pᴴ=P) (hKL : P*E*P=lam • P) :
    (P*E).trace * star (P*E).trace = P.trace * (P*E*P*Eᴴ).trace := by
  have ht : (P*E).trace=lam*P.trace := by
    rw [←trace_compression_eq P E hP,hKL,Matrix.trace_smul,smul_eq_mul]
  have hd : (P*Eᴴ).trace=star (P*E).trace := by
    rw [←Matrix.trace_conjTranspose,Matrix.conjTranspose_mul,hH,Matrix.trace_mul_comm]
  rw [hKL,Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul,hd]
  calc
    _ = (lam * P.trace) * star (P * E).trace := by rw [←ht]
    _ = _ := by ring

theorem trace_adjoint_mul_eq_star (P E : Matrix ι ι ℂ) (hH : Pᴴ=P) :
    (P*Eᴴ).trace=star (P*E).trace := by
  rw [←Matrix.trace_conjTranspose,Matrix.conjTranspose_mul,hH,Matrix.trace_mul_comm]

open scoped BigOperators

theorem compression_trace_cs (M : Matrix ι ι ℂ) :
    Complex.normSq M.trace ≤ (Fintype.card ι:ℝ)*(M*Mᴴ).trace.re := by
  classical
  have res (f : ι → ℂ) : (∑ i, f i).re=∑ i, (f i).re :=
    map_sum Complex.reAddGroupHom f Finset.univ
  have ims (f : ι → ℂ) : (∑ i, f i).im=∑ i, (f i).im :=
    map_sum Complex.imAddGroupHom f Finset.univ
  have he : ((M*Mᴴ).trace).re=∑ i, ∑ j, Complex.normSq (M i j) := by
    unfold Matrix.trace
    simp only [Matrix.diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply]
    have hm (z : ℂ) : (z*star z).re=Complex.normSq z :=
      congrArg Complex.re (Complex.mul_conj z)
    simp only [res,hm]
  have hr : M.trace.re = ∑ i, (M i i).re := by
    unfold Matrix.trace
    simp only [Matrix.diag_apply,res]
  have hi : M.trace.im = ∑ i, (M i i).im := by
    unfold Matrix.trace
    simp only [Matrix.diag_apply,ims]
  have hr' := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1:ℝ)) (fun i => (M i i).re)
  have hi' := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1:ℝ)) (fun i => (M i i).im)
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at hr' hi'
  rw [Complex.normSq_apply,hr,hi,he,←sq,←sq]
  refine (add_le_add hr' hi').trans ?_
  rw [←mul_add,←Finset.sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro i _
  rw [sq,sq,←Complex.normSq_apply]
  exact Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (M i j)) (Finset.mem_univ i)

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

theorem trace_projector_of_isometry (U : Matrix ι κ ℂ) (hu : Uᴴ*U=1) :
    (U*Uᴴ).trace=(Fintype.card κ:ℂ) := by
  rw [Matrix.trace_mul_comm,hu,Matrix.trace_one]

theorem isometric_compression_trace (U : Matrix ι κ ℂ) (E : Matrix ι ι ℂ) :
    (U*Uᴴ*E).trace=(Uᴴ*E*U).trace := by
  rw [Matrix.mul_assoc,Matrix.trace_mul_comm]

theorem isometric_compression_trace_square (U : Matrix ι κ ℂ) (E : Matrix ι ι ℂ) :
    let P := U*Uᴴ
    (P*E*P*Eᴴ).trace=((Uᴴ*E*U)*(Uᴴ*E*U)ᴴ).trace := by
  dsimp
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]
  calc
    _ = (U*(Uᴴ*E*U*Uᴴ*Eᴴ)).trace := by simp only [Matrix.mul_assoc]
    _ = ((Uᴴ*E*U*Uᴴ*Eᴴ)*U).trace := Matrix.trace_mul_comm _ _
    _ = _ := by simp only [Matrix.mul_assoc]

/-- Exact raw A/B inequality for a single error with a code specified by
an orthonormal frame. It is independent of the choice of Weyl spectrum. -/
theorem exact_projector_error_bound (U : Matrix ι κ ℂ) (E : Matrix ι ι ℂ) :
    let P := U*Uᴴ
    Complex.normSq (P*E).trace ≤ (Fintype.card κ:ℝ)*(P*E*P*Eᴴ).trace.re := by
  dsimp
  rw [isometric_compression_trace_square,isometric_compression_trace]
  exact compression_trace_cs _

#print axioms QuantumFormalizations.HammingBound.exact_projector_error_bound
#print axioms QuantumFormalizations.HammingBound.projector_trace_eq_of_KL
end QuantumFormalizations.HammingBound
