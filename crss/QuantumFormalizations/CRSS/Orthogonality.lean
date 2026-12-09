import QuantumFormalizations.CRSS.Krawtchouk
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.Ring

open scoped BigOperators
open Polynomial

namespace QuantumFormalizations.CRSS

set_option maxHeartbeats 0
set_option maxRecDepth 4096

/-- Hamming sphere size for the quaternary alphabet. -/
def volume (n j : Nat) : Int := 3^j * (n.choose j : Int)

private noncomputable def kg (n i : Nat) : Polynomial Int :=
  ((1+3*X : Polynomial Int)^(n-i))*((1-X)^i)

private theorem kg_coeff (n j i : Nat) : (kg n i).coeff j = kraw n j i :=
  (kraw_generating n j i).symm

private abbrev YPoly := Polynomial (Polynomial Int)
private noncomputable def X1 : YPoly := C X
private noncomputable def X2 : YPoly := X

private noncomputable def generatingKernel (n : Nat) : YPoly :=
  ∑ i ∈ Finset.range (n+1),
    C (C (volume n i) * kg n i) * (kg n i).map C

private theorem kernel_formula (n : Nat) :
    generatingKernel n = (4 + (12*X1)*X2)^n := by
  let A : YPoly := (1+3*X1)*(1+3*X2)
  let B : YPoly := (1-X1)*(1-X2)
  have hab : A + 3*B = 4+(12*X1)*X2 := by
    unfold A B
    ring
  rw [← hab]
  unfold generatingKernel
  rw [add_pow]
  conv_rhs => rw [← Finset.sum_range_reflect (fun m => A^m * (3*B)^(n-m) * (n.choose m : YPoly)) (n+1)]
  apply Finset.sum_congr rfl
  intro i hi
  have hle : i ≤ n := by simpa [Nat.lt_succ_iff] using Finset.mem_range.mp hi
  have hrefl : n+1-1-i = n-i := by omega
  have hsub : n-(n-i) = i := by omega
  rw [hrefl, hsub, Nat.choose_symm hle]
  simp only [volume, kg, X1, X2, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_ofNat,
    Polynomial.map_X, Polynomial.map_C, C_eq_natCast, C_eq_intCast]
  unfold A B
  simp only [X1, X2, mul_pow]
  push_cast
  have h3a : C (3 : Int) = (3 : Polynomial Int) := C_eq_natCast 3
  have h3b : C (3 : Polynomial Int) = (3 : YPoly) := C_eq_natCast 3
  simp only [C_mul, C_pow, C_sub, C_add, C_1, h3a, h3b, C_eq_intCast, C_eq_natCast]
  ring

private theorem kernel_coeff_left (n j : Nat) :
    ((generatingKernel n).coeff j).coeff j =
      ∑ i ∈ Finset.range (n+1), volume n i * (kraw n j i)^2 := by
  unfold generatingKernel
  simp only [finset_sum_coeff, coeff_C_mul, coeff_map]
  apply Finset.sum_congr rfl
  intro i _
  rw [kg_coeff, coeff_mul_C, coeff_C_mul, kg_coeff]
  ring

private theorem kernel_coeff_right (n j : Nat) (hj : j ≤ n) :
    (((4+(12*X1)*X2)^n : YPoly).coeff j).coeff j = 4^n * volume n j := by
  let A : YPoly := C (4 : Polynomial Int)
  let B : YPoly := C ((12 : Polynomial Int)*X)*X
  have hL : (4 : YPoly) + (12*X1)*X2 = A + B := by
    have h4 : C (4 : Polynomial Int) = (4 : YPoly) := C_eq_natCast 4
    have h12 : C (12 : Polynomial Int) = (12 : YPoly) := C_eq_natCast 12
    simp [A, B, X1, X2, h4,h12]
  have hpow : (A+B)^n = ∑ i ∈ Finset.range (n+1),
      C (C (4^(n-i)*12^i*(n.choose i : Int)) * X^i) * X^i := by
    rw [add_pow]
    conv_lhs => rw [← Finset.sum_range_reflect (fun m => A^m * B^(n-m) * (n.choose m : YPoly)) (n+1)]
    apply Finset.sum_congr rfl
    intro i hi
    have hle : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have h' : n+1-1-i = n-i := by omega
    have hsub : n-(n-i) = i := by omega
    rw [h', hsub, Nat.choose_symm hle]
    simp only [A,B, mul_pow, map_mul, map_pow]
    push_cast
    have h4a : C (4 : Int) = (4 : Polynomial Int) := C_eq_natCast 4
    have h12a : C (12 : Int) = (12 : Polynomial Int) := C_eq_natCast 12
    simp only [C_eq_natCast, C_eq_intCast, h4a, h12a]
    ring
  rw [hL, hpow]
  simp only [finset_sum_coeff]
  rw [Finset.sum_eq_single j]
  · simp only [coeff_C_mul_X_pow, if_pos rfl, eq_self, if_true, volume]
    have h4 : (4 : Int)^n = 4^(n-j)*4^j := by
      rw [← pow_add, Nat.sub_add_cancel hj]
    rw [h4, show (12 : Int)^j = 4^j*3^j by rw [← mul_pow]; norm_num]
    ring
  · intro i hi hn
    simp only [coeff_C_mul_X_pow, if_neg (Ne.symm hn), coeff_zero]
  · intro hj'
    exact False.elim (hj' (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))

/-- Exact weighted Krawtchouk self-orthogonality, for arbitrary lengths. -/
theorem weighted_orthogonality (n j : Nat) (hj : j ≤ n) :
    (∑ i ∈ Finset.range (n+1), volume n i * (kraw n j i)^2) =
      4^n * volume n j := by
  rw [← kernel_coeff_left, kernel_formula, kernel_coeff_right n j hj]


/-- The zeroth input column is the vector of Hamming sphere volumes. -/
theorem kraw_volume (n j : Nat) (hj : j ≤ n) : kraw n j 0 = volume n j := by
  rw [kraw_generating, Nat.sub_zero, pow_zero, mul_one]
  have hp : (1+3*X : Polynomial Int)^n =
    ∑ i ∈ Finset.range (n+1), C (volume n i) * X^i := by
    rw [add_comm, add_pow]
    apply Finset.sum_congr rfl
    intro i _
    simp only [one_pow,mul_one,mul_pow,volume,C_mul,C_pow,C_eq_natCast,C_eq_intCast]
    rw [show C (3 : Int) = (3 : Polynomial Int) from C_eq_natCast 3]
    ring
  rw [hp, finset_sum_coeff, Finset.sum_eq_single j]
  · simp only [coeff_C_mul_X_pow, if_pos rfl,if_true]
  · intro i _ hi
    simp only [coeff_C_mul_X_pow, if_neg (Ne.symm hi)]
  · intro h
    exact False.elim (h (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))

end QuantumFormalizations.CRSS
