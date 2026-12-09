import QuantumFormalizations.CRSS.Volume
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.FieldSimp

open Polynomial
open scoped BigOperators
namespace QuantumFormalizations.CRSS
set_option maxHeartbeats 0

private theorem alternatingPow (j : Nat) : (-1:Int)^j = paritySign j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ,ih]
    unfold paritySign
    by_cases h : j%2=0
    · have hh : (j+1)%2≠0 := by omega
      simp [h,hh]
    · have hh : (j+1)%2=0 := by omega
      simp [h,hh]

private theorem coeff_one_sub_X_pow (n j : Nat) (hj : j≤n) :
    (((1-X):Polynomial Int)^n).coeff j = paritySign j*(n.choose j : Int) := by
  have hp : (((1-X):Polynomial Int)^n) = ∑ i ∈ Finset.range (n+1),
      C ((-1:Int)^i*(n.choose i : Int))*X^i := by
    rw [sub_eq_add_neg,add_comm,add_pow]
    apply Finset.sum_congr rfl
    intro i _
    simp only [one_pow,mul_one, C_mul, C_pow, C_eq_intCast, C_eq_natCast]
    have hX : (-X : Polynomial Int)^i = (-1)^i*X^i := by
      rw [←mul_pow,neg_one_mul]
    rw [hX]
    rw [show C (-1 : Int) = (-1 : Polynomial Int) by simp]
    ring
  rw [hp,finset_sum_coeff,Finset.sum_eq_single j]
  · simp only [coeff_C_mul_X_pow, if_pos rfl,if_true,alternatingPow]
  · intro i _ hi
    simp only [coeff_C_mul_X_pow,if_neg (Ne.symm hi)]
  · exact fun h => False.elim (h (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))

theorem kraw_last_column {n j : Nat} (hj : j≤n) :
    kraw n j n = paritySign j*(n.choose j : Int) := by
  rw [kraw_generating,Nat.sub_self,pow_zero,one_mul,coeff_one_sub_X_pow n j hj]

theorem kraw_penultimate_column (m j : Nat) (hj : j≤m+1) :
    ((m+1 : Nat):Int)*kraw (m+1) j m =
      paritySign j*(((m+1 : Nat):Int)-4*(j:Int))*((m+1).choose j : Int) := by
  rw [kraw_generating,show m+1-m=1 by omega,pow_one]
  have hpoly : (1+3*X : Polynomial Int)*(1-X)^m =
      (1-X)^(m+1) + (4*((1-X)^m))*X := by
    rw [pow_succ]
    ring
  rw [hpoly,coeff_add,coeff_one_sub_X_pow (m+1) j hj]
  cases j with
  | zero => simp [paritySign]
  | succ j =>
    have hj' : j≤m := Nat.le_of_succ_le_succ hj
    rw [coeff_mul_X,show (4 : Polynomial Int) = C 4 from (C_eq_natCast 4).symm,
      coeff_C_mul,coeff_one_sub_X_pow m j hj']
    have hchoose : ((m+1 : Nat):Int)*(m.choose j : Int) =
        ((m+1).choose (j+1) : Int)*((j+1 : Nat):Int) := by
      exact_mod_cast Nat.succ_mul_choose_eq m j
    have hp : paritySign (j+1) = -paritySign j := by
      rw [←alternatingPow,←alternatingPow,pow_succ]
      ring
    rw [hp]
    nlinarith only [congrArg (fun c : Int => 4*paritySign j*c) hchoose]

/-- Both edge columns are at most one eighty-first of the leading column
in absolute value in the high rows used for distance four. -/
theorem kraw_edge_high (n j : Nat) (hn : 512≤n) (hj : 4≤j) (hjn : j≤n) :
    |(kraw n j n : ℝ)| ≤ vol n j/81 ∧
    |(kraw n j (n-1) : ℝ)| ≤ vol n j/81 := by
  have hc : 0 ≤ (n.choose j : ℝ) := by positivity
  have hnR : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hp : |(paritySign j : ℝ)| = 1 := by unfold paritySign; split <;> norm_num
  have hvr : vol n j = (3:ℝ)^j*(n.choose j : ℝ) := by
    unfold vol volume
    push_cast
    rfl
  have hpow : (81:ℝ)≤3^j := by
    have h := pow_le_pow_right₀ (show (1:ℝ)≤3 by norm_num) hj
    norm_num at h
    exact h
  constructor
  · have h : (kraw n j n : ℝ) = (paritySign j : ℝ)*(n.choose j : ℝ) :=
      by exact_mod_cast kraw_last_column hjn
    rw [h,abs_mul,hp,one_mul,abs_of_nonneg hc,hvr]
    exact (le_div_iff₀ (by norm_num : (0:ℝ)<81)).mpr
      (by simpa [mul_comm] using mul_le_mul_of_nonneg_right hpow hc)
  · let m := n-1
    have hm : m+1=n := by dsimp [m]; omega
    have hI := kraw_penultimate_column m j (by rwa [hm])
    rw [hm] at hI
    have hR : (n:ℝ)*(kraw n j (n-1) : ℝ) =
        (paritySign j : ℝ)*((n:ℝ)-4*(j:ℝ))*(n.choose j : ℝ) := by
      exact_mod_cast hI
    have hM := congrArg abs hR
    simp only [abs_mul, abs_of_nonneg hnR.le, hp, one_mul, abs_of_nonneg hc] at hM
    have hjR : (j:ℝ)≤n := by exact_mod_cast hjn
    have hj0 : (0:ℝ)≤j := by positivity
    by_cases h : 2*j≤n
    · have h2 : 2*(j:ℝ)≤n := by exact_mod_cast h
      have hB : |(n:ℝ)-4*j| ≤ n := abs_le.mpr ⟨by linarith only [h2],by linarith only [hj0]⟩
      have hC : |(kraw n j (n-1) : ℝ)| ≤ (n.choose j : ℝ) := by
        apply (mul_le_mul_left hnR).mp
        rw [hM]
        exact mul_le_mul_of_nonneg_right hB hc
      apply hC.trans
      rw [hvr]
      exact (le_div_iff₀ (by norm_num : (0:ℝ)<81)).mpr
        (by simpa [mul_comm] using mul_le_mul_of_nonneg_right hpow hc)
    · have hB : |(n:ℝ)-4*j| ≤ 3*n := abs_le.mpr ⟨by linarith only [hjR],by linarith only [hj0,hnR]⟩
      have hC : |(kraw n j (n-1) : ℝ)| ≤ 3*(n.choose j : ℝ) := by
        apply (mul_le_mul_left hnR).mp
        rw [hM]
        exact (mul_le_mul_of_nonneg_right hB hc).trans_eq (by ring)
      have hj5 : 5≤j := by omega
      have hpow2 := pow_le_pow_right₀ (show (1:ℝ)≤3 by norm_num) hj5
      have hpow3 : (243:ℝ)≤3^j := by norm_num at hpow2 ⊢; exact hpow2
      apply hC.trans
      rw [hvr]
      apply (le_div_iff₀ (by norm_num : (0:ℝ)<81)).mpr
      convert mul_le_mul_of_nonneg_right hpow3 hc using 1 <;> ring

end QuantumFormalizations.CRSS
