module

public import QuantumFormalizations.HammingBound.DegreeRecurrence
public import QuantumFormalizations.HammingBound.HighAlphabetPositive
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Tactic

@[expose] public section

namespace QuantumFormalizations.HammingBound

open Polynomial
open scoped Polynomial

noncomputable def maskGenPoly (k : ℕ) : List Bool → ℤ[X]
  | [] => 1
  | b::xs => (1+C (nonzeroWeight k b)*X)*maskGenPoly k xs

theorem maskGenPoly_append (k : ℕ) (a b : List Bool) :
    maskGenPoly k (a++b)=maskGenPoly k a*maskGenPoly k b := by
  induction a with
  | nil => simp [maskGenPoly]
  | cons u us ih => simp [maskGenPoly,ih,mul_assoc]

theorem maskGenPoly_replicate (k n : ℕ) (b : Bool) :
    maskGenPoly k (List.replicate n b)=(1+C (nonzeroWeight k b)*X)^n := by
  induction n with
  | zero => simp [maskGenPoly]
  | succ n ih => rw [List.replicate_succ,maskGenPoly,ih,pow_succ']

theorem maskGenPoly_coeff (k : ℕ) (xs : List Bool) (i : ℕ) :
    (maskGenPoly k xs).coeff i=shellResponse k xs (i:ℤ) := by
  induction xs generalizing i with
  | nil => simp [maskGenPoly,shellResponse_nil,Polynomial.coeff_one]
  | cons b xs ih =>
    rw [maskGenPoly,shellResponse_cons,add_mul,one_mul,mul_assoc,coeff_add,coeff_C_mul,ih]
    cases i with
    | zero =>
      rw [coeff_X_mul_zero]
      have hz : shellResponse k xs (-1)=0 := shellResponse_neg _ _ _ (by norm_num)
      simpa [hz]
    | succ i =>
      rw [coeff_X_mul,ih,show ((i+1:ℕ):ℤ)-1=(i:ℤ) by omega]

theorem krawtchouk_generating_coeff (k n s i : ℕ) :
    (((1-X)^s)*((1+C (((k:ℤ)+1))*X)^(n-s)) : ℤ[X]).coeff i =
      krawtchoukAt k n s (i:ℤ) := by
  have h := maskGenPoly_coeff k (distanceMask n s) i
  unfold distanceMask at h
  rw [maskGenPoly_append,maskGenPoly_replicate,maskGenPoly_replicate] at h
  have he : (1+C (nonzeroWeight k true)*X:ℤ[X])=1-X := by simp [nonzeroWeight]; ring
  rw [he] at h
  simpa [nonzeroWeight,krawtchoukAt,lloydAt,shellResponse,distanceMask] using h

#print axioms QuantumFormalizations.HammingBound.krawtchouk_generating_coeff
end QuantumFormalizations.HammingBound
