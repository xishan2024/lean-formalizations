module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace QuantumFormalizations.HammingBound
open Polynomial

private theorem rainsNegComp_coeff (p : ℝ[X]) (i : ℕ) :
    (p.comp (-X)).coeff i = (-1:ℝ)^i * p.coeff i := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [add_comp,coeff_add,hp,hq,mul_add]
  | monomial j c =>
    have hn : (-1:ℝ[X])^j = C ((-1:ℝ)^j) := by simp
    rw [monomial_comp, coeff_C_mul, neg_pow, hn, coeff_C_mul,
      coeff_X_pow, coeff_monomial]
    by_cases h : i = j
    · subst i
      simp
      ring
    · simp [h,Ne.symm h]

theorem rainsAnti_coeff_even (p : ℝ[X]) (h : p.comp (-X) = -p)
    (i : ℕ) (hi : Even i) : p.coeff i = 0 := by
  have hs := congrArg (fun r : ℝ[X] => r.coeff i) h
  change (p.comp (-X)).coeff i = (-p).coeff i at hs
  simp only [rainsNegComp_coeff, coeff_neg, hi.neg_pow, one_pow, one_mul] at hs
  linarith

theorem rainsOneSubX_coeff (n i : ℕ) :
    ((1-X : ℝ[X])^n).coeff i = (-1:ℝ)^i*(n.choose i:ℝ) := by
  have h : ((1+X : ℝ[X])^n).comp (-X)= (1-X)^n := by
    simp [pow_comp,add_comp, sub_eq_add_neg]
  rw [←h,rainsNegComp_coeff,coeff_one_add_X_pow]

open scoped BigOperators

noncomputable def rainsReverse (k : ℕ) (s : ℕ → ℝ) : ℝ[X] :=
  ∑ j ∈ Finset.range (k+1), C (s j) * X^(k-j)

theorem rainsReverse_comp_coeff (k i : ℕ) (hi : i ≤ k) (s : ℕ → ℝ) :
    ((rainsReverse k s).comp (1-X)).coeff i =
      (-1:ℝ)^i * ∑ j ∈ Finset.range (k-i+1), (Nat.choose (k-j) i:ℝ) * s j := by
  classical
  simp only [rainsReverse,sum_comp,mul_comp,C_comp,pow_comp,X_comp,finset_sum_coeff,
    coeff_C_mul,rainsOneSubX_coeff]
  rw [Finset.mul_sum]
  calc
    _ = ∑ j ∈ Finset.range (k-i+1), s j * ((-1:ℝ)^i * ((k-j).choose i:ℝ)) := by
      symm
      apply Finset.sum_subset
      · intro j hj
        exact Finset.mem_range.mpr (by
          have h := Finset.mem_range.mp hj
          omega)
      · intro j hj hn
        have hj' := Finset.mem_range.mp hj
        have hh : k-j < i := by
          have hn' : ¬ j < k-i+1 := fun h => hn (Finset.mem_range.mpr h)
          omega
        rw [Nat.choose_eq_zero_of_lt hh]
        simp
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      ring

theorem rainsExpComp_coeff (k i : ℕ) (hi : i ≤ k) (e : ℕ → ℝ) :
    ((∑ j ∈ Finset.range (k+1), C (e j)*(1-X)^j).comp (1-X)).coeff i = e i := by
  classical
  have hh : (1-X : ℝ[X]).comp (1-X) = X := by simp [sub_comp]
  simp only [sum_comp,mul_comp,C_comp,pow_comp,hh,finset_sum_coeff,
    coeff_C_mul,coeff_X_pow]
  rw [Finset.sum_eq_single i]
  · simp
  · intro b hb hbi
    simp [Ne.symm hbi,hbi]
  · intro hx
    exact False.elim (hx (Finset.mem_range.mpr (by omega)))

theorem rainsShadow_equality_of_forms (k i : ℕ) (hi : i ≤ k) (s e : ℕ → ℝ)
    (h : rainsReverse k s = ∑ j ∈ Finset.range (k+1), C (e j)*(1-X)^j) :
    e i = (-1:ℝ)^i * ∑ j ∈ Finset.range (k-i+1), (Nat.choose (k-j) i:ℝ)*s j := by
  have hh := congrArg (fun F : ℝ[X] => (F.comp (1-X)).coeff i) h
  change ((rainsReverse k s).comp (1-X)).coeff i =
    ((∑ j ∈ Finset.range (k+1), C (e j)*(1-X)^j).comp (1-X)).coeff i at hh
  rw [rainsReverse_comp_coeff k i hi, rainsExpComp_coeff k i hi] at hh
  exact hh.symm

#print axioms rainsShadow_equality_of_forms
#print axioms rainsReverse_comp_coeff
#print axioms rainsExpComp_coeff
#print axioms rainsAnti_coeff_even
#print axioms rainsOneSubX_coeff
end QuantumFormalizations.HammingBound
