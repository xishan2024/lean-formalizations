module

public import QuantumFormalizations.HammingBound.QutritFiniteCore
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-! Bernstein coefficient criteria for polynomial nonnegativity on boxes. -/
namespace QuantumFormalizations.HammingBound
open scoped BigOperators

noncomputable def bernsteinBasis (d i : ℕ) (x : ℝ) : ℝ :=
  (d.choose i:ℝ)*x^i*(1-x)^(d-i)

theorem bernsteinBasis_nonneg (d i : ℕ) (x : ℝ) (hx : 0≤x) (hx' : x≤1) :
    0≤bernsteinBasis d i x := by
  unfold bernsteinBasis
  have hy : 0≤1-x := sub_nonneg.mpr hx'
  positivity

theorem bernstein_monomial_cleared (d k : ℕ) (hk : k≤d) (x : ℝ) :
    (∑ i ∈ Finset.range (d+1), (i.choose k:ℝ)*bernsteinBasis d i x) =
      (d.choose k:ℝ)*x^k := by
  rw [show d+1=k+(d-k+1) by omega,Finset.sum_range_add]
  have hz : (∑ i ∈ Finset.range k, (i.choose k:ℝ)*bernsteinBasis d i x)=0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hi),Nat.cast_zero,zero_mul]
  rw [hz,zero_add]
  have hl (i : ℕ) (hi : i≤d-k) :
      ((k+i).choose k:ℝ)*bernsteinBasis d (k+i) x =
        ((d.choose k:ℝ)*x^k)*(x^i*(1-x)^(d-k-i)*((d-k).choose i:ℝ)) := by
    have h : (d.choose (k+i):ℝ)*((k+i).choose k:ℝ) =
        (d.choose k:ℝ)*((d-k).choose i:ℝ) := by
      have h := Nat.choose_mul (n := d) (k := k+i) (s := k) (show k≤k+i by omega)
      rw [show k+i-k=i by omega] at h
      exact_mod_cast h
    unfold bernsteinBasis
    rw [pow_add,show d-(k+i)=d-k-i by omega]
    calc
      _ = ((d.choose (k+i):ℝ)*((k+i).choose k:ℝ))*x^k*x^i*(1-x)^(d-k-i) := by ring
      _ = _ := by rw [h]; ring
  calc
    _ = ∑ i ∈ Finset.range (d-k+1), ((d.choose k:ℝ)*x^k)*
        (x^i*(1-x)^(d-k-i)*((d-k).choose i:ℝ)) := by
      apply Finset.sum_congr rfl
      intro i hi
      simpa only [Nat.add_comm i k] using hl i (by have h := Finset.mem_range.mp hi; omega)
    _ = _ := by
      rw [←Finset.mul_sum,←add_pow]
      rw [show x+(1-x)=1 by ring,one_pow,mul_one]

theorem bernstein_monomial (d k : ℕ) (hk : k≤d) (x : ℝ) :
    (∑ i ∈ Finset.range (d+1), ((i.choose k:ℝ)/(d.choose k:ℝ))*bernsteinBasis d i x)=x^k := by
  have hpos : 0 < (d.choose k:ℝ) := by exact_mod_cast Nat.choose_pos hk
  apply mul_left_cancel₀ hpos.ne'
  rw [Finset.mul_sum,←bernstein_monomial_cleared d k hk x]
  apply Finset.sum_congr rfl
  intro i _
  field_simp [hpos.ne']

/-- A polynomial with nonnegative Bernstein coefficients is nonnegative on the unit interval. -/
theorem bernstein_polynomial_nonneg (d : ℕ) (a : ℕ → ℝ) (x : ℝ) (hx : 0≤x) (hx' : x≤1)
    (hcert : ∀ i≤d, 0≤∑ k ∈ Finset.range (d+1), a k*((i.choose k:ℝ)/(d.choose k:ℝ))) :
    0≤∑ k ∈ Finset.range (d+1), a k*x^k := by
  have he : (∑ k ∈ Finset.range (d+1), a k*x^k) =
      ∑ i ∈ Finset.range (d+1),
        (∑ k ∈ Finset.range (d+1), a k*((i.choose k:ℝ)/(d.choose k:ℝ)))*
          bernsteinBasis d i x := by
    calc
      _ = ∑ k ∈ Finset.range (d+1), ∑ i ∈ Finset.range (d+1),
          (a k*((i.choose k:ℝ)/(d.choose k:ℝ)))*bernsteinBasis d i x := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [←bernstein_monomial d k (by have h := Finset.mem_range.mp hk; omega) x,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_mul]
  rw [he]
  apply Finset.sum_nonneg
  intro i hi
  exact mul_nonneg (hcert i (by have h := Finset.mem_range.mp hi; omega))
    (bernsteinBasis_nonneg d i x hx hx')

noncomputable def boxIndices (m : ℕ) (d : Fin m → ℕ) : Finset (Fin m → ℕ) :=
  Fintype.piFinset (fun j => Finset.range (d j+1))

noncomputable def tensorBernsteinWeight (m : ℕ) (d i k : Fin m → ℕ) : ℝ :=
  ∏ j, (((i j).choose (k j):ℝ)/((d j).choose (k j):ℝ))

noncomputable def tensorBernsteinBasis (m : ℕ) (d i : Fin m → ℕ) (x : Fin m → ℝ) : ℝ :=
  ∏ j, bernsteinBasis (d j) (i j) (x j)

theorem tensorBernstein_monomial (m : ℕ) (d k : Fin m → ℕ) (x : Fin m → ℝ)
    (hk : k∈boxIndices m d) :
    (∑ i ∈ boxIndices m d, tensorBernsteinWeight m d i k*tensorBernsteinBasis m d i x) =
      ∏ j, (x j)^(k j) := by
  classical
  have hk' (j : Fin m) : k j≤d j :=
    Nat.lt_succ_iff.mp (Finset.mem_range.mp ((Fintype.mem_piFinset.mp hk) j))
  unfold tensorBernsteinWeight tensorBernsteinBasis boxIndices
  simp_rw [←Finset.prod_mul_distrib]
  rw [←Finset.prod_univ_sum (fun j : Fin m => Finset.range (d j+1))
    (fun j v => ((v.choose (k j):ℝ)/((d j).choose (k j):ℝ))*bernsteinBasis (d j) v (x j))]
  exact Finset.prod_congr rfl (fun j _ => bernstein_monomial (d j) (k j) (hk' j) (x j))

/-- Soundness for arbitrary tensor degrees: nonnegative exact coefficient
checks establish positivity on the entire unit cube. -/
theorem tensorBernstein_polynomial_nonneg (m : ℕ) (d : Fin m → ℕ)
    (a : (Fin m → ℕ) → ℝ) (x : Fin m → ℝ) (hx : ∀ j, 0≤x j) (hx' : ∀ j, x j≤1)
    (hcert : ∀ i∈boxIndices m d, 0≤∑ k ∈ boxIndices m d, a k*tensorBernsteinWeight m d i k) :
    0≤∑ k ∈ boxIndices m d, a k*(∏ j, (x j)^(k j)) := by
  classical
  have he : (∑ k ∈ boxIndices m d, a k*(∏ j, (x j)^(k j))) =
      ∑ i ∈ boxIndices m d, (∑ k ∈ boxIndices m d, a k*tensorBernsteinWeight m d i k)*
        tensorBernsteinBasis m d i x := by
    calc
      _ = ∑ k ∈ boxIndices m d, ∑ i ∈ boxIndices m d,
          (a k*tensorBernsteinWeight m d i k)*tensorBernsteinBasis m d i x := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [←tensorBernstein_monomial m d k x hk,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_mul]
  rw [he]
  apply Finset.sum_nonneg
  intro i hi
  apply mul_nonneg (hcert i hi)
  unfold tensorBernsteinBasis
  exact Finset.prod_nonneg (fun j _ => bernsteinBasis_nonneg (d j) (i j) (x j) (hx j) (hx' j))

#print axioms QuantumFormalizations.HammingBound.tensorBernstein_polynomial_nonneg
#print axioms QuantumFormalizations.HammingBound.bernstein_polynomial_nonneg
end QuantumFormalizations.HammingBound
