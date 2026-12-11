module

public import QuantumFormalizations.HammingBound.BernsteinCertificate
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Rat.BigOperators

@[expose] public section

/-! Exact rational tests, with a kernel proof that they imply real box positivity. -/
namespace QuantumFormalizations.HammingBound
open scoped BigOperators

def bernsteinRatWeight (d i k : ℕ) : ℚ :=
  (fastChoose i k:ℚ)/(fastChoose d k:ℚ)

theorem bernsteinRatWeight_cast (d i k : ℕ) :
    (bernsteinRatWeight d i k:ℝ)=(i.choose k:ℝ)/(d.choose k:ℝ) := by
  simp [bernsteinRatWeight,fastChoose_eq,Rat.cast_div]

def bivariateControls (d e : ℕ) (a : ℕ → ℕ → ℚ) (i j : ℕ) : ℚ :=
  ∑ k ∈ Finset.range (d+1), ∑ l ∈ Finset.range (e+1),
    a k l*bernsteinRatWeight d i k*bernsteinRatWeight e j l

def checkBivariateControls (d e : ℕ) (a : ℕ → ℕ → ℚ) : Bool :=
  (List.range (d+1)).all (fun i =>
    (List.range (e+1)).all (fun j => decide (0≤bivariateControls d e a i j)))

theorem bivariate_controls_real_nonneg (d e : ℕ) (a : ℕ → ℕ → ℚ)
    (hc : checkBivariateControls d e a = true) (i j : ℕ) (hi : i≤d) (hj : j≤e) :
    0≤∑ k ∈ Finset.range (d+1), ∑ l ∈ Finset.range (e+1),
      (a k l:ℝ)*((i.choose k:ℝ)/(d.choose k:ℝ))*((j.choose l:ℝ)/(e.choose l:ℝ)) := by
  have h := List.all_eq_true.mp hc i (List.mem_range.mpr (by omega))
  have h' := List.all_eq_true.mp h j (List.mem_range.mpr (by omega))
  rw [decide_eq_true_eq] at h'
  have hcast : (0:ℝ)≤(bivariateControls d e a i j:ℝ) := by exact_mod_cast h'
  unfold bivariateControls at hcast
  simpa only [Rat.cast_sum,Rat.cast_mul,bernsteinRatWeight_cast] using hcast

theorem bivariate_bernstein_nonneg (d e : ℕ) (a : ℕ → ℕ → ℚ)
    (hc : checkBivariateControls d e a = true) (x y : ℝ)
    (hx : 0≤x) (hx' : x≤1) (hy : 0≤y) (hy' : y≤1) :
    0≤∑ k ∈ Finset.range (d+1), ∑ l ∈ Finset.range (e+1), (a k l:ℝ)*x^k*y^l := by
  let b (k : ℕ) : ℝ := ∑ l ∈ Finset.range (e+1), (a k l:ℝ)*y^l
  have houter : ∀ i≤d, 0≤∑ k ∈ Finset.range (d+1), b k*((i.choose k:ℝ)/(d.choose k:ℝ)) := by
    intro i hi
    let ci (l : ℕ) : ℝ :=
      ∑ k ∈ Finset.range (d+1), (a k l:ℝ)*((i.choose k:ℝ)/(d.choose k:ℝ))
    have hinner : ∀ j≤e, 0≤∑ l ∈ Finset.range (e+1), ci l*((j.choose l:ℝ)/(e.choose l:ℝ)) := by
      intro j hj
      unfold ci
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      exact bivariate_controls_real_nonneg d e a hc i j hi hj
    have h := bernstein_polynomial_nonneg e ci y hy hy' hinner
    unfold b ci at *
    simp_rw [Finset.sum_mul] at h ⊢
    rw [Finset.sum_comm] at h
    convert h using 1
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    ring
  have h := bernstein_polynomial_nonneg d b x hx hx' houter
  unfold b at h
  simp_rw [Finset.sum_mul] at h
  convert h using 1
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

#print axioms QuantumFormalizations.HammingBound.bivariate_bernstein_nonneg
end QuantumFormalizations.HammingBound
