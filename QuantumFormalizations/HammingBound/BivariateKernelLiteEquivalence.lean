module

public import QuantumFormalizations.HammingBound.BivariateKernelLite
public import QuantumFormalizations.HammingBound.BernsteinRational
public import QuantumFormalizations.HammingBound.BernsteinTensorInteger

@[expose] public section
namespace QuantumFormalizations.HammingBound
open scoped BigOperators

private theorem bivariate_lite_factorial (n : ℕ) :
    HammingKernelLite.bivariateIntegerFact n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [HammingKernelLite.bivariateIntegerFact, Nat.factorial_succ, ih]

private theorem bivariate_lite_choose (n k : ℕ) :
    HammingKernelLite.fastChoose n k = fastChoose n k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [HammingKernelLite.fastChoose, fastChoose, ih]

private theorem bivariate_lite_range (f : ℕ → ℤ) (n : ℕ) :
    HammingKernelLite.bivariateIntegerSum f n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [HammingKernelLite.bivariateIntegerSum]
  | succ n ih => simp only [HammingKernelLite.bivariateIntegerSum, Finset.sum_range_succ, ih]

private theorem bivariate_weight_cast (d i k : ℕ) (h : k ≤ d) :
    (HammingKernelLite.bivariateIntegerWeight d i k : ℝ) =
      (d.factorial : ℝ) * (bernsteinRatWeight d i k : ℝ) := by
  unfold HammingKernelLite.bivariateIntegerWeight
  rw [bivariate_lite_choose, bivariate_lite_factorial, bivariate_lite_factorial,
    bernsteinRatWeight_cast]
  exact bernsteinIntWeight_cast d i k h

theorem checkBivariateControls_of_integer_rows (d e : ℕ) (a : ℕ → ℕ → ℤ)
    (h : ∀ i ≤ d, HammingKernelLite.bivariateIntegerRowCheck d e a i = true) :
    checkBivariateControls d e (fun i j => (a i j : ℚ)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  specialize h i (Nat.le_of_lt_succ (List.mem_range.mp hi))
  apply List.all_eq_true.mpr
  intro j hj
  have h' := List.all_eq_true.mp h j hj
  rw [decide_eq_true_eq] at h' ⊢
  have hcast : (0 : ℝ) ≤ (HammingKernelLite.bivariateIntegerValue d e a i j : ℝ) := by exact_mod_cast h'
  have hf : 0 < (d.factorial : ℝ) * (e.factorial : ℝ) := by positivity
  have he : (HammingKernelLite.bivariateIntegerValue d e a i j : ℝ) =
      (d.factorial : ℝ) * (e.factorial : ℝ) *
        (bivariateControls d e (fun k l => (a k l : ℚ)) i j : ℝ) := by
    unfold HammingKernelLite.bivariateIntegerValue bivariateControls
    simp_rw [bivariate_lite_range, Int.cast_sum, Rat.cast_sum, Int.cast_mul, Rat.cast_mul,
      Rat.cast_intCast, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    apply Finset.sum_congr rfl
    intro l hl
    rw [bivariate_weight_cast d i k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)),
      bivariate_weight_cast e j l (Nat.le_of_lt_succ (Finset.mem_range.mp hl))]
    ring
  rw [he] at hcast
  have hn := nonneg_of_mul_nonneg_right hcast hf
  exact_mod_cast hn

#print axioms checkBivariateControls_of_integer_rows
end QuantumFormalizations.HammingBound
