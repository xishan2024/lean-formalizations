module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Topology.Algebra.InfiniteSum.Module
public import Mathlib.Tactic

/-! Renewal algebra for the critical Werner-state LHS construction,
arXiv:2612.03902v1, equations (7) and (8). The Gaussian one-step
law is intentionally not assumed to be proved here. -/

@[expose] public section

noncomputable section


namespace WernerThreshold

open scoped BigOperators Topology
open Filter

section
variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Finite unwinding of the renewal decomposition. The last term is the surviving tail. -/
theorem renewal_unwind (T : Module.End ℝ E) (q : ℝ) (seed g : E)
    (fixed : g = (1-q) • seed + q • T g) (n : ℕ) :
    (∑ k ∈ Finset.range n, ((1-q)*q^k) • ((T^k) seed)) +
      q^n • ((T^n) g) = g := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_assoc]
    have hpow : (T^(n+1)) g = (T^n) (T g) := by
      rw [pow_succ, Module.End.mul_apply]
    rw [hpow]
    refine Eq.trans ?_ ih
    congr 1
    rw [← map_smul, ← map_smul, ← map_add]
    rw [show (1-q)*q^n = q^n*(1-q) by ring, pow_succ]
    simp only [← smul_smul, ← smul_add, ← fixed, map_smul]

end

section
variable {E F : Type*} [AddCommMonoid F] [Module ℝ F]

/-- Fixed moment increment accumulates linearly at a fixed number of updates. -/
theorem nth_update_moment (T : E → E) (moment : E → F) (inc : F)
    (h : ∀ z, moment (T z) = moment z + inc) (n : ℕ) (z : E) :
    moment ((T^[n]) z) = moment z + (n : ℝ) • inc := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', h, ih, Nat.cast_succ, add_smul, one_smul, add_assoc]

end

theorem geometric_stop_probability_sum {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) :
    (∑' n : ℕ, (1-q)*q^n) = 1 := by
  rw [tsum_mul_left, tsum_geometric_of_lt_one hq hq']
  exact mul_inv_cancel₀ (sub_ne_zero.mpr hq'.ne.symm)

theorem geometric_stop_count_mean {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) :
    (∑' n : ℕ, (1-q)*(n : ℝ)*q^n) = q / (1-q) := by
  have hnorm : ‖q‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg hq] using hq'
  simp_rw [mul_assoc]
  rw [tsum_mul_left, tsum_coe_mul_geometric_of_norm_lt_one hnorm]
  have hn : 1-q ≠ 0 := sub_ne_zero.mpr hq'.ne.symm
  field_simp <;> ring

section
variable {E F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Averaging the fixed-increment moments over the exact geometric stopping law. -/
theorem geometric_update_moment (T : E → E) (moment : E → F) (inc : F)
    (step : ∀ z, moment (T z) = moment z + inc) (z : E)
    {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) :
    HasSum (fun n : ℕ => ((1-q)*q^n) • moment ((T^[n]) z))
      (moment z + (q / (1-q)) • inc) := by
  have hn : ‖q‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg hq] using hq'
  have hmass : HasSum (fun n : ℕ => (1-q)*q^n) 1 := by
    convert ((summable_geometric_of_lt_one hq hq').mul_left (1-q)).hasSum using 1
    exact (geometric_stop_probability_sum hq hq').symm
  have hmean : HasSum (fun n : ℕ => (1-q)*(n : ℝ)*q^n) (q / (1-q)) := by
    rw [← geometric_stop_count_mean hq hq']
    simp_rw [mul_assoc]
    exact ((hasSum_coe_mul_geometric_of_norm_lt_one hn).summable.mul_left (1-q)).hasSum
  convert (hmass.smul_const (moment z)).add (hmean.smul_const inc) using 1
  · ext n
    rw [nth_update_moment T moment inc step, smul_add, smul_smul]
    congr 2
    ring
  · rw [one_smul]

/-- The attained matrix-moment identity, once the stated one-step and seed
moments have been shown. No weak convergence or Gaussian invariance is used. -/
theorem stopped_matrix_moment (T : E → E) (moment : E → F) (initial Id R P : F)
    (z : E) {h : ℝ} (hh : 0 < h)
    (step : ∀ x, moment (T x) = moment x + h • R)
    (seed : moment z = initial)
    (seedMoment : initial = Id - (h / (Real.exp h - 1)) • P) :
    HasSum (fun n : ℕ => ((1-Real.exp (-h))*(Real.exp (-h))^n) • moment ((T^[n]) z))
      (Id + (h / (Real.exp h - 1)) • (R - P)) := by
  have hExp : 1 < Real.exp h := by simpa using (Real.exp_lt_exp.mpr hh)
  have hq' : Real.exp (-h) < 1 := by
    simpa using (Real.exp_lt_exp.mpr (neg_neg_of_pos hh))
  have hsc : (Real.exp (-h) / (1-Real.exp (-h)))*h = h/(Real.exp h-1) := by
    have h0 : Real.exp h ≠ 0 := Real.exp_ne_zero _
    have h1 : Real.exp h - 1 ≠ 0 := sub_ne_zero.mpr hExp.ne.symm
    rw [Real.exp_neg]
    rw [inv_eq_one_div]
    field_simp
  have hs := geometric_update_moment T moment (h • R) step z (Real.exp_pos _).le hq'
  rw [seed, seedMoment, smul_smul, hsc] at hs
  convert hs using 1
  rw [smul_sub]
  abel

end

/-- The geometric moment factor in (8) tends to one as the step size tends to zero. -/
theorem step_factor_tendsto :
    Tendsto (fun h : ℝ => h / (Real.exp h-1)) (𝓝[≠] 0) (𝓝 1) := by
  have h := hasDerivAt_iff_tendsto_slope.mp (Real.hasDerivAt_exp 0)
  have heq : slope Real.exp 0 = (fun h : ℝ => (Real.exp h - 1) / h) := by
    funext t
    simp [slope_def_field]
  rw [heq, Real.exp_zero] at h
  simpa only [inv_one, inv_div] using h.inv₀ (one_ne_zero : (1 : ℝ) ≠ 0)

end WernerThreshold

