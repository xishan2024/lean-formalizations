module

public import Mathlib.MeasureTheory.Measure.MeasureSpace
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic

/-! Measure-valued renewal; the generating one-step identity is a separate hypothesis. -/

@[expose] public section

noncomputable section

namespace WernerThreshold

open MeasureTheory Filter
open scoped BigOperators ENNReal Topology

variable {α : Type*} [MeasurableSpace α]

private theorem ennreal_renewal_unwind {E : Type*} [AddCommMonoid E] [Module ℝ≥0∞ E]
    (T : Module.End ℝ≥0∞ E) (p q : ℝ≥0∞) (seed g : E)
    (fixed : g = p • seed + q • T g) (n : ℕ) :
    (∑ k ∈ Finset.range n, (p*q^k) • ((T^k) seed)) +
      q^n • ((T^n) g) = g := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_assoc]
    rw [show (T^(n+1)) g = (T^n) (T g) by rw [pow_succ, Module.End.mul_apply]]
    refine Eq.trans ?_ ih
    congr 1
    rw [← map_smul, ← map_smul, ← map_add, mul_comm p, pow_succ]
    simp only [← smul_smul, ← smul_add, ← fixed, map_smul]

/-- If a finite measure splits into the starting law and one update of itself,
the geometrically stopped output has exactly that measure. Unlike a covariance
statement, this proves equality on every measurable set. -/
theorem renewal_measure_identity
    (T : Module.End ℝ≥0∞ (Measure α)) (p q : ℝ≥0∞) (hq : q < 1)
    (seed g : Measure α) (hfinite : g Set.univ ≠ ∞)
    (mass : ∀ μ, T μ Set.univ = μ Set.univ)
    (fixed : g = p • seed + q • T g) :
    Measure.sum (fun n : ℕ => (p*q^n) • ((T^n) seed)) = g := by
  ext s hs
  rw [Measure.sum_apply _ hs]
  let f (n : ℕ) := ((p*q^n) • ((T^n) seed)) s
  let rem (n : ℕ) := q^n * ((T^n) g) s
  change (∑' n, f n) = g s
  have hpartial : ∀ n : ℕ, (∑ k ∈ Finset.range n, f k) + rem n = g s := by
    intro n
    simpa only [f, rem, Measure.add_apply, Measure.finset_sum_apply, Measure.smul_apply,
      smul_eq_mul] using congrArg (fun μ : Measure α => μ s)
        (ennreal_renewal_unwind T p q seed g fixed n)
  have hmass : ∀ n : ℕ, (T^n) g Set.univ = g Set.univ := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Module.End.mul_apply, mass, ih]
  have hbound : ∀ n, rem n ≤ q^n * g Set.univ := by
    intro n
    apply mul_le_mul_right
    rw [← hmass n]
    exact measure_mono (Set.subset_univ s)
  have hdecay : Tendsto (fun n : ℕ => q^n * g Set.univ) atTop (𝓝 0) := by
    have ht := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq
    simpa only [zero_mul] using
      ENNReal.Tendsto.mul ht (Or.inr hfinite) tendsto_const_nhds (Or.inr ENNReal.zero_ne_top)
  have hzero : Tendsto rem atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdecay
      (fun _ => bot_le) hbound
  have hsum := (ENNReal.tendsto_nat_tsum f).add hzero
  rw [add_zero] at hsum
  have heq : Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, f k) + rem n)
      atTop (𝓝 (g s)) := tendsto_const_nhds.congr (fun n => (hpartial n).symm)
  exact tendsto_nhds_unique hsum heq

/-- For a fixed initial label, the stopped law is a countable mixture of its
successive updated laws, with geometric weights. -/
noncomputable def stoppedLaw (T : Module.End ℝ≥0∞ (Measure α))
    (q : ℝ≥0∞) (seed : Measure α) : Measure α :=
  Measure.sum (fun n : ℕ => ((1-q)*q^n) • ((T^n) seed))

private theorem mass_update_pow (T : Module.End ℝ≥0∞ (Measure α))
    (mass : ∀ μ, T μ Set.univ = μ Set.univ) (seed : Measure α) (n : ℕ) :
    (T^n) seed Set.univ = seed Set.univ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Module.End.mul_apply, mass, ih]

theorem stoppedLaw_mass (T : Module.End ℝ≥0∞ (Measure α))
    (q : ℝ≥0∞) (hq : q < 1) (seed : Measure α)
    (mass : ∀ μ, T μ Set.univ = μ Set.univ) (hseed : seed Set.univ = 1) :
    stoppedLaw T q seed Set.univ = 1 := by
  rw [stoppedLaw, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, smul_eq_mul, mass_update_pow T mass, hseed, mul_one]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  exact ENNReal.mul_inv_cancel (ne_of_gt (tsub_pos_of_lt hq)) (ENNReal.sub_ne_top ENNReal.one_ne_top)

theorem stoppedLaw_mix {L : Type*} [Fintype L]
    (T : Module.End ℝ≥0∞ (Measure α)) (q : ℝ≥0∞)
    (weights : L → ℝ≥0∞) (seed : L → Measure α) :
    (∑ a, weights a • stoppedLaw T q (seed a)) =
      stoppedLaw T q (∑ a, weights a • seed a) := by
  ext s hs
  simp only [stoppedLaw, Measure.finset_sum_apply, Measure.smul_apply, smul_eq_mul,
    Measure.sum_apply _ hs, ← ENNReal.tsum_mul_left, map_sum, map_smul]
  rw [← tsum_fintype (L := SummationFilter.unconditional _), ENNReal.tsum_comm]
  apply tsum_congr
  intro n
  rw [tsum_fintype (L := SummationFilter.unconditional _), Finset.mul_sum]
  exact Finset.sum_congr rfl (fun a _ => by ac_rfl)

theorem labeled_renewal_recovers_marginal {L : Type*} [Fintype L]
    (T : Module.End ℝ≥0∞ (Measure α)) (q : ℝ≥0∞) (hq : q < 1)
    (g : Measure α) (hfinite : g Set.univ ≠ ∞)
    (weights : L → ℝ≥0∞) (seed : L → Measure α)
    (mass : ∀ μ, T μ Set.univ = μ Set.univ)
    (split : g = (1-q) • (∑ a, weights a • seed a) + q • T g) :
    (∑ a, weights a • stoppedLaw T q (seed a)) = g := by
  rw [stoppedLaw_mix]
  exact renewal_measure_identity T (1-q) q hq _ g hfinite mass split

end WernerThreshold

