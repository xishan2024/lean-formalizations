module

public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Tactic

/-! Deterministic finite bins on the compact outcome interval. Pushforward
through the left-endpoint representative converges against every bounded
continuous outcome test for every finite scalar outcome measure. -/

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Topology
namespace WernerLHS

abbrev OutcomeInterval := Set.Icc (0:ℝ) 1

def binFromNat (n k : ℕ) : Fin (n+1) :=
  ⟨min k n, Nat.lt_succ_of_le (Nat.min_le_right k n)⟩

def outcomeBin (n : ℕ) (y : OutcomeInterval) : Fin (n+1) :=
  binFromNat n ⌊((n:ℝ)+1) * (y:ℝ)⌋₊

def binRepresentative (n : ℕ) (i : Fin (n+1)) : OutcomeInterval :=
  ⟨(i.val:ℝ)/((n:ℝ)+1), by
    have h : 0<(n:ℝ)+1 := by positivity
    refine ⟨div_nonneg (by positivity) h.le, (div_le_iff₀ h).2 ?_⟩
    rw [one_mul]
    exact_mod_cast i.isLt.le⟩

def outcomeQuantized (n : ℕ) (y : OutcomeInterval) : OutcomeInterval :=
  binRepresentative n (outcomeBin n y)

theorem outcomeBin_measurable (n : ℕ) : Measurable (outcomeBin n) := by
  exact (measurable_of_countable (binFromNat n)).comp
    ((measurable_const.mul measurable_subtype_coe).nat_floor)

theorem outcomeQuantized_measurable (n : ℕ) : Measurable (outcomeQuantized n) :=
  (measurable_of_countable (binRepresentative n)).comp (outcomeBin_measurable n)

theorem outcomeQuantized_dist (n : ℕ) (y : OutcomeInterval) :
    dist (outcomeQuantized n y) y ≤ 1/((n:ℝ)+1) := by
  let D : ℝ := (n:ℝ)+1
  let k := ⌊D*(y:ℝ)⌋₊
  let j := min k n
  have hD : 0<D := by dsimp [D]; positivity
  have hy0 : 0≤(y:ℝ) := y.2.1
  have hy1 : (y:ℝ)≤1 := y.2.2
  have hj : (j:ℝ) ≤ D*(y:ℝ) := by
    exact (by exact_mod_cast Nat.min_le_left k n : (j:ℝ) ≤ k).trans
      (Nat.floor_le (mul_nonneg hD.le hy0))
  have hlow : (j:ℝ)/D ≤ (y:ℝ) := (div_le_iff₀ hD).2 (by simpa [mul_comm] using hj)
  have hu : D*(y:ℝ) ≤ j+1 := by
    by_cases hk : k≤n
    · have he : j=k := Nat.min_eq_left hk
      rw [he]
      exact (Nat.lt_floor_add_one (D*(y:ℝ))).le
    · have he : j=n := Nat.min_eq_right (by omega)
      rw [he]
      change D*(y:ℝ) ≤ D
      exact mul_le_of_le_one_right hD.le hy1
  change dist ((j:ℝ)/D) (y:ℝ)≤1/D
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hlow)]
  apply (le_div_iff₀ hD).2
  field_simp [hD.ne'] at *
  nlinarith [hu]

theorem outcomeQuantized_tendsto (y : OutcomeInterval) :
    Tendsto (fun n => outcomeQuantized n y) atTop (𝓝 y) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => outcomeQuantized_dist n y)
    tendsto_one_div_add_atTop_nhds_zero_nat

theorem outcomeQuantized_continuous_moments (σ : Measure OutcomeInterval) [IsFiniteMeasure σ]
    (g : BoundedContinuousFunction OutcomeInterval ℝ) :
    Tendsto (fun n => ∫ x, g x ∂σ.map (outcomeQuantized n))
      atTop (𝓝 (∫ x, g x ∂σ)) := by
  have hm (n) : (∫ x, g x ∂σ.map (outcomeQuantized n)) =
      ∫ x, g (outcomeQuantized n x) ∂σ :=
    integral_map (outcomeQuantized_measurable n).aemeasurable g.continuous.aestronglyMeasurable
  simp only [hm]
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖g‖) ?_
    (integrable_const _) ?_ ?_
  · intro n
    exact (g.continuous.measurable.comp (outcomeQuantized_measurable n)).aestronglyMeasurable
  · intro n
    exact Filter.Eventually.of_forall fun x => g.norm_coe_le_norm (outcomeQuantized n x)
  · exact Filter.Eventually.of_forall fun x =>
      (g.continuous.continuousAt (x:=x)).tendsto.comp (outcomeQuantized_tendsto x)

#print axioms WernerLHS.outcomeQuantized_dist
#print axioms WernerLHS.outcomeQuantized_continuous_moments
end WernerLHS
