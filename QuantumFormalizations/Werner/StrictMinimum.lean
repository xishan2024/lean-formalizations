module

public import Mathlib.MeasureTheory.Function.LocallyIntegrable

public import QuantumFormalizations.Werner.ProjectiveMatrices
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! Strictness of the averaged basis inequality for two positive-weight
components with disjoint minimizing outcome sets at even one basis. -/

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped BigOperators
namespace WernerThreshold

theorem finite_min_mix_strict {J I : Type*} [Fintype J] [Nonempty J]
    [Fintype I] [Nonempty I] (w : J → ℝ) (p : J → I → ℝ)
    (hw : ∀ j, 0 ≤ w j) (a b : J) (ha : 0 < w a) (hb : 0 < w b)
    (hsep : ∀ i, (Finset.univ.inf' Finset.univ_nonempty (p a) < p a i) ∨
        (Finset.univ.inf' Finset.univ_nonempty (p b) < p b i)) :
    (∑ j, w j * Finset.univ.inf' Finset.univ_nonempty (p j)) <
      Finset.univ.inf' Finset.univ_nonempty (fun i => ∑ j, w j * p j i) := by
  classical
  apply (Finset.lt_inf'_iff _).2
  intro i _
  rcases hsep i with hs | hs
  · apply Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (Finset.inf'_le _ (Finset.mem_univ i)) (hw j))
    exact ⟨a, Finset.mem_univ a, mul_lt_mul_of_pos_left hs ha⟩
  · apply Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (Finset.inf'_le _ (Finset.mem_univ i)) (hw j))
    exact ⟨b, Finset.mem_univ b, mul_lt_mul_of_pos_left hs hb⟩

theorem finite_min_mix_le {J I : Type*} [Fintype J] [Fintype I] [Nonempty I]
    (w : J → ℝ) (p : J → I → ℝ) (hw : ∀ j, 0 ≤ w j) :
    (∑ j, w j * Finset.univ.inf' Finset.univ_nonempty (p j)) ≤
      Finset.univ.inf' Finset.univ_nonempty (fun i => ∑ j, w j * p j i) := by
  apply Finset.le_inf' _ _
  intro i _
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
    (Finset.inf'_le _ (Finset.mem_univ i)) (hw j)

theorem strict_min_average {G J I : Type*} [TopologicalSpace G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [Fintype J] [Nonempty J] [Fintype I] [Nonempty I]
    (μ : Measure G) [IsFiniteMeasure μ] [Measure.IsOpenPosMeasure μ]
    (w : J → ℝ) (p : G → J → I → ℝ) (hw : ∀ j, 0 ≤ w j)
    (hp : ∀ j i, Continuous (fun u => p u j i))
    (a b : J) (ha : 0 < w a) (hb : 0 < w b)
    (u₀ : G) (hsep : ∀ i, (Finset.univ.inf' Finset.univ_nonempty (p u₀ a) < p u₀ a i) ∨
        (Finset.univ.inf' Finset.univ_nonempty (p u₀ b) < p u₀ b i)) :
    (∫ u, ∑ j, w j * Finset.univ.inf' Finset.univ_nonempty (p u j) ∂μ) <
      (∫ u, Finset.univ.inf' Finset.univ_nonempty (fun i => ∑ j, w j * p u j i) ∂μ) := by
  classical
  let L (u : G) := ∑ j, w j * Finset.univ.inf' Finset.univ_nonempty (p u j)
  let R (u : G) := Finset.univ.inf' Finset.univ_nonempty (fun i => ∑ j, w j * p u j i)
  have hcL : Continuous L := continuous_finset_sum _ fun j _ =>
    continuous_const.mul (Continuous.finset_inf'_apply _ (fun i _ => hp j i))
  have hcR : Continuous R := Continuous.finset_inf'_apply _ fun i _ =>
    continuous_finset_sum _ fun j _ => continuous_const.mul (hp j i)
  have hli : Integrable L μ := hcL.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hri : Integrable R μ := hcR.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpD : 0 < ∫ u, (R-L) u ∂μ := by
    apply (integral_pos_iff_support_of_nonneg (fun u => sub_nonneg.mpr (finite_min_mix_le w (p u) hw))
      (hri.sub hli)).2
    apply IsOpen.measure_pos μ (hcR.sub hcL).isOpen_support
    refine ⟨u₀,ne_of_gt (sub_pos.mpr ?_)⟩
    exact finite_min_mix_strict w (p u₀) hw a b ha hb hsep
  change 0 < ∫ u, R u - L u ∂μ at hpD
  rw [integral_sub hri hli] at hpD
  exact sub_pos.mp hpD

#print axioms WernerThreshold.strict_min_average
end WernerThreshold
