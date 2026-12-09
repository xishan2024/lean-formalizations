import QuantumFormalizations.CRSS.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

open scoped BigOperators
namespace QuantumFormalizations.CRSS

set_option maxRecDepth 4096
set_option maxHeartbeats 0

attribute [local irreducible] primalNumerators primalDenominator kraw cert pureU pureV pureW boundU boundV boundW

private theorem intSum_eq_range (n : Nat) (f : Nat → Int) :
    intSum n f = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [intSum]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    simp [intSum, List.range_succ, List.sum_append]

private theorem intSum_eq_fin (f : Nat → Int) :
    intSum 122 f = ∑ i : Fin 122, f i :=
  (intSum_eq_range 122 f).trans (Fin.sum_univ_eq_sum_range f 122).symm

private theorem checkAt {test : Nat → Bool} (h : (List.range 122).all test = true)
    (i : Fin 122) : test i = true :=
  List.all_eq_true.mp h i (List.mem_range.mpr i.isLt)

private theorem kraw_zero (j : Fin 122) : kraw 121 0 j = 1 := by
  have hz := of_decide_eq_true (checkAt normalizationCheck j)
  rw [table121_get (i:=0) j.isLt] at hz
  exact hz

theorem transform_zero (a : Coefficients 121) :
    transform 121 a 0 = ∑ j, a j := by
  unfold transform
  apply Finset.sum_congr rfl
  intro j _
  simp [kraw_zero j]

private noncomputable def witness121 : Coefficients 121 := fun i =>
    (primalNumerators[i.val]! : ℝ) / (primalDenominator : ℝ)

private theorem primalDenom_pos : 0 < (primalDenominator : ℝ) := by
  exact_mod_cast primalNormCheck.1

private theorem primalTransform_real (i : Fin 122) (s : Bool) :
    (primalTransform i s : ℝ) = (primalDenominator : ℝ) *
      (if s then shadow 121 witness121 i else transform 121 witness121 i) := by
  unfold primalTransform
  rw [intSum_eq_fin]
  push_cast
  cases s
  · simp only [Bool.false_eq_true, ↓reduceIte, mul_one, transform, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [table121_get j.isLt]
    simp only [witness121]
    field_simp [ne_of_gt primalDenom_pos]
    ring
  · simp only [↓reduceIte, shadow, transform, alternate, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [table121_get j.isLt]
    simp only [witness121]
    field_simp [ne_of_gt primalDenom_pos]
    ring

private theorem primal_multiplier (i : Fin 122) :
    (4 * (primalDenominator : ℝ)) * (((2 : ℝ)^121 / (4/3)) * witness121 i) =
      3 * (2 : ℝ)^121 * (primalNumerators[i.val]! : ℝ) := by
  unfold witness121
  field_simp [ne_of_gt primalDenom_pos]
  <;> ring <;> simp

/-- The original exact witness is feasible at the nonintegral dimension 4/3. -/
theorem original_feasible : Feasible 121 41 (4/3 : ℝ) witness121 := by
  refine ⟨by norm_num, ⟨by positivity, ?_, ?_, ?_, ?_, ?_⟩⟩
  · unfold witness121
    change (primalNumerators[0]! : ℝ) / (primalDenominator : ℝ) = 1
    rw [primalNormCheck.2.1, div_self (ne_of_gt primalDenom_pos)]
  · intro i
    have hc := of_decide_eq_true (checkAt primalAllCheck i)
    apply div_nonneg _ (le_of_lt primalDenom_pos)
    exact_mod_cast hc.1
  · intro i
    have hc := of_decide_eq_true (checkAt primalAllCheck i)
    have hh : (3 : ℝ) * (2 : ℝ)^121 * (primalNumerators[i.val]! : ℝ) ≤
        4 * (primalTransform i false : ℝ) := by exact_mod_cast hc.2.2.1
    rw [primalTransform_real] at hh
    simp only [Bool.false_eq_true, ↓reduceIte] at hh
    have hD : 0 < (4 : ℝ) * (primalDenominator : ℝ) := mul_pos (by norm_num) primalDenom_pos
    apply (mul_le_mul_left hD).mp
    rw [primal_multiplier, mul_assoc (4 : ℝ) (primalDenominator : ℝ)]
    exact hh
  · intro i hi
    have hc := of_decide_eq_true (checkAt primalAllCheck i)
    have hh : (3 : ℝ) * (2 : ℝ)^121 * (primalNumerators[i.val]! : ℝ) =
        4 * (primalTransform i false : ℝ) := by exact_mod_cast hc.2.2.2 hi
    rw [primalTransform_real] at hh
    simp only [Bool.false_eq_true, ↓reduceIte] at hh
    have hD : 0 < (4 : ℝ) * (primalDenominator : ℝ) := mul_pos (by norm_num) primalDenom_pos
    apply mul_left_cancel₀ (ne_of_gt hD)
    rw [primal_multiplier, mul_assoc (4 : ℝ) (primalDenominator : ℝ)]
    exact hh.symm
  · intro i
    have hc := of_decide_eq_true (checkAt primalAllCheck i)
    have hh : (0 : ℝ) ≤ (primalTransform i true : ℝ) := by exact_mod_cast hc.2.1
    rw [primalTransform_real] at hh
    exact nonneg_of_mul_nonneg_right hh primalDenom_pos

theorem original_witness_exists : ∃ a, Feasible 121 41 (4/3 : ℝ) a :=
  ⟨_, original_feasible⟩

private theorem witness_nonpure : ¬ Pure 121 41 witness121 := by
  intro hp
  have h := hp ⟨40, by decide⟩ (by decide) (by decide)
  unfold witness121 at h
  have hh : (primalNumerators[40]! : ℝ) * 156431 =
      (primalDenominator : ℝ) * 126126776423489750405 := by
    exact_mod_cast primalNormCheck.2.2
  have hz : (primalNumerators[40]! : ℝ) = 0 :=
    (div_eq_zero_iff.mp h).resolve_right (ne_of_gt primalDenom_pos)
  rw [hz, zero_mul] at hh
  nlinarith [primalDenom_pos]

private theorem residue_identity {u v w : Array Int}
    (h : (List.range 122).all (fun j => decide (identityColumn u v w j = 0)) = true)
    (a : Coefficients 121) :
    (∑ i : Fin 122, (2 : ℝ)^121 * (cert u i : ℝ) * a i) +
      (∑ i : Fin 122, (cert v i : ℝ) * transform 121 a i) +
      (∑ i : Fin 122, (cert w i : ℝ) * shadow 121 a i) = 0 := by
  have hzero (j : Fin 122) :
      (2 : ℝ)^121 * (cert u j : ℝ) +
        ∑ i : Fin 122, ((cert v i : ℝ) + (paritySign j : ℝ) * (cert w i : ℝ)) *
          (kraw 121 i j : ℝ) = 0 := by
    have hi := of_decide_eq_true (checkAt h j)
    unfold identityColumn at hi
    rw [intSum_eq_fin] at hi
    simp only [table121_get j.isLt] at hi
    exact_mod_cast hi
  have hexpand (j : Fin 122) :
      ((2 : ℝ)^121 * (cert u j : ℝ) +
        ∑ i : Fin 122, ((cert v i : ℝ) + (paritySign j : ℝ) * (cert w i : ℝ)) *
          (kraw 121 i j : ℝ)) * a j =
      (2 : ℝ)^121 * (cert u j : ℝ) * a j +
        ∑ i : Fin 122, ((cert v i : ℝ) * ((kraw 121 i j : ℝ) * a j) +
          (cert w i : ℝ) * ((kraw 121 i j : ℝ) * ((paritySign j : ℝ) * a j))) := by
    rw [add_mul, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp only [transform, shadow, alternate, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun (i j : Fin 122) => (cert v i : ℝ) * ((kraw 121 i j : ℝ) * a j)),
    Finset.sum_comm (f := fun (i j : Fin 122) =>
      (cert w i : ℝ) * ((kraw 121 i j : ℝ) * ((paritySign j : ℝ) * a j)))]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro j _
  rw [add_assoc, ← Finset.sum_add_distrib, ← hexpand j, hzero j, zero_mul]

/-- No pure formal enumerator exists at (121,41), for any positive real K. -/
theorem original_no_pure {K : ℝ} {a : Coefficients 121}
    (ha : Feasible 121 41 K a) : ¬ Pure 121 41 a := by
  intro hp
  have hf := ha.2
  have hu : ∀ i : Fin 122, 0 ≤ (2 : ℝ)^121 * (cert pureU i : ℝ) * a i := by
    intro i
    have hs := of_decide_eq_true (checkAt pureSigns.2 i)
    by_cases hi : i.val = 0 ∨ 41 ≤ i.val
    · exact mul_nonneg (mul_nonneg (by positivity) (by exact_mod_cast (hs.2 hi).1))
          (hf.nonnegative i)
    · have hz := hp i (by omega) (by omega)
      simp [hz]
  have hv : ∀ i : Fin 122, 0 ≤ (cert pureV i : ℝ) * transform 121 a i := by
    intro i
    have hs := of_decide_eq_true (checkAt pureSigns.2 i)
    by_cases hi : i.val = 0 ∨ 41 ≤ i.val
    · exact mul_nonneg (by exact_mod_cast (hs.2 hi).2)
          ((mul_nonneg (le_of_lt hf.positive) (hf.nonnegative i)).trans (hf.gap i))
    · have hz := hp i (by omega) (by omega)
      rw [hf.low i (by omega), hz, mul_zero, mul_zero]
  have hw : ∀ i : Fin 122, 0 ≤ (cert pureW i : ℝ) * shadow 121 a i := by
    intro i
    have hs := of_decide_eq_true (checkAt pureSigns.2 i)
    exact mul_nonneg (by exact_mod_cast hs.1) (hf.shadowNonnegative i)
  have hu0 : 0 < (2 : ℝ)^121 * (cert pureU 0 : ℝ) * a 0 := by
    rw [hf.normalized, mul_one]
    exact mul_pos (by positivity) (by exact_mod_cast pureSigns.1)
  have hupos : 0 < ∑ i : Fin 122, (2 : ℝ)^121 * (cert pureU i : ℝ) * a i :=
    lt_of_lt_of_le hu0 (Finset.single_le_sum (fun i _ => hu i) (Finset.mem_univ 0))
  have hrest := add_nonneg (Finset.sum_nonneg (s := Finset.univ) fun i _ => hv i)
    (Finset.sum_nonneg (s := Finset.univ) fun i _ => hw i)
  have hid := residue_identity pureIdentityCheck a
  linarith

/-- The second residue vector excludes the boundary K=2 exactly. -/
theorem original_infeasible_at_two (a : Coefficients 121) : ¬ Feasible 121 41 2 a := by
  intro ha
  have hf := ha.2
  let Q : ℝ := (2 : ℝ)^121 / 2
  have hX : ∀ i : Fin 122, 0 ≤
      Q * (2 * (cert boundU i : ℝ) + (cert boundV i : ℝ)) * a i := by
    intro i
    have hs := of_decide_eq_true (checkAt boundSigns.2 i)
    exact mul_nonneg (mul_nonneg (by positivity) (by exact_mod_cast hs.2.1))
      (hf.nonnegative i)
  have hY : ∀ i : Fin 122, 0 ≤
      (cert boundV i : ℝ) * (transform 121 a i - Q * a i) := by
    intro i
    have hs := of_decide_eq_true (checkAt boundSigns.2 i)
    by_cases hi : i.val < 41
    · rw [hf.low i hi]; simp [Q]
    · exact mul_nonneg (by exact_mod_cast hs.2.2 (Nat.le_of_not_gt hi))
          (sub_nonneg.mpr (hf.gap i))
  have hZ : ∀ i : Fin 122, 0 ≤ (cert boundW i : ℝ) * shadow 121 a i := by
    intro i
    have hs := of_decide_eq_true (checkAt boundSigns.2 i)
    exact mul_nonneg (by exact_mod_cast hs.1) (hf.shadowNonnegative i)
  have hstrict : 0 < Q * (2 * (cert boundU 0 : ℝ) + (cert boundV 0 : ℝ)) * a 0 := by
    rw [hf.normalized, mul_one]
    exact mul_pos (by positivity) (by exact_mod_cast boundSigns.1)
  have hpX := lt_of_lt_of_le hstrict
    (Finset.single_le_sum (fun i _ => hX i) (Finset.mem_univ 0))
  have hpY := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => hY i)
  have hpZ := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => hZ i)
  have hcombine (i : Fin 122) :
      Q * (2 * (cert boundU i : ℝ) + (cert boundV i : ℝ)) * a i +
        (cert boundV i : ℝ) * (transform 121 a i - Q * a i) =
      (2 : ℝ)^121 * (cert boundU i : ℝ) * a i +
        (cert boundV i : ℝ) * transform 121 a i := by
    unfold Q
    ring
  have hid := residue_identity boundIdentityCheck a
  have heq := Finset.sum_congr (show (Finset.univ : Finset (Fin 122)) = Finset.univ from rfl)
    (fun i _ => hcombine i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at heq
  linarith

end QuantumFormalizations.CRSS
