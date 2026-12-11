module

public import QuantumFormalizations.HammingBound.DistanceShells
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! Algebra in the two initial-separation estimates (S151)–(S152).
The volume and intersection inputs below are normalized by the positive boundary
shell weight. Linking these inputs to the Hamming table is separate. -/
namespace QuantumFormalizations.HammingBound

/-- Pascal length recurrence for the aligned Hamming ball. -/
theorem alignedVolume_succ (k n : Nat) (a : Int) :
    alignedVolume k (n+1) a =
      alignedVolume k n a + ((k:Int)+1) * alignedVolume k n (a-1) := by
  simp only [alignedVolume, lloydAt, distanceMask, List.replicate_zero, List.nil_append,
    Nat.sub_zero, List.replicate_succ, lloyd, nonzeroWeight, Bool.false_eq_true, ↓reduceIte]

/-- The first Lloyd factor is the last shell weight of the aligned ball. -/
theorem lloydAt_one (k n : Nat) (a : Int) :
    lloydAt k (n+1) 1 a = alignedVolume k n a - alignedVolume k n (a-1) := by
  simp [lloydAt, alignedVolume, distanceMask, lloyd, nonzeroWeight, sub_eq_add_neg]

/-- The second Lloyd factor is the first difference of the aligned shell weights. -/
theorem lloydAt_two (k n : Nat) (a : Int) :
    lloydAt k (n+2) 2 a =
      (alignedVolume k n a - alignedVolume k n (a-1)) -
      (alignedVolume k n (a-1) - alignedVolume k n (a-2)) := by
  simp [lloydAt, alignedVolume, distanceMask, lloyd, nonzeroWeight, sub_eq_add_neg,
    show a - 1 - 1 = a - 2 by omega]
  congr 1 <;> omega

theorem alignedVolume_nonneg (k n : Nat) (a : Int) : 0 ≤ alignedVolume k n a := by
  induction n generalizing a with
  | zero =>
    simp only [alignedVolume, lloydAt, distanceMask, Nat.zero_sub, List.replicate_zero, List.nil_append, lloyd]
    split <;> decide
  | succ n ih =>
    rw [alignedVolume_succ]
    exact add_nonneg (ih _) (mul_nonneg (by positivity) (ih _))

/-- Multiplying the two normalized bounds for separation one. -/
theorem initialRatio_one (Q V C : ℝ) (hq : 2 ≤ Q) (hc : 0 ≤ C)
    (hV : V ≤ 4 * (Q - 1) / (3 * Q - 4))
    (hC : C ≤ Q / (3 * Q - 4)) :
    V * C ≤ 4 * Q * (Q - 1) / (3 * Q - 4)^2 := by
  have hd : 0 < 3 * Q - 4 := by linarith
  have ha : 0 ≤ 4 * (Q - 1) / (3 * Q - 4) := by
    exact div_nonneg (by linarith) hd.le
  calc
    V * C ≤ (4 * (Q - 1) / (3 * Q - 4)) * C :=
      mul_le_mul_of_nonneg_right hV hc
    _ ≤ (4 * (Q - 1) / (3 * Q - 4)) * (Q / (3 * Q - 4)) :=
      mul_le_mul_of_nonneg_left hC ha
    _ = _ := by field_simp [hd.ne']<;> ring

/-- Multiplying normalized bounds and dividing by the normalized Lloyd value
squared for separation two. -/
theorem initialRatio_two (Q V C : ℝ) (hq : 2 ≤ Q) (hc : 0 ≤ C)
    (hV : V ≤ 16 * (Q - 1) / (3 * (3 * Q - 4)))
    (hC : C ≤ (Q^2 + 6 * Q - 8) / (3 * (Q - 1) * (3 * Q - 4))) :
    V * C / ((3 * Q - 4) / (3 * (Q - 1)))^2 ≤
      16 * (Q - 1)^2 * (Q^2 + 6 * Q - 8) / (3 * Q - 4)^4 := by
  have hd : 0 < 3 * Q - 4 := by linarith
  have hb : 0 < Q - 1 := by linarith
  have ha : 0 ≤ 16 * (Q - 1) / (3 * (3 * Q - 4)) := by positivity
  have hmul : V * C ≤ (16 * (Q - 1) / (3 * (3 * Q - 4))) *
      ((Q^2 + 6 * Q - 8) / (3 * (Q - 1) * (3 * Q - 4))) :=
    (mul_le_mul_of_nonneg_right hV hc).trans
      (mul_le_mul_of_nonneg_left hC ha)
  refine (div_le_div_of_nonneg_right hmul (sq_nonneg _)).trans_eq ?_
  field_simp [hd.ne', hb.ne']<;> ring

/-- Numeric half-gap at the first shell, (S153). -/
theorem initialConstant_one_half (Q : ℝ) (hq : 16 ≤ Q) :
    4 * Q * (Q-1) / (3*Q-4)^2 ≤ 1/2 := by
  have hd : 0 < (3*Q-4)^2 := by
    apply sq_pos_of_pos
    linarith
  apply (div_le_iff₀ hd).2
  have hp : 0 ≤ Q * (Q-16) := mul_nonneg (by linarith) (by linarith)
  nlinarith

/-- Strict numeric half-gap at the second shell, (S154). -/
theorem initialConstant_two_half (Q : ℝ) (hq : 16 ≤ Q) :
    16 * (Q-1)^2 * (Q^2+6*Q-8) / (3*Q-4)^4 < 1/2 := by
  have hd : 0 < (3*Q-4)^4 := pow_pos (by linarith) _
  apply (div_lt_iff₀ hd).2
  have ha : 0 < 7*Q-8 := by linarith
  have h₁ : 0 ≤ Q * Q * (7*Q-72) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have hb : 0 < 7*Q^3-72*Q^2+128*Q-64 := by nlinarith
  have hp := mul_pos ha hb
  nlinarith

#print axioms QuantumFormalizations.HammingBound.initialRatio_one
#print axioms QuantumFormalizations.HammingBound.initialRatio_two
#print axioms QuantumFormalizations.HammingBound.initialConstant_one_half
#print axioms QuantumFormalizations.HammingBound.initialConstant_two_half

end QuantumFormalizations.HammingBound
