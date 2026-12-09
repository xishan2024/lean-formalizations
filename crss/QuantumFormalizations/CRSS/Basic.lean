import QuantumFormalizations.CRSS.OriginalCertificate
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open scoped BigOperators

namespace QuantumFormalizations.CRSS

/-- Real coefficient vector of a binary quantum weight enumerator. -/
abbrev Coefficients (n : Nat) := Fin (n+1) → ℝ

/-- Unnormalized ordinary MacWilliams transform. -/
noncomputable def transform (n : Nat) (a : Coefficients n) : Coefficients n :=
  fun i => ∑ j : Fin (n+1), (kraw n i j : ℝ) * a j

/-- Alternation in the weight coordinates. -/
noncomputable def alternate (n : Nat) (a : Coefficients n) : Coefficients n :=
  fun i => (paritySign i : ℝ) * a i

/-- Unnormalized shadow transform. -/
noncomputable def shadow (n : Nat) (a : Coefficients n) : Coefficients n :=
  transform n (alternate n a)

/-- Normalized real CRSS constraints in the variable q = 2^n/K. -/
structure FeasibleQ (n d : Nat) (q : ℝ) (a : Coefficients n) : Prop where
  positive : 0 < q
  normalized : a 0 = 1
  nonnegative : ∀ i, 0 ≤ a i
  gap : ∀ i, q * a i ≤ transform n a i
  low : ∀ i, i.val < d → transform n a i = q * a i
  shadowNonnegative : ∀ i, 0 ≤ shadow n a i

/-- Original real dimension parametrization. -/
def Feasible (n d : Nat) (K : ℝ) (a : Coefficients n) : Prop :=
  0 < K ∧ FeasibleQ n d ((2 : ℝ)^n / K) a

/-- Only the zeroth weight can be nonzero below the distance. -/
def Pure (n d : Nat) (a : Coefficients n) : Prop :=
  ∀ i, 0 < i.val → i.val < d → a i = 0

/-- The ordinary/slack multipliers use zero extensions outside the low rows. -/
noncomputable def dualSlack (n : Nat) (qstar : ℝ) (w h : Coefficients n) :
    Coefficients n := fun i =>
  (∑ j, (w j * (kraw n j i : ℝ) - h j * ((kraw n j i : ℝ) * paritySign i))) -
    qstar * w i

/-- The dual identity underlying both exact low-distance bounds. -/
theorem dual_identity {n d : Nat} {q qstar : ℝ} {a : Coefficients n}
    (ha : FeasibleQ n d q a) (w h : Coefficients n)
    (hw : ∀ i, d ≤ i.val → w i = 0) :
    (q-qstar) * (∑ i, w i * a i) =
      (∑ i, dualSlack n qstar w h i * a i) + (∑ j, h j * shadow n a j) := by
  have hlow : ∀ j : Fin (n+1), w j * transform n a j = w j * (q * a j) := by
    intro j
    by_cases hj : j.val < d
    · rw [ha.low j hj]
    · simp [hw j (Nat.le_of_not_gt hj)]
  have hinner : ∀ i : Fin (n+1),
      dualSlack n qstar w h i * a i =
        (∑ j, (w j * ((kraw n j i : ℝ) * a i) -
            h j * ((kraw n j i : ℝ) * ((paritySign i : ℝ) * a i)))) -
          qstar * (w i * a i) := by
    intro i
    simp only [dualSlack, sub_mul, Finset.sum_mul]
    congr 1
    · apply Finset.sum_congr rfl
      intro j hj
      ring
    · ring
  simp only [hinner, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [Finset.sum_comm (f := fun (i j : Fin (n+1)) => w j * ((kraw n j i : ℝ) * a i)),
    Finset.sum_comm (f := fun (i j : Fin (n+1)) =>
      h j * ((kraw n j i : ℝ) * ((paritySign i : ℝ) * a i)))]
  simp only [← Finset.mul_sum]
  change (q-qstar)*(∑ i, w i*a i) =
    (∑ i, w i * transform n a i) - (∑ i, h i * shadow n a i) -
      qstar*(∑ i, w i*a i) + (∑ i, h i * shadow n a i)
  simp only [hlow]
  have hq : (∑ j, w j * (q * a j)) = q * ∑ j, w j * a j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [hq]
  ring

theorem certified_optimum_lower_bound {n d : Nat} {q qstar : ℝ}
    {a w h : Coefficients n} (ha : FeasibleQ n d q a)
    (hw : ∀ i, d ≤ i.val → w i = 0) (hwpos : ∀ i, 0 ≤ w i)
    (hw0 : 0 < w 0) (hhpos : ∀ i, 0 ≤ h i)
    (hslack : ∀ i, 0 ≤ dualSlack n qstar w h i) :
    qstar ≤ q := by
  have hd := dual_identity (qstar := qstar) ha w h hw
  have hs : 0 < ∑ i, w i * a i := by
    apply Finset.sum_pos' (fun i _ => mul_nonneg (hwpos i) (ha.nonnegative i))
    exact ⟨0, Finset.mem_univ _, by simpa [ha.normalized] using hw0⟩
  have ht : 0 ≤ (∑ i, dualSlack n qstar w h i * a i) + ∑ j, h j * shadow n a j :=
    add_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hslack i) (ha.nonnegative i))
      (Finset.sum_nonneg fun i _ => mul_nonneg (hhpos i) (ha.shadowNonnegative i))
  rw [← hd] at ht
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left ht hs)

theorem certified_optimum_pure {n d : Nat} {qstar : ℝ}
    {a w h : Coefficients n} (ha : FeasibleQ n d qstar a)
    (hw : ∀ i, d ≤ i.val → w i = 0) (hhpos : ∀ i, 0 ≤ h i)
    (hslack : ∀ i, 0 ≤ dualSlack n qstar w h i)
    (hstrict : ∀ i, 0 < i.val → i.val < d → 0 < dualSlack n qstar w h i) :
    Pure n d a := by
  intro i hip hid
  have hd := dual_identity (qstar := qstar) ha w h hw
  rw [sub_self, zero_mul] at hd
  have hb : dualSlack n qstar w h i * a i ≤
      ∑ j, dualSlack n qstar w h j * a j :=
    Finset.single_le_sum (fun j _ => mul_nonneg (hslack j) (ha.nonnegative j))
      (Finset.mem_univ i)
  have hshadow : 0 ≤ ∑ j, h j * shadow n a j :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hhpos j) (ha.shadowNonnegative j)
  have hm : dualSlack n qstar w h i * a i ≤ 0 := by linarith
  exact le_antisymm (nonpos_of_mul_nonpos_right hm (hstrict i hip hid)) (ha.nonnegative i)

end QuantumFormalizations.CRSS
