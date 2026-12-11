module

public import QuantumFormalizations.HammingBound.SeparationRecurrences
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! Fixed-length degree recurrence, (S104).  The signed-radius recurrence
is proved by adjoining a coordinate, without a special-function API. -/
namespace QuantumFormalizations.HammingBound

def coordinateWeightSum (k : ℕ) (xs : List Bool) : ℤ :=
  (xs.map (nonzeroWeight k)).sum

theorem shellResponse_cons (k : ℕ) (b : Bool) (xs : List Bool) (a : ℤ) :
    shellResponse k (b::xs) a =
      shellResponse k xs a + nonzeroWeight k b * shellResponse k xs (a-1) := by
  unfold shellResponse
  simp only [lloyd]
  ring

theorem shellResponse_nil (k : ℕ) (a : ℤ) :
    shellResponse k [] a = if a = 0 then 1 else 0 := by
  unfold shellResponse
  simp only [lloyd]
  split <;> split <;> split <;> omega

theorem shellResponse_degree (k : ℕ) (xs : List Bool) (a : ℤ) :
    (a+1)*shellResponse k xs (a+1) =
      (coordinateWeightSum k xs-(k:ℤ)*a)*shellResponse k xs a -
        ((k:ℤ)+1)*((xs.length:ℤ)-a+1)*shellResponse k xs (a-1) := by
  induction xs generalizing a with
  | nil =>
    simp only [shellResponse_nil, coordinateWeightSum, List.map_nil, List.sum_nil, List.length_nil, Int.ofNat_zero]
    split <;> split <;> split <;> (subst_vars; simp_all <;> omega)
  | cons mark xs ih =>
    rw [shellResponse_cons, shellResponse_cons, shellResponse_cons]
    simp only [coordinateWeightSum, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ] at *
    have hplus : a+1-1 = a := by omega
    rw [hplus]
    cases mark <;> simp only [nonzeroWeight, ↓reduceIte, Bool.false_eq_true]
    · have h₁ := ih a
      have h₂ := ih (a-1)
      rw [show a-1+1=a by omega] at h₂
      linear_combination h₁ + ((k:ℤ)+1)*h₂
    · have h₁ := ih a
      have h₂ := ih (a-1)
      rw [show a-1+1=a by omega] at h₂
      linear_combination h₁ - h₂

theorem coordinateWeightSum_mask (k n s : ℕ) (h : s ≤ n) :
    coordinateWeightSum k (distanceMask n s) =
      ((k:ℤ)+1)*(n:ℤ)-((k:ℤ)+2)*(s:ℤ) := by
  simp [coordinateWeightSum, distanceMask, List.map_append, List.sum_append,
    List.map_replicate, List.sum_replicate, nonzeroWeight, Nat.cast_sub h]
  ring

theorem krawtchoukAt_degree (k n s : ℕ) (h : s ≤ n) (a : ℤ) :
    (a+1)*krawtchoukAt k n s (a+1) =
      (((k:ℤ)+1)*(n:ℤ)-((k:ℤ)+2)*(s:ℤ)-(k:ℤ)*a)*krawtchoukAt k n s a -
        ((k:ℤ)+1)*((n:ℤ)-a+1)*krawtchoukAt k n s (a-1) := by
  have hs : (distanceMask n s).length = n := by
    simp [distanceMask]
    omega
  have hr := shellResponse_degree k (distanceMask n s) a
  rw [coordinateWeightSum_mask k n s h, hs] at hr
  exact hr

#print axioms QuantumFormalizations.HammingBound.krawtchoukAt_degree
end QuantumFormalizations.HammingBound
