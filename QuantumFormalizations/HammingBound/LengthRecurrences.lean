module

public import QuantumFormalizations.HammingBound.SecondRatio

@[expose] public section

/-! The true length recurrences (S30)-(S32) and general weighted-volume
comparison (S46), without restricting to the critical length. -/
namespace QuantumFormalizations.HammingBound
open scoped BigOperators

private theorem cons_false_perm (n s : ℕ) (h : s ≤ n) :
    (false :: distanceMask n s).Perm (distanceMask (n+1) s) := by
  apply List.perm_iff_count.mpr
  intro b
  have hs : n+1-s = n-s+1 := by omega
  cases b <;> simp [List.count_cons, distanceMask, List.count_append, List.count_replicate, hs, Nat.add_comm]

theorem lloydAt_succ_length (k n s : ℕ) (h : s ≤ n) (a : ℤ) :
    lloydAt k (n+1) s a = lloydAt k n s a + ((k:ℤ)+1)*lloydAt k n s (a-1) := by
  unfold lloydAt
  rw [← lloyd_perm k (cons_false_perm n s h)]
  rfl

theorem overlapAt_succ_length (k n s : ℕ) (h : s ≤ n) (a b : ℤ) :
    overlapAt k (n+1) s a b =
      overlapAt k n s a b + ((k:ℤ)+1)*overlapAt k n s (a-1) (b-1) := by
  unfold overlapAt
  rw [← ballCount_perm k (cons_false_perm n s h)]
  rfl

theorem binomialVolume_decay_general (b n j : ℕ) :
    (b*(n-j))*binomialVolume b n j ≤ (j+1)*binomialVolume b n (j+1) := by
  rw [binomialVolume_succ_head]
  conv_lhs => rw [binomialVolume, Finset.mul_sum]
  have hsum :
      (∑ i ∈ Finset.range (j+1), (b*(n-j))*binomialWeight b n i)
      ≤ ∑ i ∈ Finset.range (j+1), (j+1)*binomialWeight b n (i+1) := by
    refine Finset.sum_le_sum ?_
    intro i hi
    have h' : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    calc
      _ = (binomialWeight b n i*b)*(n-j) := by ac_rfl
      _ ≤ (binomialWeight b n i*b)*(n-i) :=
        Nat.mul_le_mul_left _ (by omega)
      _ = binomialWeight b n (i+1)*(i+1) := (binomialWeight_succ_mul _ _ _).symm
      _ ≤ (j+1)*binomialWeight b n (i+1) := by
        rw [Nat.mul_comm (j+1)]
        exact Nat.mul_le_mul_left _ (by omega)
  refine hsum.trans ?_
  rw [← Finset.mul_sum]
  exact Nat.mul_le_mul_left _ (by omega)

theorem alignedVolume_decay_general (k n j : ℕ) :
    (((k:ℤ)+1)*((n-j:ℕ):ℤ))*alignedVolume k n (j:ℤ) ≤
      ((j:ℤ)+1)*alignedVolume k n ((j+1:ℕ):ℤ) := by
  rw [alignedVolume_eq_binomialVolume, alignedVolume_eq_binomialVolume]
  have h := binomialVolume_decay_general (k+1) n j
  exact_mod_cast h

#print axioms QuantumFormalizations.HammingBound.lloydAt_succ_length
#print axioms QuantumFormalizations.HammingBound.overlapAt_succ_length
#print axioms QuantumFormalizations.HammingBound.alignedVolume_decay_general
end QuantumFormalizations.HammingBound
