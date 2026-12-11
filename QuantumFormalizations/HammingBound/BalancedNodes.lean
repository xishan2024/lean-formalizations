module

public import QuantumFormalizations.HammingBound.LocalTypes

@[expose] public section

/-! Diagonal local-type weights at a balanced shell (S61)–(S63). -/
namespace QuantumFormalizations.HammingBound

open scoped BigOperators

theorem aligned_weight_signed (k n : ℕ) (a : ℤ) :
    alignedVolume k n a - alignedVolume k n (a-1) =
      if 0 ≤ a then (binomialWeight (k+1) n a.toNat : ℤ) else 0 := by
  by_cases ha : 0 ≤ a
  · rw [if_pos ha]
    have he : ((a.toNat:ℕ):ℤ)=a := Int.toNat_of_nonneg ha
    cases h : a.toNat with
    | zero =>
      rw [h] at he
      simp only [Int.ofNat_zero] at he
      subst a
      rw [alignedVolume_zero, alignedVolume_neg _ _ _ (by omega)]
      simp [binomialWeight,h]
    | succ j =>
      rw [h] at he
      rw [← he]
      rw [show ((j+1:ℕ):ℤ)-1=(j:ℤ) by omega]
      exact aligned_weight_int k n j
  · rw [if_neg ha,alignedVolume_neg _ _ _ (by omega),alignedVolume_neg _ _ _ (by omega)]
    rfl

/-- Weight D_c, with zeros at the wrong parity or outside the shell. -/
def balancedNode (k n s t c : ℕ) : ℤ :=
  if (s-c)%2=0 ∧ c+(s-c)/2≤t then
    (s.choose c:ℤ)*(k:ℤ)^c*((s-c).choose ((s-c)/2):ℤ) *
      (binomialWeight (k+1) (n-s-1) (t-c-(s-c)/2):ℤ)
  else 0

private theorem balanced_local_c (k n s t c : ℕ) (hc : c ≤ s) :
    (s.choose c:ℤ)*(k:ℤ)^c *
      (∑ p ∈ Finset.range (s-c+1), ((s-c).choose p:ℤ) *
        (if (t:ℤ)-c-p=(t:ℤ)-c-(s-c-p:ℕ) then
          alignedVolume k (n-s-1) ((t:ℤ)-c-p) -
            alignedVolume k (n-s-1) ((t:ℤ)-c-p-1) else 0))
       = balancedNode k n s t c := by
  let z := s-c
  have hh (p : ℕ) (hp : p ∈ Finset.range (s-c+1)) :
      ((t:ℤ)-c-p=(t:ℤ)-c-(s-c-p:ℕ)) ↔ 2*p=z := by
    have hle : p≤s-c := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    dsimp [z]
    omega
  by_cases he : z%2=0
  · have hp0 : z/2 ∈ Finset.range (s-c+1) := by
      apply Finset.mem_range.mpr
      change z/2 < z+1
      omega
    rw [Finset.sum_eq_single_of_mem (z/2) hp0]
    · rw [if_pos ((hh _ hp0).2 (by omega)),aligned_weight_signed]
      unfold balancedNode
      by_cases ht : c+z/2≤t
      · have han : 0≤(t:ℤ)-c-(z/2:ℕ) := by omega
        have hto : ((t:ℤ)-c-(z/2:ℕ)).toNat = t-c-z/2 := by omega
        rw [if_pos han,hto]
        change _ = if z%2=0 ∧ c+z/2≤t then _ else _
        rw [if_pos ⟨he,ht⟩]
        ring
      · have han : ¬ 0≤(t:ℤ)-c-(z/2:ℕ) := by omega
        rw [if_neg han]
        change _ = if z%2=0 ∧ c+z/2≤t then _ else _
        rw [if_neg (fun h => ht h.2)]
        ring
    · intro p hp hne
      have hneq : ¬((t:ℤ)-c-p=(t:ℤ)-c-(s-c-p:ℕ)) := by
        intro h
        have h' := (hh p hp).1 h
        omega
      simp [hneq]
  · have hz :
        (∑ p ∈ Finset.range (s-c+1), ((s-c).choose p:ℤ) *
          (if (t:ℤ)-c-p=(t:ℤ)-c-(s-c-p:ℕ) then
            alignedVolume k (n-s-1) ((t:ℤ)-c-p) -
              alignedVolume k (n-s-1) ((t:ℤ)-c-p-1) else 0)) = 0 := by
      apply Finset.sum_eq_zero
      intro p hp
      have hneq : ¬((t:ℤ)-c-p=(t:ℤ)-c-(s-c-p:ℕ)) := by
        intro h
        have h' := (hh p hp).1 h
        omega
      simp [hneq]
    rw [hz]
    unfold balancedNode
    change _ = if z%2=0 ∧ c+z/2≤t then _ else _
    rw [if_neg (fun h => he h.1),mul_zero]

theorem balancedCoefficient_nodes (k n s t : ℕ) :
    balancedCoefficient k n s (t:ℤ) (t:ℤ) =
      ∑ c ∈ Finset.range (s+1), balancedNode k n s t c := by
  rw [balancedCoefficient_localTypes]
  apply Finset.sum_congr rfl
  intro c hc
  exact balanced_local_c k n s t c (Nat.lt_succ_iff.mp (Finset.mem_range.mp hc))

#print axioms QuantumFormalizations.HammingBound.balancedCoefficient_nodes
end QuantumFormalizations.HammingBound
