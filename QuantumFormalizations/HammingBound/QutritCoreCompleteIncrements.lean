module

public import QuantumFormalizations.HammingBound.QutritCoreVirtualSupport

@[expose] public section

namespace QuantumFormalizations.HammingBound
open scoped BigOperators

private theorem core_sum_endpoint (F : Finset ℕ) (a : ℕ) (p : Prop) [Decidable p]
    (D W : ℕ→ℝ) (ha : p → a∈F) :
    (∑ c ∈ F, D c*(if c=a ∧ p then W c else 0)) =
      if p then D a*W a else 0 := by
  classical
  by_cases h : p
  · simp only [h,and_true,if_true,mul_ite,mul_zero,Finset.sum_ite_eq',if_pos (ha h)]
  · simp [h]

private theorem core_minus_endpoint_as_load (n s t : ℕ) (hn : 2*t+2≤n)
    (hs : 1≤s) (hr : 1≤2*t-s) :
    let r := 2*t-s
    let N := n-s-1
    (if r+2≤s then (coreParityWeight (s-1) (N+1) (r+1) 0:ℝ) else 0) =
      ∑ c ∈ coreNodeIndices s r, qutritCoreNodeWeight n s t c *
        (if c=r ∧ r+2≤s then qutritPhysicalPMinus n s t ((c:ℝ)+1) else 0) := by
  dsimp only
  let r := 2*t-s
  let N := n-s-1
  change _ = ∑ c ∈ coreNodeIndices s r, qutritCoreNodeWeight n s t c *
    (if c=r ∧ r+2≤s then qutritPhysicalPMinus n s t ((c:ℝ)+1) else 0)
  have hpar : s%2=r%2 := by dsimp [r]; omega
  have hmem (h : r+2≤s) : r∈coreNodeIndices s r := by
    simp only [coreNodeIndices,Finset.mem_filter,Finset.mem_range]
    omega
  rw [core_sum_endpoint _ r (r+2≤s) _ _ hmem]
  change (if r+2≤s then (coreParityWeight (s-1) (N+1) (r+1) 0:ℝ) else 0) = _
  split_ifs with h
  · have hsR : (s:ℝ)≠0 := by exact_mod_cast (show s≠0 by omega)
    have hnR : (n:ℝ)-s≠0 := by
      have : (s:ℝ)<n := by exact_mod_cast (show s<n by omega)
      linarith
    have hrR : (r:ℝ)=2*(t:ℝ)-s := by
      dsimp [r]
      push_cast [Nat.cast_sub (show s≤2*t by omega)]
      rfl
    have h1 : 2*(t:ℝ)-s+1≠0 := by rw [←hrR]; positivity
    have h2 : 2*(t:ℝ)-s+2≠0 := by rw [←hrR]; positivity
    have hP := (qutrit_core_mult_right_minus n s t hsR hnR h1 h2).1
    rw [←hrR] at hP
    have he := qutrit_minus_one_endpoint_ratio s r N h hpar
    rw [hP,he]
    unfold qutritCoreNodeWeight
    change _ = (coreParityWeight s N r ((r-r)/2):ℝ)*_
    simp only [Nat.sub_self,Nat.zero_div]
    ring
  · rfl

private theorem core_plus_endpoint_as_load (n s t : ℕ) (hn : 2*t+2≤n)
    (hs : 1≤s) (hr : 1≤2*t-s) :
    let r := 2*t-s
    let N := n-s-1
    (if s+2≤r then (coreParityWeight (s+1) (N-1) (s+1) ((r-s-2)/2):ℝ) else 0) =
      ∑ c ∈ coreNodeIndices s r, qutritCoreNodeWeight n s t c *
        (if c=s ∧ s+2≤r then qutritPhysicalPPlus n s t ((c:ℝ)+1) else 0) := by
  dsimp only
  let r := 2*t-s
  let N := n-s-1
  change _ = ∑ c ∈ coreNodeIndices s r, qutritCoreNodeWeight n s t c *
    (if c=s ∧ s+2≤r then qutritPhysicalPPlus n s t ((c:ℝ)+1) else 0)
  have hmem (h : s+2≤r) : s∈coreNodeIndices s r := by
    simp only [coreNodeIndices,Finset.mem_filter,Finset.mem_range]
    omega
  rw [core_sum_endpoint _ s (s+2≤r) _ _ hmem]
  change (if s+2≤r then (coreParityWeight (s+1) (N-1) (s+1) ((r-s-2)/2):ℝ) else 0) = _
  split_ifs with h
  · have hN : 1≤N := by dsimp [N]; omega
    have hNR : (N:ℝ)=(n:ℝ)-s-1 := by
      dsimp [N]
      push_cast [Nat.cast_sub (show s≤n by omega),Nat.cast_sub (show 1≤n-s by omega)]
      rfl
    have hN' : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
    have hN'' : (n:ℝ)-s-1≠0 := by rw [←hNR]; exact hN'.ne'
    have hν : (n:ℝ)-t≠0 := by
      have : (t:ℝ)<n := by exact_mod_cast (show t<n by omega)
      linarith
    have hℓ : ((r-s)/2:ℕ)=t-s := by dsimp [r] at *; omega
    have hℓR : (((r-s)/2:ℕ):ℝ)=(t:ℝ)-s := by
      rw [hℓ,Nat.cast_sub (show s≤t by dsimp [r] at h; omega)]
    have hP := (qutrit_core_mult_right_plus n s t hN'' hν (by positivity) (by positivity)).2
    have he := qutrit_plus_one_endpoint_ratio s r N h hN
    rw [hP,he,hℓR,←hNR]
    unfold qutritCoreNodeWeight
    ring
  · rfl

/-- The complete s−1 increment, with the real virtual edges included. -/
theorem qutrit_increment_minus_one_all_nodes (n s t : ℕ) (hn : 2*t+2≤n)
    (hs : 1≤s) (hr : 1≤2*t-s) :
    (balancedCoefficient 7 n (s-1) (t:ℤ) (t:ℤ):ℝ) =
      ∑ c ∈ coreNodeIndices s (2*t-s),qutritCoreNodeWeight n s t c *
        (qutritPhysicalPMinus n s t ((c:ℝ)-1)+qutritPhysicalPMinus n s t ((c:ℝ)+1)) := by
  rw [qutrit_increment_minus_one_charged n s t hn hs hr, core_minus_endpoint_as_load n s t hn hs hr,
    ←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c hc
  rw [←mul_add]
  rw [qutrit_minus_virtual_completion n s t c hr hc]

/-- The complete s+1 increment, with the real virtual edges included. -/
theorem qutrit_increment_plus_one_all_nodes (n s t : ℕ) (hn : 2*t+2≤n)
    (hs : 1≤s) (hr : 1≤2*t-s) :
    (balancedCoefficient 7 n (s+1) (t:ℤ) (t:ℤ):ℝ) =
      ∑ c ∈ coreNodeIndices s (2*t-s),qutritCoreNodeWeight n s t c *
        (qutritPhysicalPPlus n s t ((c:ℝ)-1)+qutritPhysicalPPlus n s t ((c:ℝ)+1)) := by
  rw [qutrit_increment_plus_one_charged n s t hn hs hr, core_plus_endpoint_as_load n s t hn hs hr,
    ←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c hc
  rw [←mul_add]
  rw [qutrit_plus_virtual_completion n s t c hr hc]

#print axioms qutrit_increment_minus_one_all_nodes
#print axioms qutrit_increment_plus_one_all_nodes
end QuantumFormalizations.HammingBound
