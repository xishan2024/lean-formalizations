module

public import QuantumFormalizations.HammingBound.QutritFiniteCore
public import QuantumFormalizations.HammingBound.QutritTailScalars

@[expose] public section

namespace QuantumFormalizations.HammingBound
open scoped BigOperators

theorem qutrit_tail_geometric_suffix (a : ℕ → ℝ) (q : ℝ) (hq : 0≤q) (hq' : q<1)
    (s l : ℕ) (ha : ∀ i≤l, 0≤a (s+i))
    (hr : ∀ i<l, a (s+(i+1))≤q*a (s+i)) :
    (∑ i ∈ Finset.range (l+1), a (s+i))≤a s/(1-q) := by
  induction l generalizing s with
  | zero =>
    rw [Nat.zero_add,Finset.sum_range_one,Nat.add_zero]
    have hp := mul_nonneg hq (show 0≤a s by simpa using ha 0 le_rfl)
    apply (le_div_iff₀ (sub_pos.mpr hq')).mpr
    linarith
  | succ l ih =>
    have hh := ih (s+1)
      (fun i hi => by simpa only [Nat.add_assoc,Nat.add_comm 1 i] using ha (i+1) (by omega))
      (fun i hi => by
        simpa only [Nat.add_assoc,Nat.add_comm 1 i,Nat.add_left_comm] using hr (1+i) (by omega))
    have hstep : a (s+1)≤q*a s := by simpa using hr 0 (by omega)
    rw [Finset.sum_range_succ']
    simp only [Nat.add_zero]
    have hsum : (∑ i ∈ Finset.range (l+1), a (s+(i+1))) =
        ∑ i ∈ Finset.range (l+1), a (s+1+i) := by
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      omega
    rw [hsum]
    have hle := add_le_add_right (hh.trans (div_le_div_of_nonneg_right hstep (by linarith))) (a s)
    rw [add_comm (∑ i ∈ Finset.range (l+1), a (s+1+i)) (a s)]
    refine hle.trans (le_of_eq ?_)
    field_simp [(show 1-q≠0 by linarith)]
    ring

theorem qutrit_filtered_in_increments (n t : ℕ) (C : ℤ → ℝ) (s : ℤ) :
    qutritFiltered n t C s =
      (n:ℝ)*((n:ℝ)+7*(t:ℝ)-1)*C s -
      ((s:ℝ)*((s:ℝ)-1)/9)*(C (s-2)-C (s-1)) +
      ((s:ℝ)*(8*(n:ℝ)-15*(s:ℝ)+7*(t:ℝ)+7)/9)*(C (s-1)-C s) +
      (8*((n:ℝ)-(s:ℝ))*(6*(s:ℝ)-7*(t:ℝ))/9)*(C s-C (s+1)) +
      (64*((n:ℝ)-(s:ℝ))*((n:ℝ)-(s:ℝ)-1)/9)*(C (s+1)-C (s+2)) := by
  unfold qutritFiltered qutritAdj
  push_cast
  rw [show s-1-1=s-2 by omega,show s-1+1=s by omega,
    show s+1-1=s by omega,show s+1+1=s+2 by omega]
  ring

/-- The analytic tail is reduced to the adjacent exact-shell inequalities.
At present these are explicit hypotheses, not a claimed proof of the tail
increment lemma. -/
theorem qutrit_filtered_tail_of_contraction (n t s : ℕ)
    (ht : 225≤t) (hn : bridgeValid t n) (hs : s≤2*t) (hs' : 200*(2*t-s)<29*t)
    (hcontract : ∀ j, s-2≤j → j≤2*t →
      (fastIncrement 7 n (j+1) t:ℝ)≤(9/160:ℝ)*(fastIncrement 7 n j t:ℝ)) :
    qutritFiltered n t (qutritRadialOverlap n t) (s:ℤ)≤0 := by
  have hN : 2*t+2≤n := by unfold bridgeValid at hn; omega
  have hS : 2≤s := by omega
  have equiv (j : ℕ) (hj : j≤2*t+1) :
      (fastIncrement 7 n j t:ℝ) =
        qutritRadialOverlap n t (j:ℤ)-qutritRadialOverlap n t ((j:ℤ)+1) := by
    rw [←fastQutritOverlap_eq n t (by omega),←fastQutritOverlap_eq n t (by omega)]
    unfold fastQutritOverlap
    rw [if_pos (by omega),if_pos (by omega)]
    simp only [Int.toNat_natCast,show (j:ℤ)+1=((j+1:ℕ):ℤ) by push_cast; rfl]
    have h := overlapAt_separation_diff 7 n j (t:ℤ) (t:ℤ) (by omega)
    norm_cast
    rw [fastOverlap_eq 7 n j t (by omega) (by omega),
      fastOverlap_eq 7 n (j+1) t (by omega) (by omega),
      fastIncrement_eq 7 n j t (by omega)]
    omega
  have hC : qutritRadialOverlap n t (s:ℤ) ≤
      (fastIncrement 7 n s t:ℝ)/(1-9/160) := by
    rw [←fastQutritOverlap_eq n t (by omega)]
    unfold fastQutritOverlap
    rw [if_pos (by omega),Int.toNat_natCast]
    unfold fastOverlap
    push_cast
    rw [show 2*t+1-s=2*t-s+1 by omega]
    apply qutrit_tail_geometric_suffix (fun j => (fastIncrement 7 n j t:ℝ)) (9/160) (by norm_num) (by norm_num) s (2*t-s)
    · intro i hi
      unfold fastIncrement fastBalancedNode
      push_cast
      apply Finset.sum_nonneg
      intro j hj
      split <;> positivity
    · intro i hi
      simpa only [Nat.add_assoc] using hcontract (s+i) (by omega) (by omega)
  have hs0 : (0:ℝ)≤(fastIncrement 7 n s t:ℝ) := by
    unfold fastIncrement fastBalancedNode
    push_cast
    apply Finset.sum_nonneg
    intro j hj
    split <;> positivity
  generalize hc : qutritRadialOverlap n t = C at *
  rw [qutrit_filtered_in_increments]
  have e0 := equiv s (by omega)
  have em1 := equiv (s-1) (by omega)
  have em2 := equiv (s-2) (by omega)
  have ep1 := equiv (s+1) (by omega)
  push_cast at ep1
  rw [show ((s-1:ℕ):ℤ)=(s:ℤ)-1 by omega,show (s:ℤ)-1+1=s by omega] at em1
  rw [show ((s-2:ℕ):ℤ)=(s:ℤ)-2 by omega,show (s:ℤ)-2+1=(s:ℤ)-1 by omega] at em2
  rw [show (s:ℤ)+1+1=(s:ℤ)+2 by omega] at ep1
  rw [←e0,←em1,←em2,←ep1]
  apply qutrit_tail_filtered_scalar
  · exact_mod_cast ht
  · have h : 4*t≤n := by unfold bridgeValid at hn; omega
    exact_mod_cast h
  · have h : 84*n≤84+373*t := by unfold bridgeValid at hn; omega
    have h' : (84*n:ℝ)≤84+373*t := by exact_mod_cast h
    linarith
  · have h : (s:ℝ)≤2*t := by exact_mod_cast hs
    push_cast
    linarith
  · have h : 200*(2*t)<29*t+200*s := by omega
    have h' : (200*(2*t):ℝ)<29*t+200*s := by exact_mod_cast h
    push_cast
    linarith
  · exact hs0
  · exact hC
  · simpa only [show s-2+1=s-1 by omega] using hcontract (s-2) le_rfl (by omega)
  · simpa only [show s-1+1=s by omega] using hcontract (s-1) (by omega) (by omega)
  · exact hcontract s (by omega) hs

#print axioms QuantumFormalizations.HammingBound.qutrit_filtered_tail_of_contraction
end QuantumFormalizations.HammingBound
