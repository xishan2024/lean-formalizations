module

public import QuantumFormalizations.HammingBound.QutritTailReduction
public import QuantumFormalizations.HammingBound.QutritTailBinomial

@[expose] public section

namespace QuantumFormalizations.HammingBound
open scoped BigOperators

theorem fastBalancedNode_nonneg (k n s t c : ℕ) : 0≤fastBalancedNode k n s t c := by
  unfold fastBalancedNode
  split <;> positivity

theorem qutrit_tail_node_bound (n t j c : ℕ) (hn : 2*t+2≤n)
    (hj : t≤j) (hc : c<2*t-j) :
    ((7*(j-t+1)^2:ℕ):ℤ)*fastBalancedNode 7 n (j+1) t c ≤
      (((2*t-j)*(j+1):ℕ):ℤ)*fastBalancedNode 7 n j t (c+1) := by
  by_cases h : (j+1-c)%2=0 ∧ c+(j+1-c)/2≤t
  · let k := (j+1-c)/2-1
    have he : j=c+2*k+1 := by dsimp [k]; omega
    have hk : j-t+1≤k+1 := by omega
    have ho : (j-(c+1))%2=0 ∧ (c+1)+(j-(c+1))/2≤t := by omega
    let N := n-(j+1)-1
    let e := t-c-(k+1)
    have hei : t-(c+1)-(j-(c+1))/2=e := by dsimp [e]; omega
    have hN : n-j-1=N+1 := by dsimp [N]; omega
    have h0 : (j+1-c)/2=k+1 := by dsimp [k]; omega
    have h1 : (j-(c+1))/2=k := by omega
    have h2 : j+1-c=2*(k+1) := by omega
    have h3 : j-(c+1)=2*k := by omega
    have htransfer := qutrit_tail_weight_transfer c k N e
    change 7*(k+1)^2*((c+2*k+1+1).choose c*7^c*(2*(k+1)).choose (k+1)*(N.choose e*8^e)) ≤
      (c+2*k+1+1)*(c+1)*((c+2*k+1).choose (c+1)*7^(c+1)*(2*k).choose k*((N+1).choose e*8^e)) at htransfer
    rw [←he] at htransfer
    unfold fastBalancedNode
    rw [if_pos h,if_pos ho]
    simp only [fastChoose_eq,fastBinomialWeight]
    rw [hei,h0,h1,h2,h3,hN]
    change ((7*(j-t+1)^2:ℕ):ℤ)*_ ≤ (((2*t-j)*(j+1):ℕ):ℤ)*_
    norm_cast
    have hkl : (j-t+1)^2≤(k+1)^2 := Nat.pow_le_pow_left hk 2
    have he' : t-c-(k+1)=e := rfl
    rw [he']
    calc
      _ ≤ 7*(k+1)^2*((j+1).choose c*7^c*(2*(k+1)).choose (k+1)*(N.choose e*8^e)) := by
        gcongr
      _ ≤ _ := htransfer
      _ ≤ _ := by
        rw [mul_comm (2*t-j) (j+1)]
        gcongr
        omega
  · rw [show fastBalancedNode 7 n (j+1) t c=0 by simp [fastBalancedNode,h],mul_zero]
    exact mul_nonneg (Int.natCast_nonneg _) (fastBalancedNode_nonneg _ _ _ _ _)

theorem qutrit_tail_increment_ratio_cleared (n t j : ℕ) (hn : 2*t+2≤n)
    (hj : t≤j) (hj' : j≤2*t) :
    ((7*(j-t+1)^2:ℕ):ℤ)*fastIncrement 7 n (j+1) t ≤
      (((2*t-j)*(j+1):ℕ):ℤ)*fastIncrement 7 n j t := by
  by_cases ht : j=2*t
  · subst j
    simp [fastIncrement,fastBalancedNode,show (2*t+1-0)%2=1 by omega]
  have er : min j (2*t-j)=2*t-j := by omega
  have er' : min (j+1) (2*t-(j+1))+1=2*t-j := by omega
  unfold fastIncrement
  rw [er,er',Finset.sum_range_succ',Finset.mul_sum]
  calc
    _ ≤ ∑ c ∈ Finset.range (2*t-j),
          (((2*t-j)*(j+1):ℕ):ℤ)*fastBalancedNode 7 n j t (c+1) := by
      apply Finset.sum_le_sum
      intro c hc
      exact qutrit_tail_node_bound n t j c hn hj (Finset.mem_range.mp hc)
    _ ≤ _ := by
      rw [←Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg _)
      exact le_add_of_nonneg_right (fastBalancedNode_nonneg _ _ _ _ _)

theorem qutrit_filtered_bridge_tail (n t s : ℕ)
    (ht : 225≤t) (hn : bridgeValid t n) (hs : s≤2*t) (hs' : 200*(2*t-s)<29*t) :
    qutritFiltered n t (qutritRadialOverlap n t) (s:ℤ)≤0 := by
  apply qutrit_filtered_tail_of_contraction n t s ht hn hs hs'
  intro j hj hj'
  have hN : 2*t+2≤n := by unfold bridgeValid at hn; omega
  have hJ : t≤j := by omega
  have h := qutrit_tail_increment_ratio_cleared n t j hN hJ hj'
  let R := 2*t-j
  have hR : (R:ℝ)≤29*(t:ℝ)/200+2 := by
    have hh : 200*R≤29*t+400 := by dsimp [R]; omega
    have hh' : (200*R:ℝ)≤29*t+400 := by exact_mod_cast hh
    linarith
  have hr := qutrit_tail_ratio_bound t R (by exact_mod_cast ht) (by positivity) hR
  have eh1 : (j:ℝ)+1=2*(t:ℝ)-(R:ℝ)+1 := by dsimp [R]; rw [Nat.cast_sub hj']; push_cast; ring
  have eh2 : ((j-t+1:ℕ):ℝ)=(t:ℝ)-(R:ℝ)+1 := by
    push_cast [Nat.cast_sub hJ]
    linarith
  have hA : 0≤(fastIncrement 7 n j t:ℝ) := by
    unfold fastIncrement
    push_cast
    exact Finset.sum_nonneg (fun c _ => by exact_mod_cast fastBalancedNode_nonneg 7 n j t c)
  have hB : 0<7*((t:ℝ)-(R:ℝ)+1)^2 := by
    have : 0<(t:ℝ)-(R:ℝ)+1 := by exact eh2 ▸ Nat.cast_pos.mpr (by omega)
    positivity
  have hh : (7*((j-t+1:ℕ):ℝ)^2)*(fastIncrement 7 n (j+1) t:ℝ) ≤
      (R:ℝ)*((j:ℝ)+1)*(fastIncrement 7 n j t:ℝ) := by
    exact_mod_cast h
  rw [eh1,eh2] at hh
  apply le_of_mul_le_mul_left _ hB
  calc
    _ ≤ _ := hh
    _ ≤ _ := by
      convert mul_le_mul_of_nonneg_right hr.le hA using 1 <;> ring

theorem qutrit_bridge_tail_defect_nonneg (n t s : ℕ)
    (ht : 225≤t) (hn : bridgeValid t n) (hs : s≤2*t) (hs' : 200*(2*t-s)<29*t) :
      0≤qutritFilter n t s*(lloydAt 7 n s (t:ℤ):ℝ)^2-
        (alignedVolume 7 n (t:ℤ):ℝ)*qutritFiltered n t (qutritRadialOverlap n t) (s:ℤ) := by
  have hn0 : 1≤n := by unfold bridgeValid at hn; omega
  have hsn : s≤n := by unfold bridgeValid at hn; omega
  have hvol : 0≤(alignedVolume 7 n (t:ℤ):ℝ) := by
    rw [alignedVolume_eq_binomialVolume]
    positivity
  have hfilter := qutritFilter_nonneg n t s (by exact_mod_cast hn0) (by positivity)
    (by positivity) (by exact_mod_cast hsn)
  exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos hvol
    (qutrit_filtered_bridge_tail n t s ht hn hs hs')).trans
      (mul_nonneg hfilter (sq_nonneg _)))

#print axioms QuantumFormalizations.HammingBound.qutrit_bridge_tail_defect_nonneg
#print axioms QuantumFormalizations.HammingBound.qutrit_filtered_bridge_tail
end QuantumFormalizations.HammingBound
