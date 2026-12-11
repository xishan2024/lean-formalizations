module

public import QuantumFormalizations.HammingBound.QutritCoreSupportCharge
public import QuantumFormalizations.HammingBound.QutritHalfGapMonotonic
public import QuantumFormalizations.HammingBound.JacobiQutritBound

@[expose] public section

namespace QuantumFormalizations.HammingBound
open scoped BigOperators

private theorem qutrit_local_partition (s r : ℕ) (hr : 1≤r) (hpar : s%2=r%2) :
    coreNodeIndices s r ∪ coreCommonEdgeIndices s r = Finset.range (min s r+1) := by
  ext c
  simp only [Finset.mem_union,coreNodeIndices,coreCommonEdgeIndices,Finset.mem_filter,Finset.mem_range]
  omega

private theorem qutrit_local_partition_disjoint (s r : ℕ) :
    Disjoint (coreNodeIndices s r) (coreCommonEdgeIndices s r) := by
  rw [Finset.disjoint_left]
  intro c hc he
  simp only [coreNodeIndices,coreCommonEdgeIndices,Finset.mem_filter] at hc he
  omega

/-- The shell-tail estimate applies to the original balanced node and
edge weights, before approximating the edge loads. -/
theorem qutrit_actual_core_overlap_charge (n s t : ℕ)
    (hn : 2*t+2≤n) (hr : 1≤2*t-s) :
    let r := 2*t-s
    let q := realBridgeQ n t r
    let E := coreCommonEdgeIndices s r
    (overlapAt 7 n s (t:ℤ) (t:ℤ):ℝ) ≤
      ∑ c ∈ coreNodeIndices s r, qutritCoreNodeWeight n s t c*
        (realBridgeA q+realBridgeB q*
         ((if 0<c ∧ c-1∈E then qutritPhysicalEdgeZ n s t (c-1:ℕ) else 0)+
          (if c+1∈E then qutritPhysicalEdgeZ n s t (c+1:ℕ) else 0))) := by
  dsimp only
  let r := 2*t-s
  let N := n-s-1
  let L := n-2*t
  let q := realBridgeQ n t r
  let V := coreNodeIndices s r
  let E := coreCommonEdgeIndices s r
  let A := realBridgeA q
  let B := realBridgeB q
  let f := localContribution 7 N s t
  let D := qutritCoreNodeWeight n s t
  have hs : s≤2*t := by omega
  have hpar : s%2=r%2 := by dsimp [r]; omega
  have hL : 0<L := by dsimp [L]; omega
  have hN : N=L+r-1 := by dsimp [L,N,r]; omega
  have hlen : N+s+1=n := by dsimp [N]; omega
  have hqeq : q=(r:ℝ)/(8*(2*(L:ℝ)+r)) := by
    unfold q realBridgeQ
    push_cast [L,Nat.cast_sub (show 2*t≤n by omega)]
    congr 1 <;> ring
  have hq : 0≤q := by rw [hqeq]; positivity
  have hq1 : q<1 := by
    rw [hqeq]
    apply (div_lt_one (by positivity)).2
    have : (0:ℝ)<L := by exact_mod_cast hL
    have : (0:ℝ)≤r := by positivity
    linarith
  have hB : 0≤B := by unfold B realBridgeB; positivity
  have hnodeload (c : ℕ) (hc : c∈V) : f c≤A*D c := by
    have hc' : c≤s ∧ c≤r ∧ (s-c)%2=0 := by
      simp only [V,coreNodeIndices,Finset.mem_filter,Finset.mem_range] at hc
      omega
    obtain ⟨hcs,hcr,hp⟩ := hc'
    let m := (s-c)/2
    have hsm : s=c+2*m := by dsimp [m]; omega
    have hct : c+m≤t := by dsimp [m,r] at *; omega
    have hl : t-c-m≤N := by dsimp [m,N]; omega
    have hlt : 2*(t-c-m)≤r := by dsimp [m,r]; omega
    have hz := jacobi_tail_parameter_general 8 L r (t-c-m) (by norm_num) hL hlt
    rw [←hN] at hz
    push_cast at hz
    rw [←hqeq] at hz
    change tailZeta (7+1) N (t-c-m)≤q at hz
    have hzB : 1+((7:ℝ)+1)*tailZeta (7+1) N (t-c-m)≤1+8*q := by linarith
    have h := jacobiNode_contribution_bound 7 N s t c m q (1+8*q) hsm hct hl hq hq1 hz hzB
    rw [hlen] at h
    have hD : (balancedNode 7 n s t c:ℝ)=D c := by
      unfold D qutritCoreNodeWeight balancedNode coreParityWeight typeWeight
      dsimp only [m] at hct
      rw [if_pos ⟨hp,hct⟩,show t-c-(s-c)/2=(2*t-s-c)/2 by omega]
      push_cast
      ring
    rw [hD] at h
    exact h
  have hedgeload (e : ℕ) (he : e∈E) : f e≤B*qutritCoreEdgeWeight n s t e := by
    have he' : e≤s ∧ e≤r-1 ∧ (s-e)%2=1 := by
      simp only [E,coreCommonEdgeIndices,Finset.mem_filter,Finset.mem_range] at he
      omega
    obtain ⟨hes,her,hp⟩ := he'
    let m := (s-e)/2
    have hsm : s=e+2*m+1 := by dsimp [m]; omega
    have hct : e+m+1≤t := by dsimp [m,r] at *; omega
    have hl : t-e-(m+1)≤N := by dsimp [m,N]; omega
    have hlt : 2*(t-e-(m+1))≤r := by dsimp [m,r]; omega
    have hz := jacobi_tail_parameter_general 8 L r (t-e-(m+1)) (by norm_num) hL hlt
    rw [←hN] at hz
    push_cast at hz
    rw [←hqeq] at hz
    change tailZeta (7+1) N (t-e-(m+1))≤q at hz
    have hzB : 1+((7:ℝ)+1)*tailZeta (7+1) N (t-e-(m+1))≤1+8*q := by linarith
    have h := jacobiEdge_contribution_bound 7 N s t e m q (1+8*q) hsm hct hl hq hq1 hz hzB
    have heq : jacobiEdgeWeight 7 N s t e=qutritCoreEdgeWeight n s t e := by
      unfold jacobiEdgeWeight qutritCoreEdgeWeight coreParityWeight typeWeight
      rw [show t-e-(s-e+1)/2=(r-e-1)/2 by dsimp [r]; omega]
      push_cast
      ring
    rw [heq] at h
    exact h
  have hf : (overlapAt 7 n s (t:ℤ) (t:ℤ):ℝ)=∑ c ∈ V, f c+∑ e∈E,f e := by
    rw [←hlen,overlapAt_localContribution]
    change (∑ c ∈ Finset.range (min s r+1), f c) = ∑ c ∈ V, f c+∑ e∈E,f e
    rw [←Finset.sum_union (qutrit_local_partition_disjoint s r),qutrit_local_partition s r hr hpar]
  have hS := add_le_add (Finset.sum_le_sum (fun c hc => hnodeload c hc)) (Finset.sum_le_sum (fun e he => hedgeload e he))
  rw [hf]
  refine hS.trans_eq ?_
  rw [←Finset.mul_sum E _ B]
  have hcharge := qutrit_sum_charge_physical n s t hn hr (fun _ => 1)
  simp only [one_mul] at hcharge
  rw [hcharge,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c hc
  ring

#print axioms qutrit_actual_core_overlap_charge
end QuantumFormalizations.HammingBound
