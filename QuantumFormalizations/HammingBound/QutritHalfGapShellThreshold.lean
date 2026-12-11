module

public import QuantumFormalizations.HammingBound.QutritCoreMinusTwoLoad
public import QuantumFormalizations.HammingBound.QutritHalfGapTransport
public import QuantumFormalizations.HammingBound.QutritHalfGapOverlapCharge
public import QuantumFormalizations.HammingBound.QutritCoreVirtualSupport

@[expose] public section

namespace QuantumFormalizations.HammingBound
open scoped BigOperators

private theorem qutrit_edgeZ_missing_left (n s t : ℝ) :
    qutritPhysicalEdgeZ n s t (-1)=0 := by simp [qutritPhysicalEdgeZ]

private theorem qutrit_edgeZ_missing_s (n s t : ℝ) :
    qutritPhysicalEdgeZ n s t (s+1)=0 := by
  unfold qutritPhysicalEdgeZ
  rw [show s-(s+1)+1=0 by ring]
  simp

private theorem qutrit_edgeZ_missing_r (n s t : ℝ) :
    qutritPhysicalEdgeZ n s t (2*t-s+1)=0 := by
  unfold qutritPhysicalEdgeZ
  dsimp only
  rw [show (2*t-s-(2*t-s+1)-1)/2+1=0 by ring]
  simp

/-- On the actual node support absent edges contribute exactly zero to the
unified real formula. -/
theorem qutrit_halfGap_incident_charge (n s t c : ℕ)
    (hr : 1≤2*t-s) (hc : c∈coreNodeIndices s (2*t-s)) :
    let E := coreCommonEdgeIndices s (2*t-s)
    qutritIncidentLoad E (fun e => qutritPhysicalEdgeZ n s t e) c =
      qutritPhysicalEdgeZ n s t ((c:ℝ)-1)+qutritPhysicalEdgeZ n s t ((c:ℝ)+1) := by
  dsimp only
  let r := 2*t-s
  have hpar : s%2=r%2 := by dsimp [r]; omega
  rw [qutrit_incident_present s r c hr hpar hc _ (qutrit_edgeZ_missing_left n s t)]
  by_cases h : c<s ∧ c<r
  · rw [if_pos h]
  · rw [if_neg h,add_zero]
    have hm : c≤s ∧ c≤r := by
      simp only [coreNodeIndices,Finset.mem_filter,Finset.mem_range] at hc
      dsimp [r]
      omega
    have hh : c=s ∨ c=r := by omega
    rcases hh with h'|h'
    · rw [h',qutrit_edgeZ_missing_s,add_zero]
    · rw [h']
      have hrR : (r:ℝ)=2*(t:ℝ)-s := by
        dsimp [r]
        push_cast [Nat.cast_sub (show s≤2*t by omega)]
        rfl
      rw [hrR,qutrit_edgeZ_missing_r,add_zero]

/-- Close the inequality in (S275)'s antecedent for the actual intersection,
given the checked normalized comparison for each node. -/
theorem qutrit_halfGap_shell_threshold_of_nodes (n s t : ℕ)
    (ht : 10≤t) (hs : 2≤s) (hst : s≤2*t) (hlo : 72*t≤17*n)
    (hcore : 29*t≤200*(2*t-s))
    (hcert : ∀ c∈coreNodeIndices s (2*t-s),
      halfGapChargeBound (1/(t:ℝ)) ((2*(t:ℝ)-s)/t) ((c:ℝ)/t)≤
        halfGapThreshold (1/(t:ℝ)) ((2*(t:ℝ)-s)/t)) :
    (overlapAt 7 n s (t:ℤ) (t:ℤ):ℝ) ≤
       realBridgeThreshold t (realBridgeD n t s)*(balancedCoefficient 7 n s (t:ℤ) (t:ℤ):ℝ) := by
  let r := 2*t-s
  let V := coreNodeIndices s r
  let E := coreCommonEdgeIndices s r
  let q := realBridgeQ n t r
  let T := realBridgeThreshold t (realBridgeD n t s)
  have hn : 2*t+2≤n := by omega
  have hr : 1≤r := by dsimp [r]; omega
  have htR : (10:ℝ)≤t := by exact_mod_cast ht
  have hsR : (2:ℝ)≤s := by exact_mod_cast hs
  have hnR0 : (72:ℝ)*t≤17*(n:ℝ) := by exact_mod_cast hlo
  have hnR : (72/17:ℝ)*t≤n := by linarith
  have hrR0 : (29:ℝ)*t≤200*(r:ℝ) := by exact_mod_cast hcore
  have hrR : (r:ℝ)=2*(t:ℝ)-s := by
    dsimp [r]
    push_cast [Nat.cast_sub hst]
    rfl
  have hcR : (29/200:ℝ)*t≤2*(t:ℝ)-s := by rw [hrR] at hrR0; linarith
  have h := qutrit_actual_core_overlap_charge n s t hn hr
  change _ ≤ ∑ c ∈ V, qutritCoreNodeWeight n s t c*
    (realBridgeA q+realBridgeB q*qutritIncidentLoad E (fun e => qutritPhysicalEdgeZ n s t e) c) at h
  refine h.trans ?_
  rw [qutrit_increment_parity_sum n s t (by omega) hst]
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro c hc
  change qutritCoreNodeWeight n s t c *
    (realBridgeA q+realBridgeB q*qutritIncidentLoad E (fun e => qutritPhysicalEdgeZ n s t e) c) ≤
    T*qutritCoreNodeWeight n s t c
  rw [mul_comm T]
  refine mul_le_mul_of_nonneg_left ?_ (qutrit_core_node_weight_nonneg n s t c)
  rw [qutrit_halfGap_incident_charge n s t c hr hc]
  have hm : c≤s ∧ c≤r := by
    simp only [V,coreNodeIndices,Finset.mem_filter,Finset.mem_range] at hc
    omega
  have hcS : (c:ℝ)≤s := by exact_mod_cast hm.1
  have hcR' : (c:ℝ)≤r := by exact_mod_cast hm.2
  rw [hrR] at hcR'
  have hcdom : (c:ℝ)=0 ∨ (1≤(c:ℝ) ∧ (c:ℝ)≤2*(t:ℝ)-s ∧ (c:ℝ)≤s) := by
    by_cases h0 : c=0
    · left; simp [h0]
    · right; exact ⟨by exact_mod_cast (show 1≤c by omega),hcR',hcS⟩
  unfold q
  rw [hrR]
  exact qutrit_halfGap_node_transport n s t c htR hsR hnR hcR hcdom (hcert c hc)

#print axioms qutrit_halfGap_shell_threshold_of_nodes
end QuantumFormalizations.HammingBound
