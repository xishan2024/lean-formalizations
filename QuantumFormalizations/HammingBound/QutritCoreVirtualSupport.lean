module

public import QuantumFormalizations.HammingBound.QutritCoreChargedIncrements

@[expose] public section

namespace QuantumFormalizations.HammingBound
open scoped BigOperators

private theorem core_node_data (s r c : ℕ) (hc : c ∈ coreNodeIndices s r) :
    c≤s ∧ c≤r ∧ (s-c)%2=0 := by
  simp only [coreNodeIndices,Finset.mem_filter,Finset.mem_range] at hc
  omega

theorem qutrit_incident_present (s r c : ℕ) (hr : 1≤r) (hpar : s%2=r%2)
    (hc : c ∈ coreNodeIndices s r) (P : ℝ → ℝ) (h0 : P (-1)=0) :
    qutritIncidentLoad (coreCommonEdgeIndices s r) (fun e => P e) c =
      P ((c:ℝ)-1)+ (if c<s ∧ c<r then P ((c:ℝ)+1) else 0) := by
  obtain ⟨hcs,hcr,hcp⟩ := core_node_data s r c hc
  have hR : (c+1 ∈ coreCommonEdgeIndices s r) ↔ c<s ∧ c<r := by
    simp only [coreCommonEdgeIndices,Finset.mem_filter,Finset.mem_range]
    omega
  have hL : (0<c ∧ c-1∈coreCommonEdgeIndices s r) ↔ 0<c := by
    simp only [coreCommonEdgeIndices,Finset.mem_filter,Finset.mem_range]
    omega
  unfold qutritIncidentLoad
  simp only [hL,hR,Nat.cast_add,Nat.cast_one]
  congr 1
  by_cases h : 0<c
  · rw [if_pos h, Nat.cast_sub (show 1≤c by omega),Nat.cast_one]
  · have hc0 : c=0 := by omega
    simp [hc0,h0]

private theorem qutrit_pminus_at_succ_s (n s t : ℝ) :
    qutritPhysicalPMinus n s t (s+1)=0 := by
  unfold qutritPhysicalPMinus
  rw [show s-(s+1)+1=0 by ring]
  simp

private theorem qutrit_pplus_at_succ_r (n s t : ℝ) :
    qutritPhysicalPPlus n s t (2*t-s+1)=0 := by
  unfold qutritPhysicalPPlus
  dsimp only
  rw [show (2*t-s-(2*t-s+1)-1)/2+1=0 by ring]
  simp

/-- Missing common edges in the minus transfer are exactly the zero virtual
edge at the shell bound and the single extra right endpoint at the radius bound. -/
theorem qutrit_minus_virtual_completion (n s t c : ℕ)
    (hr : 1≤2*t-s) (hc : c ∈ coreNodeIndices s (2*t-s)) :
    let r := 2*t-s
    let E := coreCommonEdgeIndices s r
    let P := qutritPhysicalPMinus n s t
    qutritIncidentLoad E (fun e => P e) c +
      (if c=r ∧ r+2≤s then P ((c:ℝ)+1) else 0) =
      P ((c:ℝ)-1)+P ((c:ℝ)+1) := by
  dsimp only
  let r := 2*t-s
  obtain ⟨hcs,hcr,hcp⟩ := core_node_data s r c hc
  have hpr : s%2=r%2 := by dsimp [r]; omega
  have h0 := (qutrit_core_mult_absent_edge n s t).1
  change qutritIncidentLoad (coreCommonEdgeIndices s r) (fun e => qutritPhysicalPMinus n s t e) c +
      (if c=r ∧ r+2≤s then qutritPhysicalPMinus n s t ((c:ℝ)+1) else 0) = _
  rw [qutrit_incident_present s r c hr hpr hc _ h0]
  by_cases h : c<s ∧ c<r
  · rw [if_pos h, if_neg (show ¬(c=r ∧ r+2≤s) by omega),add_zero]
  · rw [if_neg h]
    by_cases h' : c=r ∧ r+2≤s
    · rw [if_pos h',add_zero]
    · have hh : c=s := by omega
      rw [if_neg h',hh,qutrit_pminus_at_succ_s]
      ring

/-- Missing common edges in the plus transfer are exactly the zero virtual
edge at the radius bound and the single extra right endpoint at the shell bound. -/
theorem qutrit_plus_virtual_completion (n s t c : ℕ)
    (hr : 1≤2*t-s) (hc : c ∈ coreNodeIndices s (2*t-s)) :
    let r := 2*t-s
    let E := coreCommonEdgeIndices s r
    let P := qutritPhysicalPPlus n s t
    qutritIncidentLoad E (fun e => P e) c +
      (if c=s ∧ s+2≤r then P ((c:ℝ)+1) else 0) =
      P ((c:ℝ)-1)+P ((c:ℝ)+1) := by
  dsimp only
  let r := 2*t-s
  obtain ⟨hcs,hcr,hcp⟩ := core_node_data s r c hc
  have hpr : s%2=r%2 := by dsimp [r]; omega
  have hs : s≤2*t := by omega
  have hR : (r:ℝ)=2*(t:ℝ)-s := by dsimp [r]; push_cast [Nat.cast_sub hs]; rfl
  have h0 := (qutrit_core_mult_absent_edge n s t).2
  change qutritIncidentLoad (coreCommonEdgeIndices s r) (fun e => qutritPhysicalPPlus n s t e) c +
      (if c=s ∧ s+2≤r then qutritPhysicalPPlus n s t ((c:ℝ)+1) else 0) = _
  rw [qutrit_incident_present s r c hr hpr hc _ h0]
  by_cases h : c<s ∧ c<r
  · rw [if_pos h, if_neg (show ¬(c=s ∧ s+2≤r) by omega),add_zero]
  · rw [if_neg h]
    by_cases h' : c=s ∧ s+2≤r
    · rw [if_pos h',add_zero]
    · have hh : c=r := by omega
      rw [if_neg h',hh,hR,qutrit_pplus_at_succ_r]
      ring

#print axioms qutrit_minus_virtual_completion
#print axioms qutrit_plus_virtual_completion
end QuantumFormalizations.HammingBound
