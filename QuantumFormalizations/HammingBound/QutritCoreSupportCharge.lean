module

public import QuantumFormalizations.HammingBound.QutritCoreEdgeRatios
public import QuantumFormalizations.HammingBound.QutritCoreEdgeProduct

@[expose] public section

namespace QuantumFormalizations.HammingBound
open scoped BigOperators

private theorem chargeSupport_right (s r e : ℕ)
    (hr : 1≤r) (he : e ∈ coreCommonEdgeIndices s r) :
    e+1 ∈ coreNodeIndices s r := by
  simp only [coreCommonEdgeIndices,coreNodeIndices,Finset.mem_filter,Finset.mem_range] at he ⊢
  omega

private theorem chargeSupport_left (s r e : ℕ)
    (hr : 1≤r) (he : e ∈ coreCommonEdgeIndices s r) (hp : 0<e) :
    e-1 ∈ coreNodeIndices s r := by
  simp only [coreCommonEdgeIndices,coreNodeIndices,Finset.mem_filter,Finset.mem_range] at he ⊢
  omega

noncomputable def qutritEdgeLoad (X : ℕ → ℝ) (e c : ℕ) : ℝ :=
  (if c=e+1 then X e else 0)+(if 0<e ∧ c=e-1 then X e else 0)

/-- Exact transposition of the finite edge sum at the actual parity support. -/
theorem qutrit_sum_charge_parity (s r : ℕ) (hr : 1≤r) (D X : ℕ → ℝ) :
    (∑ e ∈ coreCommonEdgeIndices s r, X e*(D (e+1)+if 0<e then D (e-1) else 0)) =
      ∑ c ∈ coreNodeIndices s r, D c*(∑ e ∈ coreCommonEdgeIndices s r, qutritEdgeLoad X e c) := by
  classical
  calc
    _ = ∑ e ∈ coreCommonEdgeIndices s r, ∑ c ∈ coreNodeIndices s r,
        D c*qutritEdgeLoad X e c := by
      apply Finset.sum_congr rfl
      intro e he
      simp_rw [qutritEdgeLoad,mul_add,Finset.sum_add_distrib,mul_ite,mul_zero]
      rw [Finset.sum_ite_eq',if_pos (chargeSupport_right s r e hr he)]
      by_cases h : 0<e
      · simp only [h,true_and,if_true,Finset.sum_ite_eq',
          if_pos (chargeSupport_left s r e hr he h)]
        ring
      · simp [h,mul_comm]
    _ = _ := by rw [Finset.sum_comm]; simp only [←Finset.mul_sum]


/-- At one node only the two incident edge indices can contribute. -/
theorem qutrit_charge_at_node (E : Finset ℕ) (X : ℕ → ℝ) (c : ℕ) :
    (∑ e ∈ E, qutritEdgeLoad X e c) =
       (if 0<c ∧ c-1∈E then X (c-1) else 0) +
       (if c+1∈E then X (c+1) else 0) := by
  classical
  unfold qutritEdgeLoad
  rw [Finset.sum_add_distrib]
  have hp (e : ℕ) : (0<e ∧ c=e-1) ↔ e=c+1 := by omega
  simp_rw [hp]
  rw [Finset.sum_ite_eq']
  congr 1
  by_cases h : 0<c
  · have hm (e : ℕ) : (c=e+1) ↔ e=c-1 := by omega
    simp_rw [hm]
    rw [Finset.sum_ite_eq']
    simp only [h,true_and]
  · have hm (e : ℕ) : ¬ c=e+1 := by omega
    simp [h,hm]

noncomputable def qutritCoreNodeWeight (n s t c : ℕ) : ℝ :=
  (coreParityWeight s (n-s-1) c ((2*t-s-c)/2):ℝ)

noncomputable def qutritCoreEdgeWeight (n s t e : ℕ) : ℝ :=
  (coreParityWeight s (n-s-1) e ((2*t-s-e-1)/2):ℝ)

/-- Charging an actual edge onto the actual nodes, uniformly at the first
odd one-sided edge as well as on ordinary edges. -/
theorem qutrit_physical_edge_as_nodes (n s t e : ℕ)
    (hn : 2*t+2≤n) (hr : 1≤2*t-s)
    (he : e ∈ coreCommonEdgeIndices s (2*t-s)) :
    qutritCoreEdgeWeight n s t e =
      qutritPhysicalEdgeZ n s t e *
      (qutritCoreNodeWeight n s t (e+1)+if 0<e then qutritCoreNodeWeight n s t (e-1) else 0) := by
  let r := 2*t-s
  let N := n-s-1
  let ρ := (r-e-1)/2
  have hs : s≤2*t := by omega
  have he' : e≤s ∧ e≤r-1 ∧ (s-e)%2=1 := by
    simp only [coreCommonEdgeIndices,Finset.mem_filter,Finset.mem_range] at he
    dsimp [r]
    omega
  obtain ⟨hes,her,hodd⟩ := he'
  have hp : 2*ρ+e+1=r := by dsimp [ρ,r] at *; omega
  have hpR : 2*(ρ:ℝ)+(e:ℝ)+1=(r:ℝ) := by exact_mod_cast hp
  have hrR : (r:ℝ)=2*(t:ℝ)-s := by dsimp [r]; push_cast [Nat.cast_sub hs]; rfl
  have hNR : (N:ℝ)=(n:ℝ)-s-1 := by
    dsimp [N]
    push_cast [Nat.cast_sub (show s≤n by omega),Nat.cast_sub (show 1≤n-s by omega)]
    rfl
  have hρR : (2*(t:ℝ)-s-e-1)/2=(ρ:ℝ) := by linarith only [hpR,hrR]
  have hright : (r-(e+1))/2=ρ := by dsimp [ρ]; omega
  have hZ : qutritPhysicalEdgeZ n s t e =
      14*((e:ℝ)+1)*((s:ℝ)-e+1)*((ρ:ℝ)+1)/
        (32*(e:ℝ)*((e:ℝ)+1)*((N:ℝ)-ρ)+49*((s:ℝ)-e+1)^2*((ρ:ℝ)+1)) := by
    unfold qutritPhysicalEdgeZ qutritPhysicalEdgeDen
    dsimp only
    rw [hρR,←hNR]
  have hh := qutrit_core_physical_edge_charge n s t e hn hr he
  dsimp only at hh
  change (coreParityWeight s N e ρ:ℝ) = _ at hh
  change (coreParityWeight s N e ρ:ℝ) = qutritPhysicalEdgeZ n s t e *
    ((coreParityWeight s N (e+1) ((r-(e+1))/2):ℝ)+
      if 0<e then (coreParityWeight s N (e-1) ((r-(e-1))/2):ℝ) else 0)
  rw [hright]
  by_cases h : e=0
  · rw [if_pos h] at hh
    have hρ0 : (2*(t:ℝ)-s-1)/2+1≠0 := by
      have hρ' : (2*(t:ℝ)-s-1)/2=(ρ:ℝ) := by simpa [h] using hρR
      rw [hρ']
      positivity
    have hS : (s:ℝ)+1≠0 := by positivity
    rw [h,if_neg (by omega : ¬0<(0:ℕ)),Nat.zero_add,add_zero,Nat.cast_zero,
      qutrit_core_mult_left_edge_zero n s t hS hρ0]
    simpa [h,N,ρ,r] using hh
  · have hleft : (r-(e-1))/2=ρ+1 := by dsimp [ρ]; omega
    rw [if_pos (by omega : 0<e),hleft,hZ]
    rw [if_neg h] at hh
    convert hh using 1 <;> ring

#print axioms qutrit_sum_charge_parity
#print axioms qutrit_charge_at_node
#print axioms qutrit_physical_edge_as_nodes

/-- Reallocate the actual weighted edge sum to the actual nodes. -/
theorem qutrit_sum_charge_physical (n s t : ℕ) (hn : 2*t+2≤n) (hr : 1≤2*t-s)
    (X : ℕ → ℝ) :
    let E := coreCommonEdgeIndices s (2*t-s)
    (∑ e ∈ E, X e*qutritCoreEdgeWeight n s t e) =
      ∑ c ∈ coreNodeIndices s (2*t-s), qutritCoreNodeWeight n s t c *
        ((if 0<c ∧ c-1∈E then X (c-1)*qutritPhysicalEdgeZ n s t (c-1:ℕ) else 0) +
         (if c+1∈E then X (c+1)*qutritPhysicalEdgeZ n s t (c+1:ℕ) else 0)) := by
  dsimp only
  have h := qutrit_sum_charge_parity s (2*t-s) hr (qutritCoreNodeWeight n s t)
    (fun e => X e*qutritPhysicalEdgeZ n s t e)
  simp_rw [qutrit_charge_at_node] at h
  rw [←h]
  apply Finset.sum_congr rfl
  intro e he
  rw [qutrit_physical_edge_as_nodes n s t e hn hr he]
  ring

#print axioms qutrit_sum_charge_physical
end QuantumFormalizations.HammingBound
